{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE Strict #-}
{-# LANGUAGE FlexibleContexts #-}

module Main where

import Control.Monad.State
import Control.Monad.Except
import Control.Monad (when, zipWithM_)
import Data.Map (Map)
import qualified Data.Map as M
import Data.Maybe (fromMaybe)

data Term
  = Var Int
  | Universe Int
  | UMax [Int]
  | Pi Icit Term Term
  | Lam Icit Term
  | App Term Term Icit
  | Sigma Term Term
  | Pair Term Term
  | Fst Term
  | Snd Term
  | W Term Term
  | Sup Term Term
  | WRec Term Term Term
  | Id Term Term Term
  | Refl Term
  | Ann Term Term
  | Meta Int
  | Let Term Term Term
  | Data String [Term]
  | Con String [Term]
  | Case Term [(Pattern, Term)]
  deriving (Show, Eq)

data Icit = Expl | Impl deriving (Show, Eq)

data Pattern 
  = PCon String [Pattern]
  | PVar
  | PWild
  deriving (Show, Eq)

data Value
  = VUniverse Int
  | VUMax [Int]
  | VPi Icit Value (Value -> Value)
  | VLam Icit (Value -> Value)
  | VSigma Value (Value -> Value)
  | VPair Value Value
  | VW Value (Value -> Value)
  | VSup Value Value
  | VId Value Value Value
  | VRefl Value
  | VNeutral Neutral
  | VMeta Int
  | VData String [Value]
  | VCon String [Value]

data Neutral
  = NVar Int
  | NApp Neutral Value Icit
  | NFst Neutral
  | NSnd Neutral
  | NWRec Value Value Neutral
  | NMeta Int
  | NCase Neutral [(Pattern, (Env, Term))]

type Env = [Value]
type Type = Value

vVar :: Int -> Value
vVar = VNeutral . NVar

data Constraint
  = CUnify Int Value Value
  | CSubUni Int Int

type MetaStore = Map Int (Either Type Term)
type Context = [(Int, Maybe String, Type, Icit)]
type Constraints = [Constraint]
type TC a = StateT (Int, MetaStore, Constraints) (Either String) a

runTC :: TC a -> Either String a
runTC m = evalStateT m (0, M.empty, [])

freshMeta :: Type -> TC Term
freshMeta ty = do
  (i, store, cs) <- get
  put (i + 1, M.insert i (Left ty) store, cs)
  return (Meta i)

lookupMeta :: Int -> TC (Maybe Term)
lookupMeta i = do
  (_, store, _) <- get
  return $ case M.lookup i store of
    Just (Right t) -> Just t
    _ -> Nothing

solveMeta :: Int -> Term -> TC ()
solveMeta i t = do
  (next, store, cs) <- get
  put (next, M.insert i (Right t) store, cs)

addConstraint :: Constraint -> TC ()
addConstraint c = do
  (next, store, cs) <- get
  put (next, store, c : cs)

solveConstraints :: TC ()
solveConstraints = do
  (next, store, cs) <- get
  put (next, store, [])
  mapM_ solveOne cs
  where
    solveOne (CUnify l v1 v2) = unify l v1 v2
    solveOne (CSubUni k1 k2) = when (k1 > k2) $ 
      throwError $ "Universe level " ++ show k1 ++ " not <= " ++ show k2

eval :: Env -> Term -> Value
eval env = \case
  Var i -> env !! i
  Universe k -> VUniverse k
  UMax ks -> VUMax ks
  Pi ic a b -> VPi ic (eval env a) (\x -> eval (x : env) b)
  Lam ic t -> VLam ic (\x -> eval (x : env) t)
  App f x ic -> doApply (eval env f) (eval env x) ic
  Sigma a b -> VSigma (eval env a) (\x -> eval (x : env) b)
  Pair a b -> VPair (eval env a) (eval env b)
  Fst t -> doFst (eval env t)
  Snd t -> doSnd (eval env t)
  W a b -> VW (eval env a) (\x -> eval (x : env) b)
  Sup a f -> VSup (eval env a) (eval env f)
  WRec m s t -> doWRec (eval env m) (eval env s) (eval env t)
  Id t a b -> VId (eval env t) (eval env a) (eval env b)
  Refl t -> VRefl (eval env t)
  Ann t _ -> eval env t
  Meta i -> VMeta i
  Let val body rest -> eval (eval env val : env) rest
  Data name args -> VData name (map (eval env) args)
  Con name args -> VCon name (map (eval env) args)
  Case scrut branches -> doCase (eval env scrut) (map (\(p,t) -> (p, (env, t))) branches)

doApply :: Value -> Value -> Icit -> Value
doApply (VLam _ f) x _ = f x
doApply (VNeutral n) x ic = VNeutral (NApp n x ic)
doApply (VMeta m) x ic = VNeutral (NApp (NMeta m) x ic)
doApply _ _ _ = error "Runtime: App non-function"

doFst :: Value -> Value
doFst (VPair a _) = a
doFst (VNeutral n) = VNeutral (NFst n)
doFst (VMeta m) = VNeutral (NFst (NMeta m))
doFst _ = error "Runtime: Fst non-pair"

doSnd :: Value -> Value
doSnd (VPair _ b) = b
doSnd (VNeutral n) = VNeutral (NSnd n)
doSnd (VMeta m) = VNeutral (NSnd (NMeta m))
doSnd _ = error "Runtime: Snd non-pair"

doWRec :: Value -> Value -> Value -> Value
doWRec m s (VSup a f) = 
  let recurse = VLam Expl (\x -> doWRec m s (doApply f x Expl))
  in doApply (doApply (doApply s a Expl) f Expl) recurse Expl
doWRec m s (VNeutral n) = VNeutral (NWRec m s n)
doWRec m s (VMeta i) = VNeutral (NWRec m s (NMeta i))
doWRec _ _ _ = error "Runtime: WRec"

doCase :: Value -> [(Pattern, (Env, Term))] -> Value
doCase (VCon name args) branches =
  case findBranch name branches of
    Just (pvars, (env, body)) -> 
      let newEnv = bindPattern pvars args ++ env
      in eval newEnv body
    Nothing -> error "Pattern match failure"
doCase (VNeutral n) branches = VNeutral (NCase n branches)
doCase (VMeta m) branches = VNeutral (NCase (NMeta m) branches)
doCase _ _ = error "Runtime: Case"

findBranch :: String -> [(Pattern, a)] -> Maybe ([Pattern], a)
findBranch name [] = Nothing
findBranch name ((PCon cname pvars, body) : rest)
  | name == cname = Just (pvars, body)
  | otherwise = findBranch name rest
findBranch name ((PVar, body) : _) = Just ([], body)
findBranch name (_ : rest) = findBranch name rest

bindPattern :: [Pattern] -> [Value] -> Env
bindPattern [] [] = []
bindPattern (PVar : ps) (v : vs) = v : bindPattern ps vs
bindPattern (PWild : ps) (_ : vs) = bindPattern ps vs
bindPattern _ _ = []

zonk :: Env -> Term -> TC Term
zonk env t = case t of
  Meta i -> lookupMeta i >>= \case
    Just sol -> zonk env sol
    Nothing -> return (Meta i)
  Pi ic a b -> do
    a' <- zonk env a
    let aVal = eval env a'
    b' <- zonk (aVal : env) b
    return (Pi ic a' b')
  Lam ic t -> do
    t' <- zonk (vVar (length env) : env) t
    return (Lam ic t')
  App f x ic -> App <$> zonk env f <*> zonk env x <*> pure ic
  Sigma a b -> do
    a' <- zonk env a
    let aVal = eval env a'
    b' <- zonk (aVal : env) b
    return (Sigma a' b')
  Pair a b -> Pair <$> zonk env a <*> zonk env b
  W a b -> do
    a' <- zonk env a
    let aVal = eval env a'
    b' <- zonk (aVal : env) b
    return (W a' b')
  Sup a f -> Sup <$> zonk env a <*> zonk env f
  Id t a b -> Id <$> zonk env t <*> zonk env a <*> zonk env b
  Refl t -> Refl <$> zonk env t
  Let val body rest -> Let <$> zonk env val <*> zonk (vVar (length env) : env) body <*> zonk (vVar (length env) : env) rest
  Case scrut branches -> Case <$> zonk env scrut <*> mapM (\(p,t) -> (,) p <$> zonk env t) branches
  Ann t ty -> Ann <$> zonk env t <*> zonk env ty
  _ -> return t

quote :: Int -> Value -> TC Term
quote l = \case
  VUniverse k -> return $ Universe k
  VUMax ks -> return $ UMax ks
  VPi ic a b -> Pi ic <$> quote l a <*> quote (l+1) (b (vVar l))
  VLam ic f -> Lam ic <$> quote (l+1) (f (vVar l))
  VSigma a b -> Sigma <$> quote l a <*> quote (l+1) (b (vVar l))
  VPair a b -> Pair <$> quote l a <*> quote l b
  VW a b -> W <$> quote l a <*> quote (l+1) (b (vVar l))
  VSup a f -> Sup <$> quote l a <*> quote l f
  VId t a b -> Id <$> quote l t <*> quote l a <*> quote l b
  VRefl t -> Refl <$> quote l t
  VMeta i -> lookupMeta i >>= \case
    Just t -> return t 
    Nothing -> return (Meta i)
  VData name args -> Data name <$> mapM (quote l) args
  VCon name args -> Con name <$> mapM (quote l) args
  VNeutral n -> quoteNeutral l n

quoteNeutral :: Int -> Neutral -> TC Term
quoteNeutral l = \case
  NVar i -> return $ Var (l - i - 1)
  NApp n v ic -> App <$> quoteNeutral l n <*> quote l v <*> pure ic
  NFst n -> Fst <$> quoteNeutral l n
  NSnd n -> Snd <$> quoteNeutral l n
  NMeta i -> lookupMeta i >>= \case 
      Just t -> return t 
      Nothing -> return (Meta i)
  NWRec m s n -> WRec <$> quote l m <*> quote l s <*> quoteNeutral l n
  NCase n branches -> Case <$> quoteNeutral l n <*> mapM quoteBranch branches
    where quoteBranch (p, (env, t)) = (,) p <$> quote l (eval env t)

unify :: Int -> Value -> Value -> TC ()
unify l v1 v2 = do
  v1' <- force v1
  v2' <- force v2
  case (v1', v2') of
    (VMeta i, VMeta j) | i == j -> return ()
    (VMeta i, _) -> solve l i v2'
    (_, VMeta j) -> solve l j v1'
    
    (VUniverse k1, VUniverse k2) | k1 == k2 -> return ()
    (VUMax ks1, VUMax ks2) | ks1 == ks2 -> return ()
    (VPi ic1 a1 b1, VPi ic2 a2 b2) | ic1 == ic2 -> 
      unify l a1 a2 >> unify (l+1) (b1 (vVar l)) (b2 (vVar l))
    (VSigma a1 b1, VSigma a2 b2) -> 
      unify l a1 a2 >> unify (l+1) (b1 (vVar l)) (b2 (vVar l))
    (VW a1 b1, VW a2 b2) -> 
      unify l a1 a2 >> unify (l+1) (b1 (vVar l)) (b2 (vVar l))
    (VLam _ f, VLam _ g) -> unify (l+1) (f (vVar l)) (g (vVar l))
    (VLam _ f, _) -> unify (l+1) (f (vVar l)) (doApply v2' (vVar l) Expl)
    (_, VLam _ g) -> unify (l+1) (doApply v1' (vVar l) Expl) (g (vVar l))
    (VPair a1 b1, VPair a2 b2) -> unify l a1 a2 >> unify l b1 b2
    (VSup a1 f1, VSup a2 f2) -> unify l a1 a2 >> unify l f1 f2
    (VId t1 a1 b1, VId t2 a2 b2) -> unify l t1 t2 >> unify l a1 a2 >> unify l b1 b2
    (VRefl x, VRefl y) -> unify l x y
    (VData n1 args1, VData n2 args2) | n1 == n2 -> zipWithM_ (unify l) args1 args2
    (VCon n1 args1, VCon n2 args2) | n1 == n2 -> zipWithM_ (unify l) args1 args2
    (VNeutral n1, VNeutral n2) -> unifyNeutral l n1 n2
    _ -> do
      t1 <- quote l v1'
      t2 <- quote l v2'
      throwError $ "Mismatch: " ++ show t1 ++ " /= " ++ show t2

force :: Value -> TC Value
force (VMeta i) = lookupMeta i >>= \case
  Just t -> force (eval [] t) 
  Nothing -> return (VMeta i)
force v = return v

solve :: Int -> Int -> Value -> TC ()
solve l i v = do
  term <- quote l v
  solveMeta i term

unifyNeutral :: Int -> Neutral -> Neutral -> TC ()
unifyNeutral l n1 n2 = case (n1, n2) of
  (NVar i, NVar j) | i == j -> return ()
  (NApp f1 a1 ic1, NApp f2 a2 ic2) | ic1 == ic2 -> 
    unifyNeutral l f1 f2 >> unify l a1 a2
  (NFst k1, NFst k2) -> unifyNeutral l k1 k2
  (NSnd k1, NSnd k2) -> unifyNeutral l k1 k2
  (NMeta i, NMeta j) | i == j -> return ()
  _ -> throwError "Neutral Mismatch"

insertImplicits :: Context -> Term -> Type -> TC Term
insertImplicits ctx t ty = do
  ty' <- force ty
  case ty' of
    VPi Impl a b -> do
      m <- freshMeta a
      let mVal = eval (map (\(i,_,_,_) -> vVar i) ctx) m
      insertImplicits ctx (App t m Impl) (b mVal)
    _ -> return t

check :: Context -> Term -> Type -> TC ()
check ctx (Lam ic t) ty = do
  ty' <- force ty
  case ty' of
    VPi ic' a b | ic == ic' -> 
      check ((length ctx, Nothing, a, ic) : ctx) t (b (vVar (length ctx)))
    VPi Impl a b | ic == Expl -> do
      check ctx (Lam ic t) (b (vVar (length ctx)))
    _ -> throwError "Lambda type mismatch"

check ctx (Pair a b) ty = do
  ty' <- force ty
  case ty' of
    VSigma tA tB -> do
      check ctx a tA
      check ctx b (tB (eval (map (\(i,_,_,_) -> vVar i) ctx) a))
    _ -> throwError "Pair type mismatch"

check ctx (Pi ic a b) ty = do
  ty' <- force ty
  case ty' of
    VUniverse k -> do
      check ctx a (VUniverse k)
      let aVal = eval (map (\(i,_,_,_) -> vVar i) ctx) a
      check ((length ctx, Nothing, aVal, ic) : ctx) b (VUniverse k)
    _ -> throwError "Pi must be checked against Universe"

check ctx (Sigma a b) ty = do
  ty' <- force ty
  case ty' of
    VUniverse k -> do
      check ctx a (VUniverse k)
      let aVal = eval (map (\(i,_,_,_) -> vVar i) ctx) a
      check ((length ctx, Nothing, aVal, Expl) : ctx) b (VUniverse k)
    _ -> throwError "Sigma must be checked against Universe"

check ctx (W a b) ty = do
  ty' <- force ty
  case ty' of
    VUniverse k -> do
      check ctx a (VUniverse k)
      let aVal = eval (map (\(i,_,_,_) -> vVar i) ctx) a
      check ((length ctx, Nothing, aVal, Expl) : ctx) b (VUniverse k)
    _ -> throwError "W must be checked against Universe"

check ctx (Meta i) expected = return ()
check ctx (Let val ty body) expected = do
  check ctx ty (VUniverse 0)
  let tyVal = eval (map (\(i,_,_,_) -> vVar i) ctx) ty
  check ctx val tyVal
  let valVal = eval (map (\(i,_,_,_) -> vVar i) ctx) val
  check ((length ctx, Nothing, tyVal, Expl) : ctx) body expected

check ctx t expected = do
  tType <- infer ctx t
  unify (length ctx) tType expected

infer :: Context -> Term -> TC Type
infer ctx = \case
  Var i -> case [ty | (j,_,ty,_) <- ctx, i == j] of
    (ty:_) -> return ty
    [] -> throwError "Scope Error"
  Universe k -> return (VUniverse (k + 1))
  UMax ks -> return (VUniverse (maximum ks + 1))
  Meta i -> throwError "Cannot infer type of bare Meta"
  
  Pi ic a b -> do
    tA <- infer ctx a
    case tA of
      VUniverse i -> do
        tB <- infer ((length ctx, Nothing, eval (map (\(i,_,_,_) -> vVar i) ctx) a, ic) : ctx) b
        case tB of
          VUniverse j -> return (VUniverse (max i j))
          _ -> throwError "Pi Codomain not a Type"
      _ -> throwError "Pi Domain not a Type"

  Lam ic t -> do
    domMeta <- freshMeta (VUniverse 0)
    let domVal = eval [] domMeta
    codMeta <- freshMeta (VUniverse 0)
    let codVal = eval [vVar 0] codMeta
    check ((length ctx, Nothing, domVal, ic) : ctx) t codVal
    return (VPi ic domVal (\x -> codVal))

  App f x ic -> do
    fType <- infer ctx f
    fType' <- force fType
    case fType' of
      VPi Impl a b | ic == Expl -> do
        m <- freshMeta a
        let fType'' = b (eval (map (\(i,_,_,_) -> vVar i) ctx) m)
        infer ctx (App (App f m Impl) x ic)
      VPi ic' a b | ic == ic' -> do
        check ctx x a
        return (b (eval (map (\(i,_,_,_) -> vVar i) ctx) x))
      _ -> throwError "App: Not a function"

  Ann t ty -> do
    check ctx ty (VUniverse 0) 
    let tyVal = eval (map (\(i,_,_,_) -> vVar i) ctx) ty
    check ctx t tyVal
    return tyVal

  Sigma a b -> do
    tA <- infer ctx a
    case tA of
      VUniverse i -> do
        tB <- infer ((length ctx, Nothing, eval (map (\(i,_,_,_) -> vVar i) ctx) a, Expl) : ctx) b
        case tB of
          VUniverse j -> return (VUniverse (max i j))
          _ -> throwError "Sigma Codomain not a Type"
      _ -> throwError "Sigma Domain not a Type"
      
  Pair a b -> throwError "Cannot infer Pair"
  
  Fst p -> infer ctx p >>= \t -> force t >>= \case
    VSigma a _ -> return a
    _ -> throwError "Fst not Sigma"
    
  Snd p -> infer ctx p >>= \t -> force t >>= \case
    VSigma _ b -> return (b (doFst (eval (map (\(i,_,_,_) -> vVar i) ctx) p)))
    _ -> throwError "Snd not Sigma"

  W a b -> do
    tA <- infer ctx a
    case tA of
      VUniverse i -> do
        tB <- infer ((length ctx, Nothing, eval (map (\(i,_,_,_) -> vVar i) ctx) a, Expl) : ctx) b
        case tB of
          VUniverse j -> return (VUniverse (max i j))
          _ -> throwError "W Codomain not a Type"
      _ -> throwError "W Domain not a Type"
  
  Sup a f -> do
    aType <- infer ctx a
    fType <- infer ctx f
    fType' <- force fType
    case fType' of
      VPi _ dom cod -> do
        unify (length ctx) aType dom
        return (VW aType cod)
      _ -> throwError "Sup second arg not a function"
  
  WRec m s t -> do
    throwError "WRec inference not implemented"
  
  Id t a b -> do 
     check ctx t (VUniverse 0)
     let tVal = eval (map (\(i,_,_,_) -> vVar i) ctx) t
     check ctx a tVal
     check ctx b tVal
     return (VUniverse 0)
     
  Refl t -> do
    ty <- infer ctx t
    let v = eval (map (\(i,_,_,_) -> vVar i) ctx) t
    return (VId ty v v)
    
  Case scrut branches -> do
    scrutTy <- infer ctx scrut
    inferCase ctx scrutTy branches
  
  Data name args -> return (VUniverse 0)
  
  Con name args -> throwError "Cannot infer constructor type without context"

inferCase :: Context -> Type -> [(Pattern, Term)] -> TC Type
inferCase ctx ty [] = throwError "Empty case"
inferCase ctx ty ((pat, body) : rest) = do
  (ctx', bindings) <- checkPattern ctx ty pat
  bodyTy <- infer ctx' body
  return bodyTy

checkPattern :: Context -> Type -> Pattern -> TC (Context, [(Int, Type)])
checkPattern ctx ty PVar = 
  return ((length ctx, Nothing, ty, Expl) : ctx, [(length ctx, ty)])
checkPattern ctx ty PWild = return (ctx, [])
checkPattern ctx ty (PCon name pats) = do
  throwError "Constructor pattern checking not fully implemented"

main :: IO ()
main = do
  putStrLn "--- Advanced Eleborator ---"

  let result = runTC $ do
        let idType = Pi Expl (Universe 0) (Universe 0)
        let idTerm = Lam Expl (Var 0)
        
        check [] idTerm (eval [] idType)
        
        finalTerm <- zonk [] idTerm
        return finalTerm

  case result of
    Left e -> putStrLn $ "Error: " ++ e
    Right t -> do
      putStrLn "SUCCESS!"
      putStrLn "Simple identity function (Type -> Type):"
      print t
      
  let result2 = runTC $ do
        hole <- freshMeta (VUniverse 0)
        
        let partialTerm = Ann (Lam Expl (Var 0)) (Pi Expl hole hole)
        let expectedType = Pi Expl (Universe 0) (Universe 0)
        
        check [] partialTerm (eval [] expectedType)
        
        solveConstraints
        
        finalTerm <- zonk [] partialTerm
        return finalTerm
  
  case result2 of
    Left e -> putStrLn $ "\nError: " ++ e
    Right t -> do
      putStrLn "\nSUCCESS - Hole solved!"
      putStrLn "Identity with meta solved to Universe 0:"
      print t
      
  let result3 = runTC $ do
        let u0 = Universe 0
        
        check [] (Pair u0 u0) (VSigma (VUniverse 0) (\_ -> VUniverse 0))
        
        ty <- infer [] (Sigma (Universe 0) (Universe 0))
        
        finalTerm <- zonk [] (Pair u0 u0)
        return (finalTerm, ty)
  
  case result3 of
    Left e -> putStrLn $ "\nError: " ++ e
    Right (t, ty) -> do
      putStrLn "\nSUCCESS - Pair!"
      putStrLn "Pair (Type, Type):"
      print t
      case runTC (quote 0 ty) of
        Left err -> putStrLn $ "Quote error: " ++ err
        Right tyTerm -> do
          putStrLn "Has type (which is in Universe 1):"
          print tyTerm
      
  let result4 = runTC $ do
        hole1 <- freshMeta (VUniverse 1)
        hole2 <- freshMeta (VUniverse 1)
        
        let funcType = Pi Expl hole1 hole2
        
        check [] funcType (VUniverse 1)
        
        solveConstraints
        
        finalTerm <- zonk [] funcType
        return finalTerm
  
  case result4 of
    Left e -> putStrLn $ "\nError: " ++ e
    Right t -> do
      putStrLn "\nFunction type with holes at universe 1:"
      print t