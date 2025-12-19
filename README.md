# Advanced Dependent Type Checker

A sophisticated dependently-typed proof assistant implementation in Haskell, featuring bidirectional type checking, metavariable elaboration, and support for advanced type theory constructs.

## Features

### Core Type System
- **Dependent Function Types (Π-types)**: Full dependent function types with explicit and implicit parameters
- **Dependent Product Types (Σ-types)**: Dependent pairs with first and second projections
- **Universe Hierarchy**: Stratified universe levels with `Universe k` preventing inconsistency
- **Universe Polymorphism**: `UMax` for universe level maximums enabling truly polymorphic definitions
- **Identity Types**: Propositional equality with reflexivity proofs
- **W-Types**: Well-founded trees for encoding inductive types

### Advanced Features

#### 1. Implicit Arguments
Functions can have implicit parameters that are automatically inserted and solved:
```haskell
-- Type signature with implicit parameter
Pi Impl (Universe 0) (Pi Expl (Var 0) (Var 1))

-- Automatic insertion during application
App f arg Impl  -- Implicit application
App f arg Expl  -- Explicit application
```

#### 2. Metavariable Elaboration
Holes in terms that are solved by unification:
```haskell
-- Create a metavariable
hole <- freshMeta (VUniverse 0)

-- Use in a term with holes
Ann (Lam Expl (Var 0)) (Pi Expl hole hole)

-- Type checker solves: hole = Universe 0
```

#### 3. Constraint-Based Type Checking
Deferred constraint solving for more flexible type inference:
- Unification constraints: `CUnify level value1 value2`
- Universe subtyping: `CSubUni k1 k2`
- Constraints solved after elaboration via `solveConstraints`

#### 4. Pattern Matching
Algebraic data types with constructor patterns:
```haskell
Case scrut [
  (PCon "Zero" [], body1),
  (PCon "Succ" [PVar], body2),
  (PWild, body3)
]
```

#### 5. Let Bindings
Local definitions with type annotations:
```haskell
Let value type body
```

## Architecture

### Core Components

#### AST (Term)
Surface syntax representation using De Bruijn indices:
- Variables: `Var Int`
- Types: `Universe Int`, `UMax [Int]`
- Functions: `Pi`, `Lam`, `App`
- Pairs: `Sigma`, `Pair`, `Fst`, `Snd`
- Data: `Data`, `Con`, `Case`
- Meta: `Meta Int` (holes)

#### Values
Runtime semantic values with closures:
- `VPi Value (Value -> Value)` - Function types with closures
- `VLam (Value -> Value)` - Lambda abstractions
- `VNeutral Neutral` - Stuck computations
- `VMeta Int` - Unsolved metavariables

#### Evaluation (NbE)
Normalization by Evaluation for efficient computation:
```haskell
eval :: Env -> Term -> Value
quote :: Int -> Value -> TC Term
```

#### Type Checking
Bidirectional type checking with:
- **Inference mode**: `infer :: Context -> Term -> TC Type`
- **Checking mode**: `check :: Context -> Term -> Type -> TC ()`

### Key Algorithms

#### Unification
Pattern unification for solving metavariables:
```haskell
unify :: Int -> Value -> Value -> TC ()
```
- Handles function types, pairs, W-types
- Eta-expansion for lambdas
- Occurs check via quoting

#### Zonking
Substitutes solved metavariables throughout terms:
```haskell
zonk :: Env -> Term -> TC Term
```

#### Implicit Insertion
Automatically inserts implicit arguments:
```haskell
insertImplicits :: Context -> Term -> Type -> TC Term
```

## Type Checking Rules

### Function Types
```
Γ ⊢ A : Type    Γ, x : A ⊢ B : Type
─────────────────────────────────────
Γ ⊢ (x : A) → B : Type


Γ, x : A ⊢ t : B
─────────────────
Γ ⊢ λx. t : (x : A) → B


Γ ⊢ f : (x : A) → B    Γ ⊢ a : A
──────────────────────────────────
Γ ⊢ f a : B[x := a]
```

### Dependent Pairs
```
Γ ⊢ A : Type    Γ, x : A ⊢ B : Type
─────────────────────────────────────
Γ ⊢ (x : A) × B : Type


Γ ⊢ a : A    Γ ⊢ b : B[x := a]
───────────────────────────────
Γ ⊢ (a, b) : (x : A) × B
```

### Universe Hierarchy
```
─────────────────
Γ ⊢ Typeᵢ : Typeᵢ₊₁
```

## Examples

### Example 1: Identity Function
```haskell
let idType = Pi Expl (Universe 0) (Universe 0)
let idTerm = Lam Expl (Var 0)

check [] idTerm (eval [] idType)
-- ✓ Lam Expl (Var 0) : Type → Type
```

### Example 2: Metavariable Solving
```haskell
hole <- freshMeta (VUniverse 0)

let partialTerm = Ann (Lam Expl (Var 0)) (Pi Expl hole hole)
let expectedType = Pi Expl (Universe 0) (Universe 0)

check [] partialTerm (eval [] expectedType)
solveConstraints

-- ✓ hole solved to Universe 0
-- Result: Ann (Lam Expl (Var 0)) (Pi Expl (Universe 0) (Universe 0))
```

### Example 3: Dependent Pairs
```haskell
let pairType = VSigma (VUniverse 0) (\_ -> VUniverse 0)
let pair = Pair (Universe 0) (Universe 0)

check [] pair pairType
-- ✓ (Type, Type) : Type × Type
-- Note: This type lives in Universe 1
```

### Example 4: Universe Polymorphism
```haskell
hole1 <- freshMeta (VUniverse 1)
hole2 <- freshMeta (VUniverse 1)

let funcType = Pi Expl hole1 hole2
check [] funcType (VUniverse 1)

-- ✓ Pi Expl (Meta 0) (Meta 1) : Type₁
```

## Implementation Details

### De Bruijn Indices
Variables use De Bruijn indices for alpha-equivalence:
- `Var 0` refers to the most recently bound variable
- `Var 1` refers to the second most recent, etc.
- Eliminates variable capture issues

### Closures in Values
Function types and lambdas use Haskell closures:
```haskell
VPi Value (Value -> Value)
VLam (Value -> Value)
```
This enables efficient evaluation without explicit substitution.

### Neutral Values
Represent stuck computations that can't reduce:
```haskell
data Neutral
  = NVar Int              -- Free variable
  | NApp Neutral Value    -- Application of neutral
  | NFst Neutral          -- First projection
  | NMeta Int             -- Unsolved metavariable
```

### Context Management
Context tracks variable bindings with their types and implicitness:
```haskell
type Context = [(Int, Maybe String, Type, Icit)]
--               ^    ^             ^     ^
--               |    |             |     +-- Explicit/Implicit
--               |    |             +-------- Type
--               |    +---------------------- Optional name
--               +--------------------------- De Bruijn level
```

## Building and Running

### Prerequisites
- GHC 8.10 or later
- Required packages: `mtl`, `containers`

### Compilation
```bash
ghc -O2 Main.hs -o type-checker
```

### Running
```bash
./type-checker
```

### Expected Output
```
--- Advanced Elaborator with Implicits & Polymorphism ---
SUCCESS!
Simple identity function (Type -> Type):
Lam Expl (Var 0)

SUCCESS - Hole solved!
Identity with meta solved to Universe 0:
Ann (Lam Expl (Var 0)) (Pi Expl (Universe 0) (Universe 0))

SUCCESS - Pair!
Pair (Type, Type):
Pair (Universe 0) (Universe 0)
Has type (which is in Universe 1):
Universe 1

Function type with holes at universe 1:
Pi Expl (Meta 0) (Meta 1)
```

## Future Enhancements

### Potential Extensions
- **Inductive Families**: Full support for indexed inductive types
- **Coinductive Types**: Infinite data structures
- **Cubical Features**: Path types and higher inductive types
- **Module System**: Namespace management and separate compilation
- **Theorem Proving Tactics**: Interactive proof construction
- **Type Class Resolution**: Ad-hoc polymorphism via instance search
- **Decidable Equality**: Automatic equality proofs for suitable types
- **Quotient Types**: Types with custom equivalence relations

### Optimizations
- **Lazy evaluation**: Defer computation until needed
- **Sharing**: Memoize evaluation results
- **Compilation**: Generate efficient code from checked terms
- **Parallel type checking**: Check independent definitions concurrently

## References

### Theoretical Background
- **Type Theory**: Martin-Löf's Intuitionistic Type Theory
- **NbE**: Normalization by Evaluation (Berger & Schwichtenberg)
- **Bidirectional Typing**: Inference and checking modes (Pierce & Turner)
- **Unification**: Pattern unification for dependent types (Miller)
- **Elaboration**: From surface syntax to core (Norell, Agda)

### Similar Systems
- **Agda**: Dependently typed programming language
- **Idris**: Practical dependently typed programming
- **Coq**: Interactive theorem prover
- **Lean**: Theorem prover and programming language
- **Epigram**: Research language for dependent types

## License

This is an educational implementation for learning dependent type theory and proof assistant design.

## Contributing

This project demonstrates advanced type checking techniques. Potential contributions:
- Additional examples demonstrating type system features
- Performance optimizations for large developments
- Better error messages with source locations
- Additional type system features (records, modules, etc.)
- Interactive REPL for exploration

## Acknowledgments

Inspired by implementations from:
- András Kovács (smalltt, elaboration-zoo)
- Agda development team
- Idris development team


# Thank You
- Animish Sharma