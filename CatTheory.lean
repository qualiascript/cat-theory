import CatTheory.Basic
import CatTheory.Presheaves
import CatTheory.Lifting
import CatTheory.Trees
import CatTheory.Diagonal
import CatTheory.Kan
import CatTheory.Sieves
import CatTheory.Interchange

/-!
# Selected arguments from cattheory.org

Run `lake build` from the repository root. Only Lean's prelude is needed.
In the namespace `CatTheory`, `f ≫ g` reads left to right like `f . g` in the notes.
`UniqueSolution P` means exactly one witness satisfies P.

* I.8 → II.1 → II.7. Start with `Psh.at_arrow`. Evaluating at the identity
  recovers a transformation from a representable (`Psh.yoneda`), detects
  isomorphic objects (`Psh.recoverIso`) and characterizes a terminal element
  (`Psh.representable_iff`). Apply the same trick to each leg of a cocone
  to obtain its unique factorization (`Psh.density`).
* I.9 → II.12. `pullback_of_equalizer` constructs a pullback. A commuting
  square gives a map into it. A filler needs an additional lifting hypothesis
  (`square_without_lift`). That hypothesis survives base change
  (`pullback_stable`), so the argument applies to every horn inclusion.
* I.10. `Algebra.lambek` gives the inverse of the structure map. For
  X + C × C, compare `Trees.initial` and `Trees.terminal`. Try `Trees.endless`
  with X empty. It branches forever, whereas a finite tree would need a leaf.
* I.12. `Diagonal.lawvere` isolates the evaluation laws used in the proof.
  Compare `Diagonal.noUniversalApp` for set functions with `Combinators.y_fixed`
  for terms. `Diagonal.cantor` also rules out a countable product of copies
  of 2 in FinSet via `Diagonal.noFiniteProduct`.
* II.2. `Adjunction.leftKan` proves the universal property for an arbitrary
  functor H. The calculation in the notes is the case H = id.
* II.6–7. `Psh.classifier` classifies restriction-stable subsets by sieves.
  Compare `Psh.glues_maximal` and `Psh.glues_empty_iff`. The first holds
  for every presheaf, so testing only the maximal sieve cannot prove gluing
  on every cover. `Psh.representable_fails` gives a counterexample when
  all sieves cover. The general sheafification theorem is outside this proof.
* II.8. `eckmannHilton` derives equality of units, equality of operations,
  commutativity and associativity from two-sided units and interchange.
-/
