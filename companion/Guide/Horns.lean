import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-! II.10–12. Use genuine simplicial sets for the higher chapters.
The quasicategory instances here use Mathlib's small universe. -/
namespace Guide.Horns
open CategoryTheory SSet HomotopicalAlgebra SSet.modelCategoryQuillen

theorem nerveIsQuasi (C : Type) [SmallCategory C] : Quasicategory (nerve C) :=
  inferInstance

theorem kanIsQuasi (S : SSet) [KanComplex S] : Quasicategory S := inferInstance

/-- Pull back a fibration by applying the general lifting lemma to each
member of the generating family J. The new lift uses the original lift. -/
theorem baseChange {P E B X : SSet.{u}} {s : P ⟶ E} {q : P ⟶ B}
    {p : E ⟶ X} {t : B ⟶ X} (sq : IsPullback s q p t) (hp : Fibration p) :
    Fibration q := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at hp ⊢
  intro A D i hi
  letI : HasLiftingProperty i p := hp i hi
  exact sq.hasLiftingProperty i

end Guide.Horns
