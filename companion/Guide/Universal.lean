import Guide.Existential
import Mathlib.CategoryTheory.Category.GaloisConnection

/-! II.5. Base change for universal quantification follows from
base change for existential quantification on the transposed square. -/
namespace Guide.Topos
open CategoryTheory Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [ChosenFiniteProducts C] [CartesianClosed C] [HasClassifier C]
variable {X Y Z P : C}

/-- The dependent product restricted to subobjects. -/
def forallAlong (f : X ⟶ Y) : Subobject X ⥤ Subobject Y :=
  Quantifiers.allSub (pullbackAdj f (HasClassifier.exists_classifier (C := C)).some)

def forallAdj (f : X ⟶ Y) : Subobject.pullback f ⊣ forallAlong f :=
  Quantifiers.forallAdj (pullbackAdj f (HasClassifier.exists_classifier (C := C)).some)

theorem le_forall (f : X ⟶ Y) (T : Subobject Y) (S : Subobject X) :
    T ≤ (forallAlong f).obj S ↔ (Subobject.pullback f).obj T ≤ S :=
  ((forallAdj f).gc T S).symm

/-- Over a pullback square, substituting into ∀ amounts to quantifying
the substituted predicate over the new fiber. -/
theorem forall_beckChevalley {f : X ⟶ Y} {g : Z ⟶ Y} {s : P ⟶ X} {q : P ⟶ Z}
    (sq : IsPullback s q f g) (S : Subobject X) :
    (Subobject.pullback g).obj ((forallAlong f).obj S) =
      (forallAlong q).obj ((Subobject.pullback s).obj S) := by
  apply eq_of_forall_le_iff
  intro T
  rw [← exists_le, le_forall, beckChevalley sq.flip, exists_le, le_forall]

end
end Guide.Topos
