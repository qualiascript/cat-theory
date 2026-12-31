import Guide.Classifier
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Order.Heyting.Basic

/-! II.5.08. Construct implication by equalizing two characteristic maps.
No exponentials or Boolean logic are required for the adjunction. -/
namespace Guide.Classification
open CategoryTheory Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasPullbacks C]
variable (K : Classifier C) {X : C}

omit [HasTerminal C] in
/-- Restrict to U, then view the result inside X again. -/
theorem restrict_inf (U A : Subobject X) :
    (Subobject.map U.arrow).obj ((Subobject.pullback U.arrow).obj A) = U ⊓ A := by
  have h : Subobject.mk U.arrow ⊓ A =
      (Subobject.map U.arrow).obj ((Subobject.pullback U.arrow).obj A) :=
    Subobject.inf_eq_map_pullback (MonoOver.mk' U.arrow) A
  rw [Subobject.mk_arrow] at h
  exact h.symm

theorem agree (U A B : Subobject X) :
    U.arrow ≫ K.χ A.arrow = U.arrow ≫ K.χ B.arrow ↔ U ⊓ A = U ⊓ B := by
  rw [← (representation K).homEquiv.injective.eq_iff,
    Functor.RepresentableBy.homEquiv_comp, Functor.RepresentableBy.homEquiv_comp]
  have eval (S : Subobject X) : (representation K).homEquiv (K.χ S.arrow) = S :=
    (representation K).homEquiv.apply_symm_apply S
  rw [eval, eval, ← restrict_inf, ← restrict_inf U B, (Subobject.map_obj_injective U.arrow).eq_iff]
  rfl

variable [HasEqualizers C]

def implication (A B : Subobject X) : Subobject X :=
  Subobject.mk (equalizer.ι (K.χ A.arrow) (K.χ (A ⊓ B).arrow))

theorem implication_adj (U A B : Subobject X) :
    U ≤ implication K A B ↔ U ⊓ A ≤ B := by
  conv_rhs => rw [← inf_eq_left, inf_assoc, eq_comm, ← agree K]
  let f := K.χ A.arrow
  let g := K.χ (A ⊓ B).arrow
  constructor
  · intro h
    have w := Subobject.ofLEMk_comp (X := U) (f := equalizer.ι f g) h
    rw [← w, Category.assoc, Category.assoc]
    exact congrArg (fun k => Subobject.ofLEMk U (equalizer.ι f g) h ≫ k)
      (equalizer.condition f g)
  · intro h
    exact Subobject.le_mk_of_comm (equalizer.lift U.arrow h) (equalizer.lift_ι _ _)

/-- II.4.06 in order language. A bounded lattice with right adjoints
to meet already has the entire Heyting algebra structure. -/
def ofMeetAdjunction {L : Type*} [Lattice L] [BoundedOrder L] (imp : L → L → L)
    (h : ∀ a b c, a ≤ imp b c ↔ a ⊓ b ≤ c) : HeytingAlgebra L where
  himp := imp
  compl a := imp a ⊥
  le_himp_iff := h
  himp_bot _ := rfl

/-- The extra assumptions here supply joins by image of a copairing,
and bottom by the initial subobject. -/
def subobjectHeyting [HasImages C] [HasBinaryCoproducts C] [HasInitial C]
    [InitialMonoClass C] (X : C) : HeytingAlgebra (Subobject X) :=
  ofMeetAdjunction (implication K) (implication_adj K)

theorem curry_implication (A B D : Subobject X) :
    implication K (A ⊓ B) D = implication K A (implication K B D) := by
  apply eq_of_forall_le_iff
  intro U
  rw [implication_adj, implication_adj, implication_adj, inf_assoc]

omit [HasTerminal C] [HasPullbacks C] [HasEqualizers C] in
/-- The join really is the image of the copairing in Mathlib. -/
theorem joinImage [HasImages C] [HasBinaryCoproducts C] (A B : Subobject X) :
    A ⊔ B = Subobject.mk (image.ι (coprod.desc A.arrow B.arrow)) := by
  have h : Subobject.mk A.arrow ⊔ Subobject.mk B.arrow =
      Subobject.mk (image.ι (coprod.desc A.arrow B.arrow)) := rfl
  simpa using h

end
end Guide.Classification
