import Mathlib.CategoryTheory.Topos.Classifier
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Presheaf
import Mathlib.CategoryTheory.Closed.Cartesian

/-! II.5. The representing object of the subobject presheaf carries a
canonical truth arrow. Currying its universal property gives membership. -/
namespace Guide.Classification
open CategoryTheory Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasPullbacks C]
variable {W X U : C}

/-- Equality of subobjects permits a change of pullback apex. -/
theorem truthSquare (t : ⊤_ C ⟶ W) (f : X ⟶ W) (m : U ⟶ X) [Mono m] :
    (Subobject.pullback f).obj (Subobject.mk t) = Subobject.mk m ↔
      IsPullback m (terminal.from U) f t := by
  refine ⟨fun h => ?_, fun h => Subobject.pullback_obj_mk h.flip⟩
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback t f)] at h
  exact (IsPullback.of_hasPullback t f).flip.of_iso
    (Subobject.isoOfMkEqMk _ _ h) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (Subsingleton.elim _ _) (by simp) (by simp)

/-- Pulling truth back is a natural bijection, with inverse the classifier map. -/
def representation (K : Classifier C) : (Subobject.presheaf C).RepresentableBy K.Ω where
  homEquiv {X} := {
    toFun := fun f => (Subobject.pullback f).obj (Subobject.mk K.truth)
    invFun := fun S => K.χ (Subobject.arrow S)
    left_inv := by
      intro f
      exact (K.uniq _ f ((truthSquare _ _ _).mp (Subobject.mk_arrow _).symm)).symm
    right_inv := by
      intro S
      exact ((truthSquare _ _ _).mpr (K.isPullback (Subobject.arrow S))).trans
        (Subobject.mk_arrow S) }
  homEquiv_comp f g := Subobject.pullback_comp f g (Subobject.mk K.truth)

variable (e : (Subobject.presheaf C).RepresentableBy W)

/-- The global element corresponding to the maximal subobject of 1. -/
def truth : ⊤_ C ⟶ W := e.homEquiv.symm (⊤ : Subobject (⊤_ C))

theorem universal : e.homEquiv (𝟙 W) = Subobject.mk (truth e) := by
  let S : Subobject W := e.homEquiv (𝟙 W)
  have eval {X : C} (f : X ⟶ W) : (Subobject.pullback f).obj S = e.homEquiv f := by
    have h := e.homEquiv_comp f (𝟙 W)
    rw [Category.comp_id] at h
    exact h.symm
  have ht : e.homEquiv (truth e) = (⊤ : Subobject (⊤_ C)) :=
    e.homEquiv.apply_symm_apply (⊤ : Subobject (⊤_ C))
  change S = _
  apply le_antisymm
  · apply Subobject.le_mk_of_comm (terminal.from _)
    apply e.homEquiv.injective
    rw [e.homEquiv_comp, ht, ← eval]
    change (Subobject.pullback (terminal.from (S : C))).obj ⊤ = _
    rw [Subobject.pullback_top]
    exact (congrArg (Subobject.pullback S.arrow).obj (Subobject.mk_arrow S).symm |>.trans
      (Subobject.pullback_self S.arrow)).symm
  · have h : Subobject.mk (pullback.snd S.arrow (truth e)) = ⊤ := by
      rw [← Subobject.pullback_obj, eval, ht]
    letI := (Subobject.isIso_iff_mk_eq_top _).mpr h
    apply Subobject.mk_le_of_comm (inv (pullback.snd S.arrow (truth e)) ≫ pullback.fst _ _)
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem classify (f : X ⟶ W) (m : U ⟶ X) [Mono m] :
    e.homEquiv f = Subobject.mk m ↔ IsPullback m (terminal.from U) f (truth e) := by
  rw [← truthSquare, ← universal e]
  have h := e.homEquiv_comp f (𝟙 W)
  rw [Category.comp_id] at h
  rw [h]
  rfl

def ofRepresentation (e : (Subobject.presheaf C).RepresentableBy W) : Classifier C where
  Ω := W
  truth := truth e
  χ m := e.homEquiv.symm (Subobject.mk m)
  isPullback m := (classify e _ m).mp (e.homEquiv.apply_symm_apply _)
  uniq m _ f h := e.homEquiv.eq_symm_apply.mpr ((classify e f m).mpr h)

theorem classifier_iff : HasClassifier C ↔ (Subobject.presheaf C).IsRepresentable := by
  constructor
  · rintro ⟨⟨K⟩⟩
    exact (representation K).isRepresentable
  · rintro ⟨⟨W, ⟨r⟩⟩⟩
    exact ⟨⟨ofRepresentation r⟩⟩

open MonoidalCategory CartesianClosed
variable [ChosenFiniteProducts C] [CartesianClosed C] (K : Classifier C) (Y : C)

/-- Products are written with the element first and the parameter second. -/
def relations (Z : C) : Subobject (Y ⊗ Z) ≃ (Z ⟶ Y ⟹ K.Ω) :=
  (representation K).homEquiv.symm.trans ((exp.adjunction Y).homEquiv Z K.Ω)

/-- The relation classified by evaluation. -/
def membership : Subobject (Y ⊗ (Y ⟹ K.Ω)) :=
  (representation K).homEquiv ((exp.ev Y).app K.Ω)

/-- The parameter map need not be monic. Its uniqueness is exactly currying
followed by the uniqueness of the classifying arrow. -/
theorem membership_pullback {Z : C} (R : Subobject (Y ⊗ Z)) :
    ∃! f : Z ⟶ Y ⟹ K.Ω, (Subobject.pullback (Y ◁ f)).obj (membership K Y) = R := by
  have formula (f : Z ⟶ Y ⟹ K.Ω) :
      (Subobject.pullback (Y ◁ f)).obj (membership K Y) = (relations K Y Z).symm f := by
    change _ = (representation K).homEquiv (uncurry f)
    rw [uncurry_eq, Functor.RepresentableBy.homEquiv_comp]
    rfl
  refine ⟨relations K Y Z R, ?_, ?_⟩
  · exact (formula _).trans ((relations K Y Z).symm_apply_apply R)
  · intro f h
    rw [formula] at h
    exact (relations K Y Z).symm_apply_eq.mp h

end
end Guide.Classification
