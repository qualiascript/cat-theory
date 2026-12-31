import Guide.Plus
import Guide.SheafDensity
import Mathlib.CategoryTheory.Sites.LeftExact

/-! II.7. On a small site the concrete double-plus construction gives
the left exact reflection used in the density argument. -/
namespace Guide.Descent
open CategoryTheory Limits Opposite
attribute [local instance] Types.instFunLike Types.instConcreteCategory
noncomputable section
universe u
variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Mathlib obtains left exactness of plus from filtered colimits in types. -/
theorem plusLeftExact : PreservesFiniteLimits (J.plusFunctor (Type u)) := by
  infer_instance

/-- The left adjoint here is the actual double-plus functor. -/
def doublePlusAdj : plusPlusSheaf J (Type u) ⊣ sheafToPresheaf J (Type u) :=
  plusPlusAdjunction J (Type u)

theorem doublePlusLeftExact : PreservesFiniteLimits (plusPlusSheaf J (Type u)) := by
  infer_instance

/-- A map into a sheaf extends uniquely across the double-plus unit. -/
theorem extend_unique {P : Cᵒᵖ ⥤ Type u} (F : Sheaf J (Type u)) (a : P ⟶ F.val) :
    ∃! b : J.plusObj (J.plusObj P) ⟶ F.val, J.toSheafify P ≫ b = a :=
  ⟨J.sheafifyLift a F.cond, J.toSheafify_sheafifyLift a F.cond,
    J.sheafifyLift_unique a F.cond⟩

/-- The unit is invertible precisely for presheaves satisfying descent. -/
theorem isSheaf_iff_unit_iso (P : Cᵒᵖ ⥤ Type u) :
    Presheaf.IsSheaf J P ↔ IsIso (J.toSheafify P) := by
  refine ⟨J.isIso_toSheafify, fun h => ?_⟩
  exact (Presheaf.isSheaf_of_iso_iff (J := J) (asIso (J.toSheafify P))).mpr (J.sheafify_isSheaf P)

/-- The small-site instance discharges the abstract sheafification
hypothesis in the density proof. -/
def smallSiteDensity (F : Sheaf J (Type u)) : IsColimit (presentation F) :=
  density F

end
end Guide.Descent
