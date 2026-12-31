import Guide.Slices
import Mathlib.CategoryTheory.ChosenFiniteProducts.Over
import Mathlib.CategoryTheory.Closed.Cartesian
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! II.4. Products in slices, finite completeness and the two directions
of the local cartesian closure criterion. All product choices are local. -/
namespace Guide.LocalClosure
open CategoryTheory Limits MonoidalCategory
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C]

theorem finiteLimits [HasTerminal C] [∀ X : C, HasBinaryProducts (Over X)] :
    HasFiniteLimits C := by
  letI : ∀ {A B X : C} {f : A ⟶ X} {g : B ⟶ X}, HasLimit (cospan f g) :=
    fun {_ _ _ f g} =>
      (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd (Over.mk f) (Over.mk g))).hasPullback
  letI := hasPullbacks_of_hasLimit_cospan C
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

def baseClosed [ChosenFiniteProducts C] (T : C) (h : IsTerminal T)
    [ChosenFiniteProducts (Over T)] [CartesianClosed (Over T)] : CartesianClosed C :=
  cartesianClosedOfEquiv (Over.equivalenceOfIsTerminal h)

variable [HasPullbacks C] {X Y : C}
attribute [local instance] Over.chosenFiniteProducts

/-- First pull back along B, then postcompose with B. Mathlib puts B
on the left of the product, so the comparison interchanges projections. -/
def productIso (B : Over Y) :
    Over.pullback B.hom ⋙ Over.map B.hom ≅ tensorLeft B :=
  NatIso.ofComponents
    (fun A => Over.isoMk (pullbackSymmetry A.hom B.hom) (by simp))
    (by
      intro A A' f
      ext : 1
      change (Over.pullback B.hom |>.map f).left ≫ (pullbackSymmetry _ _).hom =
        (pullbackSymmetry _ _).hom ≫ (B ◁ f).left
      apply pullback.hom_ext <;> simp)

def sliceClosed (Y : C) (h : ∀ {X : C} (g : X ⟶ Y), (Over.pullback g).IsLeftAdjoint) :
    CartesianClosed (Over Y) := by
  apply CartesianClosed.mk
  intro B
  letI := h B.hom
  exact Exponentiable.mk B _ (((Adjunction.ofIsLeftAdjoint (Over.pullback B.hom)).comp
    (Over.mapPullbackAdj B.hom)).ofNatIsoLeft (productIso B))

/-- In a cartesian closed slice D, take A ↦ (B × A → B) in D/B.
This factors through the induced functor on arrows into the terminal
object. That induced functor has a right adjoint by pullback of the unit. -/
def toDoubleSlice (B : Over Y) : Over Y ⥤ Over B :=
  (Over.equivalenceOfIsTerminal (IsTerminal.ofUnique (𝟙_ (Over Y)))).inverse ⋙
    Over.post (tensorLeft B) ⋙ Over.map (ρ_ B).hom

def pullbackIso (g : X ⟶ Y) :
    toDoubleSlice (Over.mk g) ⋙ (Over.iteratedSliceEquiv (Over.mk g)).functor ≅
      Over.pullback g :=
  NatIso.ofComponents (fun A => Over.isoMk (pullbackSymmetry g A.hom) (by
    change (pullbackSymmetry _ _).hom ≫ pullback.snd _ _ =
      (Over.mk g ◁ ChosenFiniteProducts.toUnit A).left ≫ (ρ_ (Over.mk g)).hom.left
    simp
    exact (Over.whiskerLeft_left_fst (R := Over.mk g) (ChosenFiniteProducts.toUnit A)).symm)) (by
      intro A A' f
      ext : 1
      change (Over.mk g ◁ f).left ≫ (pullbackSymmetry _ _).hom =
        (pullbackSymmetry _ _).hom ≫ ((Over.pullback g).map f).left
      apply pullback.hom_ext <;> simp
      · exact Over.whiskerLeft_left_snd (R := Over.mk g) f
      · exact Over.whiskerLeft_left_fst (R := Over.mk g) f)

theorem hasPi [CartesianClosed (Over Y)] (g : X ⟶ Y) : (Over.pullback g).IsLeftAdjoint := by
  let B := Over.mk g
  letI : (Over.map (ρ_ B).hom).IsLeftAdjoint := (Over.mapIso (ρ_ B)).isLeftAdjoint_functor
  letI : (toDoubleSlice B).IsLeftAdjoint := by unfold toDoubleSlice; infer_instance
  exact Functor.isLeftAdjoint_of_iso (pullbackIso g)

theorem preserves [CartesianClosed (Over Y)] (g : X ⟶ Y) :
    PreservesColimits (Over.pullback g) := by
  letI := hasPi g
  infer_instance

def typeSliceClosed (T : Type u) : CartesianClosed (Over T) :=
  sliceClosed T fun g => ⟨_, ⟨Slices.pullbackPi g⟩⟩

/-- The criterion is local at each base Y. For local cartesian closure
apply it at every Y, with a terminal object in the base category. -/
theorem criterion (Y : C) : Nonempty (CartesianClosed (Over Y)) ↔
    ∀ {X : C} (g : X ⟶ Y), (Over.pullback g).IsLeftAdjoint := by
  constructor
  · rintro ⟨h⟩ X g
    exact hasPi g
  · exact fun h => ⟨sliceClosed Y h⟩

end
end Guide.LocalClosure
