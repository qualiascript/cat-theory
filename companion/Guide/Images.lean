import Guide.Powers
import Guide.PredicateExtension
import Mathlib.CategoryTheory.Limits.Shapes.Images

/-! II.5. Images from the classifier and exponentials. The kernel pair
of restriction along f parametrizes pairs of predicates agreeing on f.
Equalize their transposes to get the smallest subobject containing f. -/
namespace Guide.Images
open CategoryTheory Limits MonoidalCategory ChosenFiniteProducts
open Guide.Powers
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [ChosenFiniteProducts C] [CartesianClosed C]
variable {X Y T W : C}

/-- Testing after a map is the same as restricting each predicate. -/
theorem test_iff (f : X ⟶ Y) (p q : T ⟶ Y ⟹ W) :
    f ≫ swap p = f ≫ swap q ↔ p ≫ (pre f).app W = q ≫ (pre f).app W := by
  have inj : Function.Injective (swap : (X ⟶ T ⟹ W) → (T ⟶ X ⟹ W)) :=
    Function.LeftInverse.injective swap_swap
  rw [← inj.eq_iff, swap_natural, swap_natural, swap_swap, swap_swap]

/-- Regard an ordinary predicate as a family indexed by the terminal object. -/
def name (p : Y ⟶ W) : 𝟙_ C ⟶ Y ⟹ W :=
  CartesianClosed.curry (fst Y _ ≫ p)

theorem name_pre (p : Y ⟶ W) (f : X ⟶ Y) :
    name p ≫ (pre f).app W = name (f ≫ p) := by
  unfold name
  exact (MonoidalClosed.curry_pre_app f (fst Y _ ≫ p)).trans
    (by rw [← Category.assoc, whiskerRight_fst, Category.assoc]; rfl)

theorem name_injective : Function.Injective (name : (Y ⟶ W) → (𝟙_ C ⟶ Y ⟹ W)) := by
  intro p q h
  have e := CartesianClosed.curry_injective h
  simpa using congrArg (fun k => lift (𝟙 Y) (toUnit Y) ≫ k) e

variable [HasFiniteLimits C] (K : Classifier C) (f : X ⟶ Y)

/-- The two universal predicates agreeing after restriction along f. -/
abbrev tests := pullback ((pre f).app K.Ω) ((pre f).app K.Ω)
abbrev first : tests K f ⟶ Y ⟹ K.Ω := pullback.fst _ _
abbrev second : tests K f ⟶ Y ⟹ K.Ω := pullback.snd _ _

def candidate : MonoFactorisation f where
  I := equalizer (swap (first K f)) (swap (second K f))
  m := equalizer.ι _ _
  e := equalizer.lift f ((test_iff f (first K f) (second K f)).mpr pullback.condition)
  fac := equalizer.lift_ι _ _

/-- Every pair agreeing on f also agrees on the candidate image. -/
theorem agree (p q : Y ⟶ K.Ω) (h : f ≫ p = f ≫ q) :
    (candidate K f).m ≫ p = (candidate K f).m ≫ q := by
  let m := (candidate K f).m
  have w : name p ≫ (pre f).app K.Ω = name q ≫ (pre f).app K.Ω := by
    rw [name_pre, name_pre, h]
  let k : 𝟙_ C ⟶ tests K f := pullback.lift (name p) (name q) w
  have e := (test_iff m (first K f) (second K f)).mp (equalizer.condition _ _)
  apply name_injective
  rw [← name_pre, ← name_pre]
  have a : k ≫ first K f = name p := pullback.lift_fst _ _ _
  have b : k ≫ second K f = name q := pullback.lift_snd _ _ _
  rw [← a, ← b, Category.assoc, Category.assoc]
  exact congrArg (k ≫ ·) e

/-- For any competing mono take its characteristic predicate and truth.
Their agreement supplies the required factorization of the candidate. -/
theorem minimal (M : MonoFactorisation f) :
    ∃ l, l ≫ M.m = (candidate K f).m := by
  have h := (PredicateExtension.factors K M.m f).mp ⟨M.e, M.fac⟩
  have w := agree K f (K.χ M.m) (terminal.from Y ≫ K.truth) (by
    rw [← Category.assoc, h, terminal.comp_from])
  rw [← Category.assoc, terminal.comp_from] at w
  exact (PredicateExtension.factors K M.m _).mpr w

def factorisation : ImageFactorisation f where
  F := candidate K f
  isImage := {
    lift := fun M => (minimal K f M).choose
    lift_fac := fun M => (minimal K f M).choose_spec }

/-- Install locally when using Mathlib's image or existential functor. -/
theorem hasImages (K : Classifier C) : HasImages C :=
  ⟨fun f => HasImage.mk (factorisation K f)⟩

end
end Guide.Images
