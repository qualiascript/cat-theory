import Guide.CompatiblePredicates
import Guide.Existential

/-! II.5.06. Build a colimit from a limit of power objects. Finiteness
enters only when supplying the limit of the reversed power diagram. -/
namespace Guide.Topos
open CategoryTheory Limits
open Guide.CompatiblePredicates Guide.PredicateExtension
noncomputable section
universe u v w t
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [ChosenFiniteProducts C] [CartesianClosed C] (K : Classifier C)

section Diagram
variable {J : Type w} [Category.{t} J] (F : J ⥤ C) [HasLimit (diagram K.Ω F)]

/-- Restrict the evaluation cocone to the joint image of its legs. -/
def generated : JointImage K (CompatiblePredicates.evaluation K.Ω F) :=
  jointImage K _

/-- Embed the target into its power object by singletons. The extension
there lands in the singleton subobject on every leg, hence on their joint
image. Cancel the singleton mono to recover the given cocone. -/
theorem mediator (s : Cocone F) :
    ∃ m : (generated K F).cocone.pt ⟶ s.pt,
      ∀ j, (generated K F).cocone.ι.app j ≫ m = s.ι.app j := by
  let i := PredicateExtension.singleton K s.pt
  letI : Mono i := singletonMono K s.pt
  obtain ⟨l, hl⟩ := extendPower (F := F) (W := K.Ω) (A := s.pt)
    (fun j => s.ι.app j ≫ i) (by
      intro j k f
      dsimp only
      rw [← Category.assoc, s.w])
  obtain ⟨m, hm⟩ := (generated K F).factors i l (fun j => ⟨s.ι.app j, (hl j).symm⟩)
  refine ⟨m, fun j => (cancel_mono i).mp ?_⟩
  rw [Category.assoc, hm, ← Category.assoc, JointImage.fac]
  exact hl j

/-- The extension on the ambient power object may be nonunique. On the
joint image the legs determine every map. -/
def colimitFromPowers : ColimitCocone F where
  cocone := (generated K F).cocone
  isColimit := {
    desc := fun s => (mediator K F s).choose
    fac := fun s => (mediator K F s).choose_spec
    uniq := fun s m h => (generated K F).hom_ext m _ fun j =>
      (h j).trans ((mediator K F s).choose_spec j).symm }

end Diagram

/-- A limit of the opposite shape suffices, for diagrams of any size. -/
theorem colimitsOfOppositeLimits (K : Classifier C) (J : Type w) [Category.{t} J]
    [HasLimitsOfShape Jᵒᵖ C] : HasColimitsOfShape J C :=
  ⟨fun F => HasColimit.mk (colimitFromPowers K F)⟩

/-- Every elementary topos has all finite colimits. -/
theorem finiteColimits [HasClassifier C] : HasFiniteColimits C := by
  obtain ⟨K⟩ := HasClassifier.exists_classifier (C := C)
  exact ⟨fun J _ _ => colimitsOfOppositeLimits K J⟩

/-- Specialize to the products already supplied by finite limits. -/
theorem finiteColimitsOfFiniteLimits {D : Type u} [Category.{v} D] [HasFiniteLimits D]
    [HasClassifier D] (closed : @CartesianClosed D _ (ChosenFiniteProducts.ofFiniteProducts D)) :
    HasFiniteColimits D := by
  letI := ChosenFiniteProducts.ofFiniteProducts D
  letI : CartesianClosed D := closed
  exact finiteColimits

/-- II.5.07–08. Images and coproducts give joins, and the initial
subobject gives bottom. The earlier equalizer supplies implication. -/
def subobjectLogic [HasClassifier C] (X : C) : HeytingAlgebra (Subobject X) := by
  letI : HasImages C := hasImages C
  letI : HasFiniteColimits C := finiteColimits
  letI : InitialMonoClass C := ⟨fun X h => initial_mono X h⟩
  exact Classification.subobjectHeyting (HasClassifier.exists_classifier (C := C)).some X

end
end Guide.Topos
