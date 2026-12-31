import Guide.FiberInclusion
import Guide.PredicateExtension
import Guide.Quantifiers

/-! II.5.14. Every elementary topos is locally cartesian closed.
We first represent maps out of a variable fiber product, then impose
the equation making them maps in a slice. -/
namespace Guide.Topos
open CategoryTheory Limits MonoidalCategory
open Guide.Representability Guide.FiberInclusion Guide.PredicateExtension
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [ChosenFiniteProducts C] [CartesianClosed C]
variable {X Y : C} (g : X ⟶ Y)

/-- Ordinary products already have the required right adjoint in the
base. Passing to a variable fiber product only restricts its predicates. -/
theorem predicatesOnFiber (K : Classifier C) :
    (Maps (fiber g) K.Ω).IsRepresentable :=
  predicates K ((Over.forgetAdjStar Y).comp (exp.adjunction X)) (incl g) (square g)

/-- Carry an additional parameter A through the same argument and curry
it into the target. This represents relations on the fiber product. -/
theorem relationsOnFiber (K : Classifier C) (A : C) :
    (Maps (fiber g) (A ⟹ K.Ω)).IsRepresentable := by
  apply curryMaps
  letI : ∀ Z, Mono (A ◁ incl g Z) := fun Z => productMono A (incl g Z)
  exact predicates K (((Over.forgetAdjStar Y).comp (exp.adjunction X)).comp (exp.adjunction A))
    (fun Z => A ◁ incl g Z) (fun f => productSquare A (square g f))

theorem mapsOnFiber (K : Classifier C) (A : C) :
    (Maps (fiber g) A).IsRepresentable :=
  arbitraryTarget K A (relationsOnFiber g K A) (predicatesOnFiber g K)

/-- An arrow into B over X is an ordinary arrow into its domain whose
composite with the structure map is the projection to X. -/
theorem sliceMaps (K : Classifier C) (B : Over X) :
    (Maps (Over.pullback g) B).IsRepresentable := by
  refine byRestriction (mapsOnFiber g K B.left) (mapsOnFiber g K X)
    (fun _ h => h.left) (fun _ _ => rfl) (fun _ _ _ h => Over.OverMorphism.ext h)
    B.hom (fun Z => ((Over.pullback g).obj Z).hom) ?_ ?_
  · exact fun f => Over.w ((Over.pullback g).map f)
  · intro Z h
    constructor
    · rintro ⟨a, rfl⟩
      exact Over.w a
    · exact fun w => ⟨Over.homMk h w, rfl⟩

theorem dependentProducts (K : Classifier C) :
    (Over.pullback g).IsLeftAdjoint :=
  leftAdjoint _ (sliceMaps g K)

/-- A chosen dependent product and its adjunction for use in later proofs. -/
def piOver (K : Classifier C) : Over X ⥤ Over Y :=
  letI := dependentProducts g K
  (Over.pullback g).rightAdjoint

def pullbackAdj (K : Classifier C) : Over.pullback g ⊣ piOver g K :=
  letI := dependentProducts g K
  Adjunction.ofIsLeftAdjoint (Over.pullback g)

attribute [local instance] Over.chosenFiniteProducts

/-- Construct exponentials in each slice by composing the two adjunctions. -/
def sliceClosed (K : Classifier C) (Y : C) : CartesianClosed (Over Y) :=
  LocalClosure.sliceClosed Y fun g => dependentProducts g K

/-- Elementary topos axioms suffice. Neither images nor colimits nor
any pre-existing local cartesian closure are assumed. -/
theorem locallyCartesianClosed [HasClassifier C] (Y : C) :
    Nonempty (CartesianClosed (Over Y)) := by
  obtain ⟨K⟩ := HasClassifier.exists_classifier (C := C)
  exact ⟨sliceClosed K Y⟩

/-- The universal quantifier now exists without a separate closure
hypothesis on the slice. -/
theorem universalQuantifier [HasClassifier C] :
    (Subobject.pullback g).IsLeftAdjoint := by
  obtain ⟨K⟩ := HasClassifier.exists_classifier (C := C)
  exact (Quantifiers.forallAdj (pullbackAdj g K)).isLeftAdjoint

/-- A formulation using the products supplied by finite limits. -/
theorem ofFiniteLimits {D : Type u} [Category.{v} D] [HasFiniteLimits D] [HasClassifier D]
    (closed : @CartesianClosed D _ (ChosenFiniteProducts.ofFiniteProducts D)) (T : D) :
    Nonempty (CartesianClosed (Over T)) := by
  letI := ChosenFiniteProducts.ofFiniteProducts D
  letI : CartesianClosed D := closed
  exact locallyCartesianClosed T

end
end Guide.Topos
