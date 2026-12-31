import Guide.LocalClosure
import Mathlib.CategoryTheory.Subobject.Basic

/-! II.3–5. Pass from families of witnesses to predicates. The right
adjoint restricts to monomorphisms, while the left uses images. -/
namespace Guide.Quantifiers
open CategoryTheory Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {X Y : C} {g : X ⟶ Y} {P : Over X ⥤ Over Y}

/-- A mono over X is subterminal in the slice. By the hom equivalence
there is still at most one map into its dependent product. -/
theorem monoPi (adj : Over.pullback g ⊣ P) (A : MonoOver X) :
    Mono (P.obj ((MonoOver.forget X).obj A)).hom := by
  let V := P.obj ((MonoOver.forget X).obj A)
  constructor
  intro T f h w
  let Z := Over.mk (f ≫ V.hom)
  let s : Z ⟶ V := Over.homMk f rfl
  let t : Z ⟶ V := Over.homMk h w.symm
  suffices s = t from congrArg (fun k : Z ⟶ V => k.left) this
  apply (adj.homEquiv Z ((MonoOver.forget X).obj A)).symm.injective
  apply Over.OverMorphism.ext
  apply (cancel_mono A.arrow).mp
  let e := adj.homEquiv Z ((MonoOver.forget X).obj A)
  exact (Over.w (e.symm s)).trans (Over.w (e.symm t)).symm

def allOver (adj : Over.pullback g ⊣ P) : MonoOver X ⥤ MonoOver Y :=
  MonoOver.lift P (monoPi adj)

def allSub (adj : Over.pullback g ⊣ P) : Subobject X ⥤ Subobject Y :=
  Subobject.lower (allOver adj)

def forallAdj (adj : Over.pullback g ⊣ P) : Subobject.pullback g ⊣ allSub adj :=
  Subobject.lowerAdjunction (adj.restrictFullyFaithful (MonoOver.fullyFaithfulForget Y)
    (MonoOver.fullyFaithfulForget X) (Iso.refl _) (Iso.refl _))

attribute [local instance] Over.chosenFiniteProducts

theorem both [HasImages C] [CartesianClosed (Over Y)] (g : X ⟶ Y) :
    ∃ Q : Subobject X ⥤ Subobject Y,
      Nonempty (Subobject.exists g ⊣ Subobject.pullback g) ∧
      Nonempty (Subobject.pullback g ⊣ Q) := by
  letI := LocalClosure.hasPi g
  exact ⟨_, ⟨Subobject.existsPullbackAdj g⟩, ⟨forallAdj (Adjunction.ofIsLeftAdjoint _)⟩⟩

end

section Predicates
open Families
variable {X Y : Type u} (g : X → Y) (A : X → Type u) (y : Y)

/-- Reading a sum as a proposition hides the choice of witness. -/
theorem inhabited_sum :
    Nonempty ((depSum g).obj A y) ↔ ∃ x, g x = y ∧ Nonempty (A x) := by
  constructor
  · rintro ⟨⟨⟨x, h⟩, a⟩⟩
    exact ⟨x, h, ⟨a⟩⟩
  · rintro ⟨x, h, ⟨a⟩⟩
    exact ⟨⟨⟨x, h⟩, a⟩⟩

/-- The backward direction assembles actual data and uses choice. -/
theorem inhabited_product :
    Nonempty ((depProd g).obj A y) ↔ ∀ x, g x = y → Nonempty (A x) := by
  constructor
  · rintro ⟨s⟩ x h
    exact ⟨s ⟨x, h⟩⟩
  · exact fun h => ⟨fun p => Classical.choice (h p.val p.property)⟩

/-- For predicates the entire chain of adjunctions is constructive. -/
theorem predicate_adj (S : Set X) (T : Set Y) :
    (g '' S ⊆ T ↔ S ⊆ g ⁻¹' T) ∧ (g ⁻¹' T ⊆ S ↔ T ⊆ Set.kernImage g S) := by
  refine ⟨Set.image_subset_iff, ?_⟩
  constructor
  · intro h y hy x hx
    exact h (show g x ∈ T from hx.symm ▸ hy)
  · intro h x hx
    exact h hx rfl

/-- One inhabited fiber and one empty fiber over the same base point. -/
theorem one_is_not_all :
    ∃ B : Bool → Type, Nonempty ((depSum (fun _ => ())).obj B ()) ∧
      ¬ Nonempty ((depProd (fun _ => ())).obj B ()) := by
  refine ⟨fun b => if b then Empty else Unit, ⟨⟨⟨false, rfl⟩, ()⟩⟩, ?_⟩
  rintro ⟨s⟩
  exact Empty.elim (s ⟨true, rfl⟩)

end Predicates
end Guide.Quantifiers
