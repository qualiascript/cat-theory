import Guide.FiniteColimits
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.Category.HeytAlg
import Mathlib.Order.GaloisConnection.Basic

/-! II.5. Substitution preserves the Heyting operations. The two
adjunctions give the lattice laws, and Frobenius gives implication. -/
namespace Guide.Topos
open CategoryTheory Limits Opposite
open Guide.Classification
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [ChosenFiniteProducts C] [CartesianClosed C]
variable {X Y : C}

/-- Test against an arbitrary predicate on X. Moving it across the
existential adjunction twice reduces the claim to Frobenius reciprocity. -/
theorem pullback_implication (K : Classifier C) (g : X ⟶ Y) (A B : Subobject Y) :
    (Subobject.pullback g).obj (implication K A B) =
      implication K ((Subobject.pullback g).obj A) ((Subobject.pullback g).obj B) := by
  letI : HasClassifier C := ⟨⟨K⟩⟩
  apply eq_of_forall_le_iff
  intro S
  rw [← exists_le, implication_adj, implication_adj, ← exists_le, frobenius]

variable [HasClassifier C]
attribute [local instance] subobjectLogic

/-- Pullback is a right adjoint to ∃ and a left adjoint to ∀. -/
def substitution (g : X ⟶ Y) : HeytingHom (Subobject Y) (Subobject X) := by
  let K := (HasClassifier.exists_classifier (C := C)).some
  let adj := Quantifiers.forallAdj (pullbackAdj g K)
  exact {
    toFun := (Subobject.pullback g).obj
    map_inf' := fun _ _ => (existsAdj g).gc.u_inf
    map_sup' := fun _ _ => adj.gc.l_sup
    map_bot' := adj.gc.l_bot
    map_himp' := pullback_implication K g }

@[simp]
theorem substitution_apply (g : X ⟶ Y) (A : Subobject Y) :
    substitution g A = (Subobject.pullback g).obj A := rfl

/- Rewrite ordinary pullbacks too, so substitution distributes through
compound formulas. Mathlib already provides `Subobject.pullback_top`. -/
@[simp]
theorem pullback_inf (g : X ⟶ Y) (A B : Subobject Y) :
    (Subobject.pullback g).obj (A ⊓ B) =
      (Subobject.pullback g).obj A ⊓ (Subobject.pullback g).obj B :=
  map_inf (substitution g) A B

@[simp]
theorem pullback_sup (g : X ⟶ Y) (A B : Subobject Y) :
    (Subobject.pullback g).obj (A ⊔ B) =
      (Subobject.pullback g).obj A ⊔ (Subobject.pullback g).obj B :=
  map_sup (substitution g) A B

@[simp]
theorem pullback_bot (g : X ⟶ Y) : (Subobject.pullback g).obj ⊥ = ⊥ :=
  map_bot (substitution g)

@[simp]
theorem pullback_himp (g : X ⟶ Y) (A B : Subobject Y) :
    (Subobject.pullback g).obj (A ⇨ B) =
      (Subobject.pullback g).obj A ⇨ (Subobject.pullback g).obj B :=
  map_himp (substitution g) A B

/-- Negation is implication into false, even without excluded middle. -/
@[simp]
theorem pullback_negation (g : X ⟶ Y) (A : Subobject Y) :
    (Subobject.pullback g).obj Aᶜ = ((Subobject.pullback g).obj A)ᶜ :=
  map_compl (substitution g) A

/-- The subobject presheaf with values in Heyting algebras. -/
def Sub (C : Type u) [Category.{v} C] [HasFiniteLimits C] [ChosenFiniteProducts C]
    [CartesianClosed C] [HasClassifier C] : Cᵒᵖ ⥤ HeytAlg.{max u v} where
  obj X := HeytAlg.of (Subobject X.unop)
  map g := HeytAlg.ofHom (substitution g.unop)
  map_id _ := HeytAlg.ext fun A => Subobject.pullback_id A
  map_comp _ _ := HeytAlg.ext fun A => Subobject.pullback_comp _ _ A

@[simp]
theorem Sub_map_apply (g : X ⟶ Y) (A : Subobject Y) :
    (Sub C).map g.op A = (Subobject.pullback g).obj A := rfl

/-- Forgetting the operations recovers the same presheaf that the
classifier represents. -/
theorem Sub_forget : Sub C ⋙ forget HeytAlg = Subobject.presheaf C := rfl

/-- The original classifier still represents the underlying presheaf. -/
def Sub_representation (K : Classifier C) :
    (Sub C ⋙ forget HeytAlg).RepresentableBy K.Ω :=
  representation K

/-- Use the products supplied by finite limits. -/
def SubOfFiniteLimits {D : Type u} [Category.{v} D] [HasFiniteLimits D] [HasClassifier D]
    (closed : @CartesianClosed D _ (ChosenFiniteProducts.ofFiniteProducts D)) :
    Dᵒᵖ ⥤ HeytAlg.{max u v} := by
  letI := ChosenFiniteProducts.ofFiniteProducts D
  letI : CartesianClosed D := closed
  exact Sub D

end
end Guide.Topos
