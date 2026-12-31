import Guide.Families
import Mathlib.Order.Heyting.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Concrete tests of the scope of II.3–5. -/
namespace Guide.LogicExamples
open Guide.Families
universe u v

/-- II.3. A singleton indexing fiber is sufficient for the original
intuition about undoing substitution. -/
def undo {X Y : Type u} (g : X → Y) (A : Y → Type u) (y : Y)
    [Unique {x // g x = y}] : BaseChange.ReindexedSum g A y ≃ A y :=
  (BaseChange.split g A y).trans {
    toFun := Prod.snd
    invFun := fun a => (default, a)
    left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl }

/-- Reindexing by doubling keeps the half-length as the new index. -/
theorem doubled (T : Type) (n : ℕ) :
    (reindex (fun k : ℕ => 2 * k)).obj (fun k => Fin k → T) n = (Fin (2*n) → T) := rfl

/-- A one-point base with two points over it duplicates a singleton
fiber in the total space after reindexing. -/
def duplicate : (Σ b, (reindex (fun _ : Bool => ())).obj (fun _ => Unit) b) ≃ Bool where
  toFun z := z.1
  invFun b := ⟨b, ()⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- II.4. The equalizer of the constant false and true functions on Unit
has no points. After collapsing parallel arrows they agree, so the
identity on Unit equalizes them and would have to factor through it. -/
theorem equalizerLost :
    let f : Unit → Bool := fun _ => false
    let g : Unit → Bool := fun _ => true
    (Nonempty (Unit → Bool) ∧ ¬ Nonempty (Unit → {x // f x = g x})) ∧
      ∀ (R : Type) [Subsingleton R] (collapse : (Unit → Bool) → R), collapse f = collapse g := by
  refine ⟨⟨⟨fun _ => false⟩, ?_⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  rintro ⟨h⟩
  exact Bool.false_ne_true (h ()).property

theorem dne_iff_em (L : Type u) [HeytingAlgebra L] :
    (∀ a : L, aᶜᶜ ≤ a) ↔ (∀ a : L, a ⊔ aᶜ = ⊤) := by
  constructor
  · intro h a
    apply top_unique
    apply le_trans _ (h (a ⊔ aᶜ))
    rw [compl_sup_distrib, inf_compl_self, compl_bot]
  · intro h a
    calc
      aᶜᶜ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [h, inf_top_eq]
      _ ≤ a := by rw [inf_sup_left, compl_inf_self, sup_bot_eq]; exact inf_le_right

section
local instance : BiheytingAlgebra (Fin 3) := LinearOrder.toBiheytingAlgebra

theorem middle :
    ¬ (1 : Fin 3)ᶜᶜ ≤ 1 ∧ (1 : Fin 3) ⊔ 1ᶜ ≠ ⊤ := by decide
end

/-- If the exponent were reversed the two function types would always
be equivalent. The empty domain makes the difference visible. -/
theorem exponentOrder : ¬ Nonempty ((Empty → Unit) ≃ (Unit → Empty)) := by
  rintro ⟨e⟩
  exact Empty.elim (e Empty.elim ())

/-- II.5. Classification by the image predicate commutes with the map to Y. -/
theorem imageFiber {X : Type u} {Y : Type v} (f : X → Y) (hf : Function.Injective f) :
    ∃ e : X ≃ {y // y ∈ Set.range f}, ∀ x, (e x).val = f x :=
  ⟨Equiv.ofInjective f hf, fun _ => rfl⟩

theorem boolClassifier {X : Type u} {Y : Type v} (f : X → Y)
    [DecidablePred (fun y => y ∈ Set.range f)] (y : Y) :
    decide (y ∈ Set.range f) = true ↔ ∃ x, f x = y := decide_eq_true_iff

theorem constantFamily :
    ¬ Function.Injective (fun _ : Bool => (Set.univ : Set Unit)) :=
  fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

/-- Copairing can duplicate witnesses to the same point. -/
theorem copair :
    ¬ Function.Injective (Sum.elim (@id Unit) (@id Unit)) := by
  intro h
  have bad := h (show Sum.elim (@id Unit) (@id Unit) (.inl ()) =
    Sum.elim (@id Unit) (@id Unit) (.inr ()) from rfl)
  cases bad

/-- The cardinal obstruction used in the finite-set example. An initial
algebra for 1 + (-) would supply just such an equivalence by Lambek. -/
theorem noFiniteSuccessor (X : Type u) [Fintype X] : ¬ Nonempty ((Unit ⊕ X) ≃ X) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit] at h
  omega

end Guide.LogicExamples
