import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! II.3. The counit forgets the witness of an index. -/
namespace Guide.BaseChange

universe u v w
open CategoryTheory

/-- In any category with pullbacks the canonical return map is the counit. -/
noncomputable def forgetIndex {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {X Y : C} (g : X ⟶ Y) (A : Over Y) :
    (Over.map g).obj ((Over.pullback g).obj A) ⟶ A :=
  (Over.mapPullbackAdj g).counit.app A

variable {X : Type u} {Y : Type v} (g : X → Y) (A : Y → Type w) (y : Y)

/-- The fibre of Σ_g (g* A) consists of a witness over y and data at its index. -/
abbrev ReindexedSum := Σ p : {x // g x = y}, A (g p.val)

/-- The family version of the counit computes by transporting along g x = y. -/
def forget (z : ReindexedSum g A y) : A y := z.1.property ▸ z.2

def split : ReindexedSum g A y ≃ {x // g x = y} × A y where
  toFun z := (z.1, forget g A y z)
  invFun z := ⟨z.1, z.1.property.symm ▸ z.2⟩
  left_inv := by
    rintro ⟨⟨x, h⟩, a⟩
    cases h
    rfl
  right_inv := by
    rintro ⟨⟨x, h⟩, a⟩
    cases h
    rfl

theorem forget_eq_snd (z : ReindexedSum g A y) :
    forget g A y z = (split g A y z).2 := rfl

/-- Even for unit-valued entries, a length-three vector has distinct splittings. -/
theorem addition_loses_split :
    ¬ Function.Injective (forget (fun p : ℕ × ℕ => p.1 + p.2) (fun n => Fin n → Unit) 3) := by
  intro h
  let V := ReindexedSum (fun p : ℕ × ℕ => p.1 + p.2) (fun n => Fin n → Unit) 3
  let a : V := ⟨⟨(0, 3), rfl⟩, fun _ => ()⟩
  let b : V := ⟨⟨(1, 2), rfl⟩, fun _ => ()⟩
  have eq : a = b := h (show forget _ _ 3 a = forget _ _ 3 b from rfl)
  have bad : (0 : ℕ) = 1 := congrArg (fun z : V => z.1.val.1) eq
  contradiction

end Guide.BaseChange
