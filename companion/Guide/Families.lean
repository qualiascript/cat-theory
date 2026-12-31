import Guide.BaseChange
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! II.3. Work in the pointwise category of type families. An arrow gives
one function at every index. Both adjunctions are natural in both families. -/
namespace Guide.Families
open CategoryTheory
universe u
variable {X Y : Type u} (g : X → Y)

/-- Sections are precisely choices of an element in every fiber. -/
def sections : {s : Y → X // Function.RightInverse s g} ≃
    ((y : Y) → {x // g x = y}) where
  toFun s y := ⟨s.val y, s.property y⟩
  invFun s := ⟨fun y => (s y).val, fun y => (s y).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reindex : (Y → Type u) ⥤ (X → Type u) where
  obj A x := A (g x)
  map f x := f (g x)
  map_id _ := rfl
  map_comp _ _ := rfl

def depSum : (X → Type u) ⥤ (Y → Type u) where
  obj B y := Σ p : {x // g x = y}, B p.val
  map f _ z := ⟨z.1, f z.1.val z.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def depProd : (X → Type u) ⥤ (Y → Type u) where
  obj B y := (p : {x // g x = y}) → B p.val
  map f _ s p := f p.val (s p)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restrict to the canonical witness at g x. In the reverse direction
transport the output of the map along the witness equality. -/
def sumHom (B : X → Type u) (A : Y → Type u) :
    ((depSum g).obj B ⟶ A) ≃ (B ⟶ (reindex g).obj A) where
  toFun f x b := f (g x) ⟨⟨x, rfl⟩, b⟩
  invFun f _ z := z.1.property ▸ f z.1.val z.2
  left_inv f := by
    funext y z
    rcases z with ⟨⟨x, h⟩, b⟩
    cases h
    rfl
  right_inv _ := rfl

def sumAdj : depSum g ⊣ reindex g :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sumHom g
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

/-- A map into a product assigns one output to each point over y.
The inverse evaluates at x with the reflexive equality. -/
def prodHom (A : Y → Type u) (B : X → Type u) :
    ((reindex g).obj A ⟶ B) ≃ (A ⟶ (depProd g).obj B) where
  toFun f _ a p := f p.val (cast (congrArg A p.property.symm) a)
  invFun f x a := f (g x) a ⟨x, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext y a p
    rcases p with ⟨x, h⟩
    cases h
    rfl

def prodAdj : reindex g ⊣ depProd g :=
  Adjunction.mkOfHomEquiv {
    homEquiv := prodHom g
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

/-- The earlier calculation in BaseChange is the actual family counit. -/
theorem counit_apply (A : Y → Type u) (y : Y) (z : BaseChange.ReindexedSum g A y) :
    (sumAdj g).counit.app A y z = BaseChange.forget g A y z := rfl

/-- II.4. Substitute A along g and take the product. The domain of
the resulting function is the fiber of g, and the codomain is A y. -/
def exponential (A : Y → Type u) (y : Y) :
    (depProd g).obj ((reindex g).obj A) y ≃ ({x // g x = y} → A y) where
  toFun f p := cast (congrArg A p.property) (f p)
  invFun f p := cast (congrArg A p.property.symm) (f p)
  left_inv f := by
    funext p
    rcases p with ⟨x, h⟩
    cases h
    rfl
  right_inv f := by
    funext p
    rcases p with ⟨x, h⟩
    cases h
    rfl

/-- II.3.09. Append gives an operation for every factorization, including
the infinitely many factorizations of zero. -/
def appendSections (T : Type) (n : ℕ) :
    (depProd (fun p : ℕ × ℕ => p.1 * p.2)).obj
      (fun p => (Fin p.1 → T) → (Fin p.2 → T) → Fin (p.1 + p.2) → T) n :=
  fun _ a b => Fin.append a b

end Guide.Families
