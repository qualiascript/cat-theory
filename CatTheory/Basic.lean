/-! I.1–2. Composition follows the guide: `f ≫ g` means first f, then g. -/
namespace CatTheory

universe u v w

class Category (C : Type u) where
  Hom : C → C → Type v
  id (X : C) : Hom X X
  comp {X Y Z : C} : Hom X Y → Hom Y Z → Hom X Z
  id_comp {X Y : C} (f : Hom X Y) : comp (id X) f = f
  comp_id {X Y : C} (f : Hom X Y) : comp f (id Y) = f
  assoc {W X Y Z : C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h)

scoped infixr:10 " ⟶ " => Category.Hom
scoped infixr:80 " ≫ " => Category.comp
scoped notation "𝟙" => Category.id
attribute [simp] Category.id_comp Category.comp_id Category.assoc

variable {C : Type u} [Category.{u,v} C]

structure Iso (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv : hom ≫ inv = 𝟙 X
  inv_hom : inv ≫ hom = 𝟙 Y

structure Functor (C : Type u) (D : Type w) [Category C] [Category D] where
  obj : C → D
  map {X Y : C} : (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id (X : C) : map (𝟙 X) = 𝟙 (obj X)
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g

abbrev Endofunctor (C : Type u) [Category C] := Functor C C

instance types : Category (Type u) where
  Hom X Y := X → Y
  id _ := id
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Existence and uniqueness, keeping the witness inside Prop. -/
def UniqueSolution {A : Sort u} (P : A → Prop) : Prop :=
  ∃ a, P a ∧ ∀ b, P b → b = a

/-- A bijection given by explicit mutually inverse functions. -/
structure Bijection (A : Type u) (B : Type w) where
  toFun : A → B
  fromFun : B → A
  leftInv (a : A) : fromFun (toFun a) = a
  rightInv (b : B) : toFun (fromFun b) = b

end CatTheory
