import Mathlib.CategoryTheory.Closed.Cartesian

/-! II.5.06. This adjunction works for any fixed target W in a CCC.
Taking W to be a classifier gives the power-object case. -/
namespace Guide.Powers
open CategoryTheory MonoidalCategory CartesianClosed
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [ChosenFiniteProducts C] [CartesianClosed C]
variable {X Y Z W : C}

def swap (f : X ⟶ Y ⟹ W) : Y ⟶ X ⟹ W :=
  curry ((β_ X Y).hom ≫ uncurry f)

theorem swap_swap (f : X ⟶ Y ⟹ W) : swap (swap f) = f := by
  unfold swap
  rw [uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

theorem swap_natural (k : Z ⟶ X) (f : X ⟶ Y ⟹ W) :
    swap (k ≫ f) = swap f ≫ (pre k).app W := by
  unfold swap
  rw [uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]
  exact (MonoidalClosed.curry_pre_app k ((β_ X Y).hom ≫ uncurry f)).symm

def power (W : C) : Cᵒᵖ ⥤ C := internalHom.flip.obj W

def powerAdj (W : C) : (power W).rightOp ⊣ power W :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => {
      toFun := fun f => swap f.unop
      invFun := fun f => (swap f).op
      left_inv := fun f => Quiver.Hom.unop_inj (swap_swap f.unop)
      right_inv := fun f => swap_swap f }
    homEquiv_naturality_left_symm := by
      intro X' X Y k f
      exact Quiver.Hom.unop_inj (swap_natural k f)
    homEquiv_naturality_right := by
      intro X Y Y' f k
      exact swap_natural k.unop f.unop }

end
end Guide.Powers
