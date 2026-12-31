import CatTheory.Presheaves
import Mathlib.CategoryTheory.Limits.Presheaf

/-! I.8 and II.7. Compare the two treatments of a probe without introducing
global instances or changing the original, dependency-free library. -/
namespace Guide.Bridge
open CategoryTheory Opposite

universe u v
variable {C : Type u} [Category.{v} C] {X Y : C}

/-- Interpret Mathlib data in the small interface used in the first proofs.
The instance is local to this file. Arrow types and composition are unchanged. -/
local instance asGuide : CatTheory.Category.{u,v} C where
  Hom X Y := X ⟶ Y
  id X := 𝟙 X
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

def restrict (P : Cᵒᵖ ⥤ Type v) : CatTheory.Psh C where
  obj X := P.obj (op X)
  res f x := P.map f.op x
  res_id {X} x := congrFun (P.map_id (op X)) x
  res_comp f g x := congrFun (P.map_comp g.op f.op) x

variable {P : Cᵒᵖ ⥤ Type v}

def probe (α : yoneda.obj X ⟶ P) :
    CatTheory.Psh.Trans (CatTheory.Psh.yo X) (restrict P) where
  app Y := α.app (op Y)
  natural f g := congrFun (α.naturality f.op) g

/-- The element extracted by each version of Yoneda is definitionally the same. -/
theorem sameElement (α : yoneda.obj X ⟶ P) :
    (CatTheory.Psh.yoneda X (restrict P)).toFun (probe α) = yonedaEquiv α := rfl

/-- In Mathlib notation, recover the original component formula using the
guide's proof. Only the adapter above depends on the custom definitions. -/
theorem atArrow (α : yoneda.obj X ⟶ P) (f : Y ⟶ X) :
    α.app (op Y) f = P.map f.op (yonedaEquiv α) :=
  CatTheory.Psh.at_arrow (probe α) f

/-- II.7. Equality of maps out of P can be checked on all its probes.
Here the density cocone is Mathlib's, indexed by the opposite of P.Elements. -/
theorem probesDetermine {Q : Cᵒᵖ ⥤ Type v} {s t : P ⟶ Q}
    (agree : ∀ (X : C) (α : yoneda.obj X ⟶ P), α ≫ s = α ≫ t) : s = t := by
  apply (Presheaf.colimitOfRepresentable P).hom_ext
  intro j
  exact agree _ ((Presheaf.coconeOfRepresentable P).ι.app j)

end Guide.Bridge
