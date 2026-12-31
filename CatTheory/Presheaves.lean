import CatTheory.Basic

/-! I.8, II.1 and II.7. Identity elements, universal elements and density. -/
namespace CatTheory

universe u v w w'

structure Psh (C : Type u) [Category.{u,v} C] where
  obj : C → Type w
  res {X Y : C} : (X ⟶ Y) → obj Y → obj X
  res_id {X : C} (x : obj X) : res (𝟙 X) x = x
  res_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (z : obj Z) :
    res (f ≫ g) z = res f (res g z)

namespace Psh
variable {C : Type u} [Category.{u,v} C] {X Y Z : C}

structure Trans (F : Psh.{u,v,w} C) (G : Psh.{u,v,w'} C) where
  app (X : C) : F.obj X → G.obj X
  natural {X Y : C} (f : X ⟶ Y) (y : F.obj Y) :
    app X (F.res f y) = G.res f (app Y y)

theorem Trans.ext {F G : Psh C} {a b : Trans F G}
    (h : ∀ X x, a.app X x = b.app X x) : a = b := by
  cases a; cases b
  congr
  exact funext fun X => funext (h X)

def yo (X : C) : Psh C where
  obj Y := Y ⟶ X
  res f g := f ≫ g
  res_id := Category.id_comp
  res_comp := Category.assoc

variable {F : Psh.{u,v,w} C} {G : Psh.{u,v,w'} C}

def fromElement (x : F.obj X) : Trans (yo X) F where
  app _ f := F.res f x
  natural f g := F.res_comp f g x

/-- Restrict the identity at X along f. Naturality determines the whole map. -/
theorem at_arrow (a : Trans (yo X) F) (f : Y ⟶ X) :
    a.app Y f = F.res f (a.app X (𝟙 X)) := by
  simpa [yo] using a.natural f (𝟙 X)

def yoneda (X : C) (F : Psh C) : Bijection (Trans (yo X) F) (F.obj X) where
  toFun a := a.app X (𝟙 X)
  fromFun := fromElement
  leftInv a := Trans.ext fun _ f => (at_arrow a f).symm
  rightInv x := F.res_id x

def Trans.thenMap {H : Psh C} (a : Trans F G) (b : Trans G H) : Trans F H where
  app X x := b.app X (a.app X x)
  natural f y := by rw [a.natural, b.natural]

theorem natural_target (a : Trans (yo X) F) (t : Trans F G) :
    (yoneda X G).toFun (a.thenMap t) = t.app X ((yoneda X F).toFun a) := rfl

theorem natural_source (a : Trans (yo X) F) (f : Y ⟶ X) :
    (yoneda Y F).toFun ((fromElement (F := yo X) (X := Y) f).thenMap a) =
      F.res f ((yoneda X F).toFun a) := by
  change a.app Y (𝟙 Y ≫ f) = F.res f (a.app X (𝟙 X))
  rw [Category.id_comp, at_arrow a f]

/-- The inverse sends f to postcomposition with f. -/
def fullyFaithful (X Y : C) : Bijection (Trans (yo X) (yo Y)) (X ⟶ Y) :=
  yoneda X (yo Y)

/-- A natural isomorphism of probes gives actual inverse arrows in C. -/
def recoverIso (a : Trans (yo X) (yo Y)) (b : Trans (yo Y) (yo X))
    (ab : ∀ Z f, b.app Z (a.app Z f) = f)
    (ba : ∀ Z g, a.app Z (b.app Z g) = g) : Iso X Y where
  hom := a.app X (𝟙 X)
  inv := b.app Y (𝟙 Y)
  hom_inv := (at_arrow b _).symm.trans (ab X (𝟙 X))
  inv_hom := (at_arrow a _).symm.trans (ba Y (𝟙 Y))

/-- (X,x) is terminal in the category of elements precisely when each y
has a unique arrow f into X carrying x back to y. -/
def TerminalElement (x : F.obj X) : Prop :=
  ∀ (Y : C) (y : F.obj Y), UniqueSolution (fun f : Y ⟶ X => F.res f x = y)

theorem representable_iff (F : Psh C) (X : C) :
    (∃ a : Trans (yo X) F, ∀ Y y, UniqueSolution (fun f => a.app Y f = y)) ↔
      ∃ x : F.obj X, TerminalElement (F := F) x := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.app X (𝟙 X), fun Y y => ?_⟩
    have h := (yoneda X F).leftInv a
    change fromElement (F := F) (X := X) (a.app X (𝟙 X)) = a at h
    have hy := ha Y y
    rw [← h] at hy
    exact hy
  · rintro ⟨x, hx⟩
    exact ⟨fromElement x, hx⟩

/-- A cocone over (X,x) ↦ yo X. Every arrow in the category of elements
is of the form (Y, F.res f x) → (X,x), so compatibility suffices as written. -/
structure Cocone (F : Psh.{u,v,w} C) (G : Psh.{u,v,w'} C) where
  leg (X : C) : F.obj X → Trans (yo X) G
  compat {X Y Z : C} (f : Y ⟶ X) (x : F.obj X) (g : Z ⟶ Y) :
    (leg Y (F.res f x)).app Z g = (leg X x).app Z (g ≫ f)

def canonical (F : Psh C) : Cocone F F where
  leg _ := fromElement
  compat f x g := (F.res_comp g f x).symm

def descend (k : Cocone F G) : Trans F G where
  app X x := (k.leg X x).app X (𝟙 X)
  natural f y := by rw [k.compat, Category.id_comp, at_arrow]

/-- The canonical cocone is a colimit: every other cocone factors through
it by exactly one natural transformation. No choice of representatives. -/
theorem density (k : Cocone F G) : UniqueSolution (fun t : Trans F G =>
    ∀ X x Y (f : Y ⟶ X), t.app Y (((canonical F).leg X x).app Y f) =
      (k.leg X x).app Y f) := by
  refine ⟨descend k, ?_, ?_⟩
  · intro X x Y f
    change (k.leg Y (F.res f x)).app Y (𝟙 Y) = _
    rw [k.compat, Category.id_comp]
  · intro t ht
    apply Trans.ext
    intro X x
    simpa [canonical, fromElement, F.res_id, descend] using ht X x X (𝟙 X)

end Psh
end CatTheory
