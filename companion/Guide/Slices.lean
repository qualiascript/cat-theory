import Guide.Families
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Types.Shapes
import Mathlib.CategoryTheory.Adjunction.Limits

/-! II.3–4. Transfer both adjunctions to the slice of Type. We identify
reindexing by uniqueness of right adjoints, independently of Mathlib's
particular choice of pullback objects. -/
namespace Guide.Slices
open CategoryTheory Limits Guide.Families
noncomputable section
universe u
variable (X Y : Type u)

def total : (X → Type u) ⥤ Over X where
  obj A := Over.mk (Sigma.fst : (Σ x, A x) → X)
  map f := Over.homMk (fun z => ⟨z.1, f z.1 z.2⟩) rfl
  map_id _ := by ext : 1; rfl
  map_comp _ _ := by ext : 1; rfl

def fibers : Over X ⥤ (X → Type u) where
  obj A x := {a : A.left // A.hom a = x}
  map f _ a := ⟨f.left a.val, (congrFun (Over.w f) a.val).trans a.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def recoverFamily (A : X → Type u) : A ≅ (fibers X).obj ((total X).obj A) where
  hom x a := ⟨⟨x, a⟩, rfl⟩
  inv _ z := cast (congrArg A z.property) z.val.2
  hom_inv_id := rfl
  inv_hom_id := by
    funext x z
    change {p : Σ t, A t // p.1 = x} at z
    rcases z with ⟨⟨t, a⟩, h⟩
    change t = x at h
    cases h
    rfl

def recoverBundle (A : Over X) : (total X).obj ((fibers X).obj A) ≅ A :=
  Over.isoMk (Equiv.toIso {
    toFun := fun z => z.2.val
    invFun := fun a => ⟨A.hom a, a, rfl⟩
    left_inv := by
      rintro ⟨x, a, h⟩
      cases h
      rfl
    right_inv := fun _ => rfl }) (funext fun z => z.2.property)

def familiesOver : (X → Type u) ≌ Over X where
  functor := total X
  inverse := fibers X
  unitIso := NatIso.ofComponents (recoverFamily X) (by intros; rfl)
  counitIso := NatIso.ofComponents (recoverBundle X) (by intros; ext : 1; rfl)
  functor_unitIso_comp := by intro; ext : 1; rfl

variable {X Y} (g : X → Y)

/-- Flatten the two indices, retaining the original point of X. -/
def sumBundle (A : X → Type u) :
    (total Y).obj ((depSum g).obj A) ≅ (Over.map g).obj ((total X).obj A) :=
  Over.isoMk (Equiv.toIso {
    toFun := fun z => ⟨z.2.1.val, z.2.2⟩
    invFun := fun z => ⟨g z.1, ⟨z.1, rfl⟩, z.2⟩
    left_inv := by
      rintro ⟨y, ⟨x, h⟩, a⟩
      cases h
      rfl
    right_inv := fun _ => rfl }) (funext fun z => z.2.1.property)

def sumIso : (fibers X ⋙ depSum g) ⋙ total Y ≅ Over.map g :=
  NatIso.ofComponents (fun A => sumBundle g ((fibers X).obj A) ≪≫
    (Over.map g).mapIso (recoverBundle X A)) (by intros; ext : 1; rfl)

/-- The same left adjoint as in Mathlib, computed with family fibers. -/
def mapReindex : Over.map g ⊣ fibers Y ⋙ reindex g ⋙ total X :=
  let adj := ((familiesOver X).symm.toAdjunction.comp (sumAdj g)).comp
    (familiesOver Y).toAdjunction
  adj.ofNatIsoLeft (sumIso g)

def reindexIso : fibers Y ⋙ reindex g ⋙ total X ≅ Over.pullback g :=
  (mapReindex g).rightAdjointUniq (Over.mapPullbackAdj (X := X) (Y := Y) g)

/-- Transport the Mathlib counit back to families. A point now consists of
x, a point a of A, and a proof that a lies above g x. The result is a. -/
theorem forgetIndex_apply (A : Over Y) (x : X) (a : A.left) (ha : A.hom a = g x) :
    (((Over.map g).map ((reindexIso g).hom.app A)) ≫
      BaseChange.forgetIndex (X := X) (Y := Y) g A).left ⟨x, a, ha⟩ = a := by
  have hw : (Over.map g).map ((reindexIso g).hom.app A) ≫
      BaseChange.forgetIndex (X := X) (Y := Y) g A = (mapReindex g).counit.app A :=
    Adjunction.rightAdjointUniq_hom_app_counit (mapReindex g)
      (Over.mapPullbackAdj (X := X) (Y := Y) g) A
  rw [hw]
  rfl

def piOver : Over X ⥤ Over Y := fibers X ⋙ depProd g ⋙ total Y

def pullbackPi : Over.pullback g ⊣ piOver g :=
  ((familiesOver Y).symm.toAdjunction.comp
    ((prodAdj g).comp (familiesOver X).toAdjunction)).ofNatIsoLeft (reindexIso g)

end
end Guide.Slices
