import CatTheory.Presheaves

/-! II.6–7. Classifying subpresheaves and testing the two extreme topologies. -/
namespace CatTheory.Psh

universe u v w
variable {C : Type u} [Category.{u,v} C] {X Y Z : C}

structure Sieve (X : C) where
  mem {Y : C} : (Y ⟶ X) → Prop
  closed {Y Z : C} {f : Y ⟶ X} : mem f → ∀ g : Z ⟶ Y, mem (g ≫ f)

namespace Sieve

theorem ext {S T : Sieve X} (h : ∀ {Y : C} (f : Y ⟶ X), S.mem f ↔ T.mem f) :
    S = T := by
  cases S; cases T
  congr
  funext Y f
  exact propext (h f)

def pull (f : Y ⟶ X) (S : Sieve X) : Sieve Y where
  mem g := S.mem (g ≫ f)
  closed h g := by rw [Category.assoc]; exact S.closed h g

def maximal (X : C) : Sieve X where
  mem _ := True
  closed _ _ := trivial

def empty (X : C) : Sieve X where
  mem _ := False
  closed h _ := h

theorem maximal_iff (S : Sieve X) : S = maximal X ↔ S.mem (𝟙 X) := by
  constructor
  · rintro rfl; trivial
  · intro h
    exact ext fun f => iff_true_intro (by simpa using S.closed h f)

theorem pull_maximal_iff (f : Y ⟶ X) (S : Sieve X) :
    pull f S = maximal Y ↔ S.mem f := by
  rw [maximal_iff]
  change S.mem (𝟙 Y ≫ f) ↔ _
  rw [Category.id_comp]

end Sieve
open Sieve

/-- All sieves, before a topology has even been chosen. -/
def omega (C : Type u) [Category.{u,v} C] : Psh C where
  obj := Sieve
  res := pull
  res_id S := Sieve.ext fun f => by simp [pull]
  res_comp f g S := Sieve.ext fun h => by simp [pull]

variable {F : Psh.{u,v,w} C}

structure Subpresheaf (F : Psh C) where
  has (X : C) : F.obj X → Prop
  stable {X Y : C} (f : Y ⟶ X) {x : F.obj X} : has X x → has Y (F.res f x)

def classify (R : Subpresheaf F) : Trans F (omega C) where
  app X x := {
    mem := fun {Y} f => R.has Y (F.res f x)
    closed := by
      intro Y Z f h g
      rw [F.res_comp]
      exact R.stable g h }
  natural f y := Sieve.ext fun g => by simp [omega, pull, F.res_comp]

/-- The inverse image of true is R, and that property determines the map. -/
theorem classifier (R : Subpresheaf F) : UniqueSolution (fun χ : Trans F (omega C) =>
    ∀ X x, χ.app X x = maximal X ↔ R.has X x) := by
  refine ⟨classify R, ?_, ?_⟩
  · intro X x
    rw [maximal_iff]
    exact show R.has X (F.res (𝟙 X) x) ↔ _ from by rw [F.res_id]
  · intro χ h
    apply Trans.ext
    intro X x
    apply Sieve.ext
    intro Y f
    rw [← pull_maximal_iff]
    change (omega C).res f (χ.app X x) = maximal Y ↔ R.has Y (F.res f x)
    rw [← χ.natural, h]

/-- A matching family assigns a section to each arrow belonging to S. -/
structure Matching (F : Psh C) (S : Sieve X) where
  val {Y : C} (f : Y ⟶ X) : S.mem f → F.obj Y
  compat {Y Z : C} (f : Y ⟶ X) (hf : S.mem f) (g : Z ⟶ Y) :
    val (g ≫ f) (S.closed hf g) = F.res g (val f hf)

def Glues (F : Psh C) (S : Sieve X) : Prop :=
  ∀ m : Matching F S, UniqueSolution (fun x : F.obj X =>
    ∀ {Y : C} (f : Y ⟶ X) (hf : S.mem f), F.res f x = m.val f hf)

theorem glues_maximal (F : Psh C) (X : C) : Glues F (maximal X) := by
  intro m
  refine ⟨m.val (𝟙 X) trivial, ?_, ?_⟩
  · intro Y f hf
    simpa using (m.compat (𝟙 X) trivial f).symm
  · intro x hx
    simpa [F.res_id] using hx (𝟙 X) trivial

/-- The empty family has no compatibility conditions. Every section glues it. -/
theorem glues_empty_iff (F : Psh C) (X : C) :
    Glues F (empty X) ↔ ∃ x : F.obj X, ∀ y, y = x := by
  constructor
  · intro h
    let m : Matching F (empty X) :=
      { val := fun _ hf => False.elim hf, compat := fun _ hf => False.elim hf }
    obtain ⟨x, _, hx⟩ := h m
    exact ⟨x, fun y => hx y (fun _ hf => False.elim hf)⟩
  · rintro ⟨x, hx⟩ m
    exact ⟨x, fun _ hf => False.elim hf, fun y _ => hx y⟩

/-- If every sieve covers, the empty sieve already forces the whole sheaf law. -/
theorem all_sieves_iff (F : Psh C) :
    (∀ (X : C) (S : Sieve X), Glues F S) ↔
      ∀ X, ∃ x : F.obj X, ∀ y, y = x := by
  constructor
  · exact fun h X => (glues_empty_iff F X).mp (h X _)
  · intro h X S m
    obtain ⟨x, hx⟩ := h X
    refine ⟨x, ?_, fun y _ => hx y⟩
    intro Y f hf
    obtain ⟨y, hy⟩ := h Y
    exact (hy _).trans (hy _).symm

/- On the discrete two-object category there is no arrow false → true.
Thus even a representable can fail the empty-cover test. -/
section
local instance : Category Bool where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem representable_fails : ¬ Glues (yo true) (empty false) := by
  intro h
  obtain ⟨f, _⟩ := (glues_empty_iff _ _).mp h
  exact Bool.false_ne_true f.down
end

end CatTheory.Psh
