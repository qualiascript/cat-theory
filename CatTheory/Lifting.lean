import CatTheory.Basic

/-! I.9 and II.12. Where the universal property of a pullback helps with lifting. -/
namespace CatTheory

universe u v
variable {C : Type u} [Category.{u,v} C] {A B X Y P D : C}

structure IsPullback (p : Y ⟶ X) (f : B ⟶ X) (l : P ⟶ Y) (r : P ⟶ B) : Prop where
  comm : l ≫ p = r ≫ f
  universal {T : C} (a : T ⟶ Y) (b : T ⟶ B) (h : a ≫ p = b ≫ f) :
    UniqueSolution (fun t : T ⟶ P => t ≫ l = a ∧ t ≫ r = b)

theorem pullback_of_equalizer (p : Y ⟶ X) (f : B ⟶ X)
    (fst : D ⟶ Y) (snd : D ⟶ B) (e : P ⟶ D)
    (prod : ∀ {T : C} (a : T ⟶ Y) (b : T ⟶ B),
      UniqueSolution (fun d : T ⟶ D => d ≫ fst = a ∧ d ≫ snd = b))
    (comm : e ≫ fst ≫ p = e ≫ snd ≫ f)
    (eq : ∀ {T : C} (d : T ⟶ D), d ≫ fst ≫ p = d ≫ snd ≫ f →
      UniqueSolution (fun t : T ⟶ P => t ≫ e = d)) :
    IsPullback p f (e ≫ fst) (e ≫ snd) := by
  refine ⟨by simpa using comm, ?_⟩
  intro T a b h
  obtain ⟨d, ⟨da, db⟩, ud⟩ := prod a b
  obtain ⟨t, ht, ut⟩ := eq d (by rw [← Category.assoc, da, ← Category.assoc, db, h])
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, ht, da]
  · rw [← Category.assoc, ht, db]
  · intro s hs
    exact ut s (ud (s ≫ e) (by simpa using hs))

/-- A single left map i. For Kan fibrations take all horn inclusions in turn. -/
def LiftsAgainst (i : A ⟶ D) (p : Y ⟶ X) : Prop :=
  ∀ (a : A ⟶ Y) (b : D ⟶ X), a ≫ p = i ≫ b →
    ∃ d : D ⟶ Y, i ≫ d = a ∧ d ≫ p = b

theorem pullback_stable {p : Y ⟶ X} {f : B ⟶ X} {l : P ⟶ Y} {r : P ⟶ B}
    (pb : IsPullback p f l r) (i : A ⟶ D) (hp : LiftsAgainst i p) :
    LiftsAgainst i r := by
  intro a b h
  have outer : (a ≫ l) ≫ p = i ≫ b ≫ f := by
    rw [Category.assoc, pb.comm, ← Category.assoc, h, Category.assoc]
  obtain ⟨d, top, bottom⟩ := hp (a ≫ l) (b ≫ f) outer
  obtain ⟨t, ⟨tl, tr⟩, _⟩ := pb.universal d b bottom
  obtain ⟨_, _, unique⟩ := pb.universal (a ≫ l) (i ≫ b) (by simpa using outer)
  refine ⟨t, ?_, tr⟩
  exact (unique (i ≫ t) (by simp [tl, tr, top])).trans
    (unique a ⟨rfl, h⟩).symm

/-- A commuting square alone gives a map into the pullback, not a lift.
Even the inclusion of a point in a pair need not lift against itself. -/
theorem square_without_lift :
    ¬ LiftsAgainst (A := Unit) (D := Bool) (Y := Unit) (X := Bool)
        (fun _ => false) (fun _ => false) := by
  intro h
  obtain ⟨d, _, hd⟩ := h (𝟙 Unit) (𝟙 Bool) rfl
  exact Bool.false_ne_true (congrFun hd true)

end CatTheory
