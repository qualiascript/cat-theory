import CatTheory.Basic

/-! I.10. One functor, two fixed points. -/
namespace CatTheory

universe u v
namespace Algebra

variable {C : Type u} [Category.{u,v} C] {F : Endofunctor C} {A B : C}

def IsHom (a : F.obj A ⟶ A) (b : F.obj B ⟶ B) (f : A ⟶ B) : Prop :=
  a ≫ f = F.map f ≫ b

def Initial (F : Endofunctor C) (a : F.obj A ⟶ A) : Prop :=
  ∀ {B : C} (b : F.obj B ⟶ B), UniqueSolution (IsHom (F := F) a b)

/-- Lambek's lemma. Only the two targets F a and a are needed. -/
theorem lambek {a : F.obj A ⟶ A} (h : Initial F a) :
    ∃ f : A ⟶ F.obj A, f ≫ a = 𝟙 A ∧ a ≫ f = 𝟙 (F.obj A) := by
  obtain ⟨f, hf, _⟩ := h (F.map a)
  obtain ⟨g, _, unique⟩ := h a
  unfold IsHom at hf
  have left : f ≫ a = 𝟙 A := by
    have fg : f ≫ a = g := unique _ (by
      unfold IsHom
      rw [← Category.assoc, hf, Category.assoc, F.map_comp, Category.assoc])
    exact fg.trans (unique (𝟙 A) (by simp [IsHom, F.map_id])).symm
  exact ⟨f, left, by rw [hf, ← F.map_comp, left, F.map_id]⟩

end Algebra

namespace Trees

variable {X A B : Type u}

abbrev Layer (X A : Type u) := X ⊕ (A × A)

def map (f : A → B) : Layer X A → Layer X B
  | .inl x => .inl x
  | .inr (l, r) => .inr (f l, f r)

def branching (X : Type u) : Endofunctor (Type u) where
  obj := Layer X
  map f := map f
  map_id _ := by funext t; cases t <;> rfl
  map_comp _ _ := by funext t; cases t <;> rfl

inductive Tree (X : Type u) where
  | leaf (x : X)
  | fork (l r : Tree X)

def build : Layer X (Tree X) → Tree X
  | .inl x => .leaf x
  | .inr (l, r) => .fork l r

def fold (a : Layer X A → A) : Tree X → A
  | .leaf x => a (.inl x)
  | .fork l r => a (.inr (fold a l, fold a r))

/-- The X summand supplies the base case, even when X is empty. -/
theorem initial (X : Type u) : Algebra.Initial (branching X) (A := Tree X) build := by
  intro A a
  refine ⟨fold a, ?_, ?_⟩
  · funext t
    cases t <;> rfl
  · intro f hf
    have law (t : Layer X (Tree X)) : f (build t) = a (map f t) := congrFun hf t
    funext t
    induction t with
    | leaf x => exact law (.inl x)
    | fork l r il ir =>
      simpa [build, map, il, ir, fold] using law (.inr (l, r))

/-- A possibly infinite tree is read along finite paths. A leaf keeps returning
its label if we continue asking for children. This makes observations canonical. -/
structure CoTree (X : Type u) where
  read : List Bool → Option X
  leaf {p : List Bool} {x : X} : read p = some x → ∀ q, read (p ++ q) = some x

def child (t : CoTree X) (b : Bool) : CoTree X where
  read p := t.read (b :: p)
  leaf h q := t.leaf h q

def out (t : CoTree X) : Layer X (CoTree X) :=
  match t.read [] with
  | some x => .inl x
  | none => .inr (child t false, child t true)

variable (s : A → Layer X A)

def observe (a : A) : List Bool → Option X
  | [] => match s a with
    | .inl x => some x
    | .inr _ => none
  | b :: p => match s a with
    | .inl x => some x
    | .inr (l, r) => observe (if b then r else l) p

def unfoldTree (a : A) : CoTree X where
  read := observe s a
  leaf := by
    intro p x h q
    induction p generalizing a with
    | nil =>
      cases e : s a with
      | inl y => cases q <;> simpa [observe, e] using h
      | inr => simp [observe, e] at h
    | cons b p ih =>
      cases e : s a with
      | inl y => simpa [observe, e] using h
      | inr lr =>
        simp only [List.cons_append, observe, e] at h ⊢
        exact ih _ h

theorem read_ext {t t' : CoTree X} (h : ∀ p, t.read p = t'.read p) : t = t' := by
  cases t; cases t'
  congr
  exact funext h

theorem unfold_out (a : A) : out (unfoldTree s a) = map (unfoldTree s) (s a) := by
  cases e : s a with
  | inl x => simp [out, unfoldTree, observe, e, map]
  | inr lr =>
    simp only [out, unfoldTree, observe, e, map]
    congr 2 <;> apply read_ext <;> intro p <;> simp [child, observe, e]

/-- Reading one more bit is determined entirely by the outer layer. -/
def inspect : Layer X (CoTree X) → List Bool → Option X
  | .inl x, _ => some x
  | .inr _, [] => none
  | .inr (l, r), b :: p => (if b then r else l).read p

theorem inspect_out (t : CoTree X) (p : List Bool) : inspect (out t) p = t.read p := by
  cases e : t.read [] with
  | some x => simpa [out, e, inspect] using (t.leaf e p).symm
  | none =>
    cases p with
    | nil => simp [out, e, inspect]
    | cons b p => cases b <;> simp [out, e, inspect, child]

/-- The terminal coalgebra satisfies the *dual* universal property.
Two unfolds agree if all their finite observations agree. -/
theorem terminal : UniqueSolution (fun f : A → CoTree X =>
    ∀ a, out (f a) = map f (s a)) := by
  refine ⟨unfoldTree s, unfold_out s, ?_⟩
  intro f hf
  funext a
  apply read_ext
  intro p
  induction p generalizing a with
  | nil =>
    rw [← inspect_out, hf, ← inspect_out (unfoldTree s a), unfold_out]
    cases s a <;> rfl
  | cons b p ih =>
    rw [← inspect_out, hf, ← inspect_out (unfoldTree s a), unfold_out]
    cases s a with
    | inl => rfl
    | inr lr => cases b <;> exact ih _

/-- A one-state machine can keep branching forever, even without labels. -/
def endless (X : Type u) : CoTree X :=
  unfoldTree (fun a : PUnit => (.inr (a, a) : Layer X PUnit)) PUnit.unit

theorem endless_out (X : Type u) :
    out (endless X) = .inr (endless X, endless X) := by
  unfold endless
  rw [unfold_out]
  rfl

theorem no_finite_loop (t : Tree X) : ∀ r, t ≠ .fork t r := by
  induction t with
  | leaf => intro r h; cases h
  | fork l r ih _ => intro s h; exact ih r (Tree.fork.inj h).1

end Trees
end CatTheory
