import CatTheory.Basic

/-! I.12. What the diagonal needs, and what Turing completeness does not give. -/
namespace CatTheory

universe u v
namespace Diagonal

variable {C : Type u} [Category.{u,v} C] {I A B E P : C}

/-- In a CCC take I = 1, E = B^A, P = E × A. We only use pairing,
its naturality, and evaluation of the name of a morphism at a point. -/
structure Evaluation (I A B E P : C) where
  pair {T : C} : (T ⟶ E) → (T ⟶ A) → (T ⟶ P)
  pre {T U : C} (f : U ⟶ T) (g : T ⟶ E) (h : T ⟶ A) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h)
  eval : P ⟶ B
  name : (A ⟶ B) → (I ⟶ E)
  beta (q : A ⟶ B) (p : I ⟶ A) : pair (name q) p ≫ eval = p ≫ q

def PointSurjective (I : C) (m : A ⟶ E) : Prop :=
  ∀ q : I ⟶ E, ∃ p : I ⟶ A, p ≫ m = q

/-- The model equation lam ≫ app = id gives a representative for each point
of the exponential. This step makes no appeal to computability. -/
theorem ofSection (I : C) (app : A ⟶ E) (lam : E ⟶ A) (beta : lam ≫ app = 𝟙 E) :
    PointSurjective I app := by
  intro f
  exact ⟨f ≫ lam, by rw [Category.assoc, beta, Category.comp_id]⟩

theorem lawvere (e : Evaluation I A B E P) (m : A ⟶ E)
    (onto : PointSurjective I m) (x : B ⟶ B) : ∃ z : I ⟶ B, z ≫ x = z := by
  let d := e.pair m (𝟙 A) ≫ e.eval
  obtain ⟨p, hp⟩ := onto (e.name (d ≫ x))
  have h : p ≫ d = p ≫ d ≫ x := by
    calc
      p ≫ d = e.pair (p ≫ m) p ≫ e.eval := by
        unfold d
        rw [← Category.assoc, e.pre, Category.comp_id]
      _ = p ≫ d ≫ x := by rw [hp, e.beta]
  exact ⟨p ≫ d, by rw [Category.assoc, ← h]⟩

/-- The usual function space is an instance of exactly the same argument. -/
def functions (A B : Type u) : Evaluation PUnit A B (A → B) ((A → B) × A) where
  pair g h := fun a => (g a, h a)
  pre _ _ _ := rfl
  eval := fun t => t.1 t.2
  name q := fun _ => q
  beta _ _ := rfl

theorem fixedPoint {X Y : Type u} (m : X → X → Y)
    (onto : ∀ q, ∃ p, m p = q) (x : Y → Y) : ∃ z, x z = z := by
  have h : PointSurjective (A := X) (E := X → Y) PUnit m := by
    intro q
    obtain ⟨p, hp⟩ := onto (q PUnit.unit)
    exact ⟨fun _ => p, by funext t; exact hp⟩
  obtain ⟨z, hz⟩ := lawvere (functions X Y) m h x
  exact ⟨z PUnit.unit, congrFun hz PUnit.unit⟩

theorem cantor {X : Type} (m : X → X → Bool) : ¬ ∀ q, ∃ p, m p = q := by
  intro onto
  obtain ⟨z, hz⟩ := fixedPoint m onto Bool.not
  cases z <;> contradiction

/-- Predicates allow the full power-set statement without decidability. -/
theorem powerSet {X : Type u} (m : X → X → Prop) : ¬ ∀ q, ∃ p, m p = q := by
  intro onto
  obtain ⟨p, hp⟩ := onto (fun x => ¬ m x x)
  have bad : m p p ↔ ¬ m p p := iff_of_eq (congrFun hp p)
  have no : ¬ m p p := fun h => bad.mp h h
  exact no (bad.mpr no)

/-- Turing completeness cannot supply the proposed set-theoretic app
on any carrier with two distinct elements. -/
theorem noUniversalApp {L : Type u} {a b : L} (ne : a ≠ b) (app : L → L → L) :
    ¬ ∀ q, ∃ p, app p = q := by
  classical
  intro onto
  obtain ⟨z, hz⟩ := fixedPoint app onto (fun t => if t = a then b else a)
  by_cases h : z = a
  · exact ne (by simpa [h] using hz.symm)
  · exact h (by simpa [h] using hz.symm)

/-- I.9. A countable product of two-element sets in FinSet would have
some finite carrier Fin n. Already cones from a singleton give a contradiction. -/
theorem noFiniteProduct (n : Nat) (π : Nat → Fin n → Bool) :
    ¬ ∀ s : Nat → Bool, ∃ p, ∀ i, π i p = s i := by
  intro cones
  apply cantor (fun p i : Fin n => π i.val p)
  intro q
  obtain ⟨p, hp⟩ := cones (fun i => if h : i < n then q ⟨i, h⟩ else false)
  exact ⟨p, funext fun i => by simpa [i.isLt] using hp i.val⟩

end Diagonal

/-- S and K suffice to build a single Y. Equality here models conversion
of terms. Nothing asserts that evaluation terminates. -/
structure Combinators (L : Type u) where
  app : L → L → L
  S : L
  K : L
  s (f g x : L) : app (app (app S f) g) x = app (app f x) (app g x)
  k (x y : L) : app (app K x) y = x

namespace Combinators
variable {L : Type u} (c : Combinators L)
local infixl:70 " • " => c.app

def I := c.S • c.K • c.K
def self := c.S • c.I • c.I
def Q (t : L) := c.S • (c.K • t) • c.self
def Y := c.S • (c.K • c.self) • (c.S • (c.S • (c.K • c.S) • c.K) • (c.K • c.self))

theorem identity (x : L) : c.I • x = x := by rw [I, c.s, c.k]
theorem duplicate (x : L) : c.self • x = x • x := by rw [self, c.s, c.identity]
theorem diagonal (t x : L) : c.Q t • x = t • (x • x) := by
  rw [Q, c.s, c.k, c.duplicate]

theorem y_fixed (t : L) : c.Y • t = t • (c.Y • t) := by
  have h : c.Y • t = c.Q t • c.Q t := by
    unfold Y Q
    rw [c.s, c.k, c.duplicate, c.s, c.s, c.k, c.k]
  rw [h]
  exact c.diagonal t (c.Q t)

end Combinators
end CatTheory
