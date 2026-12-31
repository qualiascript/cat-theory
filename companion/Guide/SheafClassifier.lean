import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Topos.Classifier

/-! II.7.11. Classify subsheaves by closed sieves. For a section x,
the characteristic sieve records exactly the restrictions of x that
lift through the given mono. The sheaf condition makes this sieve closed. -/
namespace Guide.SheafLogic
open CategoryTheory Limits Opposite
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sheaf of J-closed sieves, with restriction by pullback. -/
def omega : Sheaf J (Type (max u v)) :=
  ⟨Functor.closedSieves J, (isSheaf_iff_isSheaf_of_type J _).mpr (classifier_isSheaf J)⟩

/-- Truth picks the maximal sieve at every stage. -/
def truth : ⊤_ (Sheaf J (Type (max u v))) ⟶ omega J := ⟨{
  app := fun _ _ => ⟨⊤, fun _ _ _ => trivial⟩
  naturality := by
    intro X Y f
    funext x
    exact Subtype.ext Sieve.pullback_top.symm }⟩

variable {J} {F G : Sheaf J (Type (max u v))} (i : F ⟶ G) [Mono i]

/-- The inclusion of sheaves preserves monos, hence the pointwise
range of i is isomorphic to F. -/
private theorem mono_val : Mono i.val :=
  (sheafToPresheaf J (Type (max u v))).map_mono i

/-- Restricting a section pulls back its membership sieve. -/
theorem sieve_restrict {U V : Cᵒᵖ} (R : Subpresheaf G.val) (x : G.val.obj U) (f : U ⟶ V) :
    R.sieveOfSection (G.val.map f x) = (R.sieveOfSection x).pullback f.unop := by
  ext Y g
  change G.val.map g.op (G.val.map f x) ∈ R.obj (op Y) ↔
    G.val.map (g ≫ f.unop).op x ∈ R.obj (op Y)
  rw [op_comp, Quiver.Hom.op_unop, FunctorToTypes.map_comp_apply]

/-- If the lifts exist on a cover, they glue uniquely because i is monic. -/
theorem membership_closed {U : Cᵒᵖ} (x : G.val.obj U) :
    J.IsClosed ((Subpresheaf.range i.val).sieveOfSection x) := by
  haveI := mono_val i
  have h := (Subpresheaf.range i.val).isSheaf_iff
    ((isSheaf_iff_isSheaf_of_type J _).mp G.cond)
  have hr := h.mp (Presieve.isSheaf_iso J (asIso (Subpresheaf.toRange i.val))
    ((isSheaf_iff_isSheaf_of_type J _).mp F.cond))
  intro Y f hf
  apply hr (op Y) (G.val.map f.op x)
  rw [sieve_restrict]
  exact hf

/-- The characteristic map of a mono of sheaves. -/
def characteristic : G ⟶ omega J := ⟨{
  app := fun _ x => ⟨(Subpresheaf.range i.val).sieveOfSection x, membership_closed i x⟩
  naturality := by
    intro U V f
    funext x
    exact Subtype.ext (sieve_restrict _ x f) }⟩

/-- At a stage X, the truth value of x consists of those arrows along
which x restricts to a section of the subsheaf. -/
theorem mem_characteristic {X Y : C} (x : G.val.obj (op X)) (f : Y ⟶ X) :
    ((characteristic i).val.app (op X) x).val f ↔
      ∃ y : F.val.obj (op Y), i.val.app (op Y) y = G.val.map f.op x :=
  Iff.rfl

/-- Testing at the identity recovers membership in the pointwise range. -/
theorem characteristic_top {U : Cᵒᵖ} (x : G.val.obj U) :
    ((characteristic i).val.app U x).val = ⊤ ↔ x ∈ Set.range (i.val.app U) := by
  rw [← Sieve.id_mem_iff_eq_top]
  change G.val.map (𝟙 U.unop).op x ∈ Set.range (i.val.app U) ↔ _
  rw [op_id, G.val.map_id]
  rfl

/-- A map whose sections all satisfy the predicate factors through i.
Use the inverse of the range isomorphism to make the lift natural. -/
private theorem factors {H : Sheaf J (Type (max u v))} (a : H ⟶ G)
    (h : ∀ U x, ((characteristic i).val.app U (a.val.app U x)).val = ⊤) :
    ∃ b : H ⟶ F, b ≫ i = a := by
  haveI := mono_val i
  have le : Subpresheaf.range a.val ≤ Subpresheaf.range i.val := by
    rintro U _ ⟨x, rfl⟩
    exact (characteristic_top i _).mp (h U x)
  refine ⟨⟨Subpresheaf.lift a.val le ≫ inv (Subpresheaf.toRange i.val)⟩, ?_⟩
  apply Sheaf.hom_ext
  change (Subpresheaf.lift a.val le ≫ inv (Subpresheaf.toRange i.val)) ≫ i.val = a.val
  have e : inv (Subpresheaf.toRange i.val) ≫ i.val = (Subpresheaf.range i.val).ι :=
    (IsIso.inv_comp_eq _).mpr (Subpresheaf.toRange_ι i.val).symm
  rw [Category.assoc, e, Subpresheaf.lift_ι]

/-- The original mono is the pullback of truth along its predicate. -/
theorem truth_pullback :
    IsPullback i (terminal.from F) (characteristic i) (truth J) := by
  have w : i ≫ characteristic i = terminal.from F ≫ truth J := by
    apply Sheaf.hom_ext
    ext U : 2
    funext x
    exact Subtype.ext ((characteristic_top i _).mpr ⟨x, rfl⟩)
  have lift (s : PullbackCone (characteristic i) (truth J)) : ∃ b, b ≫ i = s.fst := by
    apply factors i
    intro U x
    exact congrArg Subtype.val (congrFun (NatTrans.congr_app
      (congrArg Sheaf.Hom.val s.condition) U) x)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => (lift s).choose) (fun s => (lift s).choose_spec)
    (fun _ => terminalIsTerminal.hom_ext _ _) ?_)
  intro s m h _
  exact (cancel_mono i).mp (h.trans (lift s).choose_spec.symm)

omit [Mono i] in
/-- Evaluation preserves pullbacks. Thus any classifying square
detects membership at every stage, even on a non-subcanonical site. -/
theorem pullback_top (p : G ⟶ omega J)
    (sq : IsPullback i (terminal.from F) p (truth J)) {U : Cᵒᵖ} (x : G.val.obj U) :
    (p.val.app U x).val = ⊤ ↔ x ∈ Set.range (i.val.app U) := by
  constructor
  · intro h
    let E := sheafToPresheaf J (Type (max u v)) ⋙ (evaluation _ _).obj U
    have pb := sq.map E
    let a : PUnit.{(max u v) + 1} ⟶ E.obj G := fun _ => x
    let b := a ≫ E.map (terminal.from G)
    have w : a ≫ E.map p = b ≫ E.map (truth J) := funext fun _ => Subtype.ext h
    exact ⟨pb.lift a b w PUnit.unit, congrFun (pb.lift_fst a b w) PUnit.unit⟩
  · rintro ⟨y, rfl⟩
    exact congrArg Subtype.val (congrFun (NatTrans.congr_app
      (congrArg Sheaf.Hom.val sq.w) U) y)

/-- A sieve contains f exactly when its restriction along f is maximal.
Naturality therefore recovers every arrow from the pullback square. -/
theorem characteristic_unique (p : G ⟶ omega J)
    (sq : IsPullback i (terminal.from F) p (truth J)) : p = characteristic i := by
  apply Sheaf.hom_ext
  ext U : 2
  funext x
  apply Subtype.ext
  ext Y f
  rw [Sieve.mem_iff_pullback_eq_top]
  have e := FunctorToTypes.naturality _ _ p.val f.op x
  change ((omega J).val.map f.op (p.val.app U x)).val = ⊤ ↔ _
  rw [← e, pullback_top i p sq]
  rfl

/-- The J-closed sieves form a subobject classifier for sheaves of types. -/
def classifier (J : GrothendieckTopology C) : Classifier (Sheaf J (Type (max u v))) where
  Ω := omega J
  truth := truth J
  χ i := characteristic i
  isPullback i := truth_pullback i
  uniq i := characteristic_unique i

theorem hasClassifier (J : GrothendieckTopology C) : HasClassifier (Sheaf J (Type (max u v))) :=
  ⟨⟨classifier J⟩⟩

end
end Guide.SheafLogic
