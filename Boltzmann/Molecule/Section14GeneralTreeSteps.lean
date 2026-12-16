module

public import Boltzmann.Molecule.Section14GeneralTreeRealization
public import Boltzmann.Molecule.Section14BackwardPrefixSlotsAngular
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Section 14: the two local steps of the pinned-line backward prefix identity

Locked arXiv:2408.07818v3, Section 14.3 (`rho = 0` sub-leading trees),
Proposition 14.3 Part 3, Definition 7.3, (7.15) and Remark 7.7.

* `generalTree_free_step`: integrating the free owner's phase at a pinned
  anchor gives the existing two-slot angular formula, in the deterministic
  `section14AngularDraw` notation of the realization.
* `generalTree_pair_reversal`: integrating BOTH owners' phases of the next
  atom against the actual backward step equals integrating their incoming
  phases against the actual forward regular contact law (genuine C joint
  reversal; for O the overlap law fixes the pair).
* `generalTree_contact_step`: integrating the phase of the second incoming
  particle of a forward contact at a fixed anchor, in either slot, gives the
  native time/sphere/velocity integral with one radius power and the signed
  clock of the atom kind.
* small `lmarginal` tools for integrating exactly the unpinned lines.

No source or target identity is assumed; every kernel is the existing one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint
open FixedTopSlotSurface CollisionJointReversal
open scoped ENNReal InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Param" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-! ## Marginal tools -/

/-- Tonelli between the unpinned-line marginal and a parameter integral. -/
theorem lmarginal_lintegral_swap {P : Type*} [MeasurableSpace P] (nu : Measure P) [SFinite nu]
    (S : Finset M.Line) {H : Lines × P → ℝ≥0∞} (hH : Measurable H) (base : Lines) :
    lmarginal (fun _ => (volume : Measure (PhasePoint d))) S (fun Y => ∫⁻ p, H (Y, p) ∂nu) base =
      ∫⁻ p, lmarginal (fun _ => (volume : Measure (PhasePoint d))) S (fun Y => H (Y, p)) base ∂nu := by
  unfold lmarginal
  have hjoint : Measurable (fun pair : ((i : S) → PhasePoint d) × P =>
      H (Function.updateFinset base S pair.1, pair.2)) :=
    hH.comp ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)
  exact lintegral_lintegral_swap (hjoint.aemeasurable)

/-- The marginal only reads the integrand at inputs that agree with the base
outside the integrated lines. -/
theorem lmarginal_congr_outside (S : Finset M.Line) {f g : Lines → ℝ≥0∞} (base : Lines)
    (same : ∀ Y : Lines, (∀ line, line ∉ S → Y line = base line) → f Y = g Y) :
    lmarginal (fun _ => (volume : Measure (PhasePoint d))) S f base =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) S g base := by
  unfold lmarginal
  apply lintegral_congr
  intro y
  apply same
  intro line outside
  simp only [Function.updateFinset_def, dite_eq_right outside]

/-- Updating a pinned coordinate commutes with the marginal. -/
theorem lmarginal_comp_update (S : Finset M.Line) {f : Lines → ℝ≥0∞} (hf : Measurable f)
    (line : M.Line) (outside : line ∉ S) (phase : PhasePoint d) (base : Lines) :
    lmarginal (fun _ => (volume : Measure (PhasePoint d))) S (fun Y => f (Function.update Y line phase)) base =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) S f (Function.update base line phase) :=
  (lmarginal_update_of_notMem hf outside base phase).symm

theorem sdiff_erase_eq_sdiff_insert (pins : Finset M.Line) (line : M.Line) :
    (Finset.univ \ pins).erase line = Finset.univ \ insert line pins := by
  ext other
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]

/-! ## The free step -/

/-- The slot chart with the anchor at its slot and the other owner updated. -/
theorem generalTree_slot_update_chart (owners : M.Line × M.Line) (distinct : owners.1 ≠ owners.2)
    (slot : Fin 2) (anchor other : M.Line)
    (order : (slot = 0 ∧ anchor = owners.1 ∧ other = owners.2) ∨ (slot = 1 ∧ anchor = owners.2 ∧ other = owners.1))
    (base : Lines) (phase : PhasePoint d) :
    (definition73TwoLinePhaseMeasurableEquiv (d := d) owners.1 owners.2 distinct).symm
        (topAtSlot slot (base anchor) phase,
          (definition73TwoLinePhaseMeasurableEquiv (d := d) owners.1 owners.2 distinct base).2) =
      Function.update base other phase := by
  apply (definition73TwoLinePhaseMeasurableEquiv owners.1 owners.2 distinct).injective
  rw [MeasurableEquiv.apply_symm_apply, definition73TwoLinePhaseMeasurableEquiv_apply,
    definition73TwoLinePhaseMeasurableEquiv_apply]
  apply Prod.ext
  · rcases order with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change (base owners.1, phase) =
        (Function.update base owners.2 phase owners.1, Function.update base owners.2 phase owners.2)
      rw [Function.update_of_ne distinct, Function.update_self]
    · change (phase, base owners.2) =
        (Function.update base owners.1 phase owners.1, Function.update base owners.1 phase owners.2)
      rw [Function.update_self, Function.update_of_ne distinct.symm]
  · funext line
    have different : line.1 ≠ other := by
      intro equal
      rcases order with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact line.2 (Or.inr equal)
      · exact line.2 (Or.inl equal)
    exact (Function.update_of_ne different phase base).symm

private theorem native_parameters
    {F : Param → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
      F (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ parameters, F parameters ∂angularVolume := by
  symm
  refine (lintegral_prod _ hF.aemeasurable).trans ?_
  apply lintegral_congr
  intro time
  exact lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable

variable (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The integrand of the free step in the deterministic draw notation. -/
def generalTreeFreeIntegrand (index : Fin M.atomCount) (epsilon : ℝ) (slot : Fin 2) (anchor other : M.Line)
    (base : Lines) (F : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞)
    (parameters : Param) : ℝ≥0∞ :=
  (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.2 *
    ∫⁻ past, F (Function.update base other
        (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).1,
      definition73GrowingHistoryAppend index.val
        (past, (topAtSlot slot (base anchor)
          (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).1,
          (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.1.1)))
      ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
        (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
          (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.1.2.1)
          (actualBottomOwnerPair schedule presentations index).2
          (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.1.2.2)

theorem measurable_generalTreeFreeIntegrand (index : Fin M.atomCount) (epsilon : ℝ) (slot : Fin 2)
    (anchor other : M.Line) (base : Lines)
    {F : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (generalTreeFreeIntegrand schedule path presentations index epsilon slot anchor other base F) := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule path presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  have hdraw : Measurable (fun parameters : Param =>
      section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters) :=
    measurable_section14AngularDraw_of _ slot epsilon measurable_const measurable_id
  have hpair : Measurable (fun parameters : Param => topAtSlot slot (base anchor)
      (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).1) := by
    unfold topAtSlot
    split_ifs
    · exact measurable_const.prodMk hdraw.fst
    · exact hdraw.fst.prodMk measurable_const
  have hbase : Measurable (fun parameters : Param =>
      Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
        (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.1.2.1)
        (actualBottomOwnerPair schedule presentations index).2
        (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) parameters).2.1.2.2) :=
    (measurable_update' (a := (actualBottomOwnerPair schedule presentations index).2)).comp
      (((measurable_update' (a := (actualBottomOwnerPair schedule presentations index).1)).comp
        (measurable_const.prodMk hdraw.snd.fst.snd.fst)).prodMk hdraw.snd.fst.snd.snd)
  have hinner : Measurable (fun pair : Param × Definition73GrowingHistoryPrefix d M index.val =>
      F (Function.update base other
          (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) pair.1).1,
        definition73GrowingHistoryAppend index.val
          (pair.2, (topAtSlot slot (base anchor)
            (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) pair.1).1,
            (section14AngularDraw (M.atomKind (schedule.atomAt index)) slot epsilon (base anchor) pair.1).2.1.1)))) :=
    hF.comp (((measurable_update' (a := other)).comp (measurable_const.prodMk (hdraw.fst.comp measurable_fst))).prodMk
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_snd.prodMk ((hpair.comp measurable_fst).prodMk (hdraw.snd.fst.fst.comp measurable_fst)))))
  have hkernel := hinner.lintegral_kernel_prod_right'
    (κ := (backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)).comap _ hbase)
  exact hdraw.snd.snd.mul hkernel

/-- **The free step in draw notation.** -/
theorem generalTree_free_step (index : Fin M.atomCount) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (slot : Fin 2) (anchor other : M.Line)
    (order : (slot = 0 ∧ anchor = (actualBottomOwnerPair schedule presentations index).1 ∧
        other = (actualBottomOwnerPair schedule presentations index).2) ∨
      (slot = 1 ∧ anchor = (actualBottomOwnerPair schedule presentations index).2 ∧
        other = (actualBottomOwnerPair schedule presentations index).1))
    (base : Lines)
    {F : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ phase : PhasePoint d, ∫⁻ history, F (Function.update base other phase, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (Function.update base other phase)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ parameters, generalTreeFreeIntegrand schedule path presentations index epsilon slot anchor other base F
          parameters ∂angularVolume := by
  have distinct : (actualBottomOwnerPair schedule presentations index).1 ≠
      (actualBottomOwnerPair schedule presentations index).2 :=
    actualBottomOwnerPair_distinct schedule path presentations index
  have chartEq (phase : PhasePoint d) :
      (definition73TwoLinePhaseMeasurableEquiv (d := d) (actualBottomOwnerPair schedule presentations index).1
          (actualBottomOwnerPair schedule presentations index).2
          (actualBottomOwnerPair_distinct schedule path presentations index)).symm
        (topAtSlot slot (base anchor) phase,
          (definition73TwoLinePhaseMeasurableEquiv (d := d) (actualBottomOwnerPair schedule presentations index).1
            (actualBottomOwnerPair schedule presentations index).2
            (actualBottomOwnerPair_distinct schedule path presentations index) base).2) =
        Function.update base other phase :=
    generalTree_slot_update_chart (actualBottomOwnerPair schedule presentations index)
      (actualBottomOwnerPair_distinct schedule path presentations index) slot anchor other order base phase
  have readPair (phase : PhasePoint d) :
      actualTopOutputPair schedule presentations index (Function.update base other phase) =
        topAtSlot slot (base anchor) phase := by
    change (Function.update base other phase (actualBottomOwnerPair schedule presentations index).1,
      Function.update base other phase (actualBottomOwnerPair schedule presentations index).2) = _
    rcases order with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change _ = (base (actualBottomOwnerPair schedule presentations index).1, phase)
      rw [Function.update_of_ne distinct, Function.update_self]
    · change _ = (phase, base (actualBottomOwnerPair schedule presentations index).2)
      rw [Function.update_self, Function.update_of_ne distinct.symm]
  have overwrite (phase a b : PhasePoint d) :
      Function.update (Function.update (Function.update base other phase)
          (actualBottomOwnerPair schedule presentations index).1 a)
          (actualBottomOwnerPair schedule presentations index).2 b =
        Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 a)
          (actualBottomOwnerPair schedule presentations index).2 b := by
    funext line
    rcases order with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      · simp only [Function.update_apply]
        split_ifs <;> rfl
  have source := section14_lintegral_backwardPrefix_atSlot_angular schedule path presentations index hd he
    slot (base anchor)
    (definition73TwoLinePhaseMeasurableEquiv (d := d) (actualBottomOwnerPair schedule presentations index).1
      (actualBottomOwnerPair schedule presentations index).2
      (actualBottomOwnerPair_distinct schedule path presentations index) base).2 hF
  dsimp only at source
  have lhs : (∫⁻ phase : PhasePoint d, ∫⁻ history, F (Function.update base other phase, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (Function.update base other phase)) =
      ∫⁻ phase : PhasePoint d, ∫⁻ history, F ((definition73TwoLinePhaseMeasurableEquiv (d := d)
          (actualBottomOwnerPair schedule presentations index).1
          (actualBottomOwnerPair schedule presentations index).2
          (actualBottomOwnerPair_distinct schedule path presentations index)).symm
        (topAtSlot slot (base anchor) phase,
          (definition73TwoLinePhaseMeasurableEquiv (d := d) (actualBottomOwnerPair schedule presentations index).1
            (actualBottomOwnerPair schedule presentations index).2
            (actualBottomOwnerPair_distinct schedule path presentations index) base).2), history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) ((definition73TwoLinePhaseMeasurableEquiv (d := d)
          (actualBottomOwnerPair schedule presentations index).1
          (actualBottomOwnerPair schedule presentations index).2
          (actualBottomOwnerPair_distinct schedule path presentations index)).symm
        (topAtSlot slot (base anchor) phase,
          (definition73TwoLinePhaseMeasurableEquiv (d := d) (actualBottomOwnerPair schedule presentations index).1
            (actualBottomOwnerPair schedule presentations index).2
            (actualBottomOwnerPair_distinct schedule path presentations index) base).2)) := by
    apply lintegral_congr
    intro phase
    rw [chartEq]
  rw [lhs, source]
  congr 1
  rw [← native_parameters (measurable_generalTreeFreeIntegrand schedule path presentations index epsilon slot
    anchor other base hF)]
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  apply lintegral_congr
  intro velocity
  rw [chartEq, readPair, overwrite]
  rfl

/-! ## The pair reversal -/

/-- The forward regular contact law of the actual atom kind. -/
def generalTreeForward (d : ℕ) (kind : AtomKind) (epsilon : ℝ) :
    Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
  (definition73RegularContactKernel d kind).comap (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
    (measurable_const.prodMk measurable_id)

instance isSFiniteKernel_generalTreeForward (kind : AtomKind) (epsilon : ℝ) :
    IsSFiniteKernel (generalTreeForward d kind epsilon) := by
  letI := isSFiniteKernel_definition73RegularContactKernel d kind
  unfold generalTreeForward
  infer_instance

/-- The backward pair law of the actual atom kind. -/
def generalTreeBackward (d : ℕ) (kind : AtomKind) (epsilon : ℝ) :
    Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
  match kind with
  | .C => reverseContactKernel d epsilon
  | .O => generalTreeForward d .O epsilon

theorem generalTreeBackward_eq (kind : AtomKind) (epsilon : ℝ) :
    (match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)) = generalTreeBackward d kind epsilon := by
  cases kind <;> rfl

/-- The overlap law keeps the pair: any two tests agreeing on the input pair
have the same integral. -/
theorem lintegral_overlap_keeps_pair {epsilon : ℝ} (z : PhasePoint d × PhasePoint d)
    {Q Q' : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (hQ : Measurable Q) (hQ' : Measurable Q')
    (same : ∀ t, Q (t, z) = Q' (t, z)) :
    (∫⁻ out, Q out ∂generalTreeForward d .O epsilon z) = ∫⁻ out, Q' out ∂generalTreeForward d .O epsilon z := by
  unfold generalTreeForward
  rw [Kernel.comap_apply, lintegral_definition73RegularContactKernel .O epsilon z hQ,
    lintegral_definition73RegularContactKernel .O epsilon z hQ']
  apply lintegral_congr
  intro t
  rw [lintegral_definition73FluxVectorKernel, lintegral_definition73FluxVectorKernel]
  change definition73IncomingFlux epsilon (t, z) * Q (t, z) = definition73IncomingFlux epsilon (t, z) * Q' (t, z)
  rw [same t]

/-- **The local pair reversal** of the backward law into the forward law. -/
theorem generalTree_backward_forward (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (kind : AtomKind)
    {T : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ out, T (pair, out) ∂generalTreeBackward d kind epsilon pair) =
      ∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ out, T (out.2, (out.1, pair))
        ∂generalTreeForward d kind epsilon pair := by
  cases kind with
  | C =>
      have joint := lintegral_collisionRegularContact_eq_reverseContactKernel (d := d) hd he
        (Q := fun point : ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) =>
          T (point.2.2, (point.1, point.2.1)))
        (hT.comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
      exact joint.symm
  | O =>
      apply lintegral_congr
      intro pair
      exact lintegral_overlap_keeps_pair pair (hT.comp (measurable_const.prodMk measurable_id))
        (hT.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))) (fun _ => rfl)

/-- **Pair reversal of one backward step at fixed spectators.** -/
theorem generalTree_pair_reversal (index : Fin M.atomCount) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (base : Lines) {F : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ history,
      F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
        (actualBottomOwnerPair schedule presentations index).2 pair.2, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt)
        (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
          (actualBottomOwnerPair schedule presentations index).2 pair.2)) =
      ∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ past, ∫⁻ out,
        F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 out.2.1)
            (actualBottomOwnerPair schedule presentations index).2 out.2.2,
          definition73GrowingHistoryAppend index.val (past, (out.2, out.1)))
        ∂generalTreeForward d (M.atomKind (schedule.atomAt index)) epsilon pair
        ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
          (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
            (actualBottomOwnerPair schedule presentations index).2 pair.2) := by
  have distinct : (actualBottomOwnerPair schedule presentations index).1 ≠
      (actualBottomOwnerPair schedule presentations index).2 :=
    actualBottomOwnerPair_distinct schedule path presentations index
  letI : IsSFiniteKernel (backwardPrefixKernel (d := d) schedule path presentations epsilon index.val
      (Nat.le_of_lt index.isLt)) :=
    isSFiniteKernel_backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
  have hlevel : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
        (actualBottomOwnerPair schedule presentations index).2 pair.2) := by
    fun_prop
  have levelRead (pair : PhasePoint d × PhasePoint d) :
      actualTopOutputPair schedule presentations index
        (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
          (actualBottomOwnerPair schedule presentations index).2 pair.2) = pair := by
    change (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
        (actualBottomOwnerPair schedule presentations index).2 pair.2 (actualBottomOwnerPair schedule presentations index).1,
      Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
        (actualBottomOwnerPair schedule presentations index).2 pair.2 (actualBottomOwnerPair schedule presentations index).2) =
      pair
    rw [Function.update_of_ne distinct, Function.update_self, Function.update_self]
  have levelOverwrite (pair out : PhasePoint d × PhasePoint d) :
      Function.update (Function.update
          (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
            (actualBottomOwnerPair schedule presentations index).2 pair.2)
          (actualBottomOwnerPair schedule presentations index).1 out.1)
          (actualBottomOwnerPair schedule presentations index).2 out.2 =
        Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 out.1)
          (actualBottomOwnerPair schedule presentations index).2 out.2 := by
    funext line
    simp only [Function.update_apply]
    split_ifs <;> rfl
  -- the backward test of one top pair and one backward output
  let T := fun point : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
    ∫⁻ past, F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
          point.1.1) (actualBottomOwnerPair schedule presentations index).2 point.1.2,
        definition73GrowingHistoryAppend index.val (past, (point.1, point.2.1)))
      ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
        (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 point.2.2.1)
          (actualBottomOwnerPair schedule presentations index).2 point.2.2.2)
  have hT : Measurable T := by
    have hinner : Measurable (fun pair : ((PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d))) ×
        Definition73GrowingHistoryPrefix d M index.val =>
          F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
              pair.1.1.1) (actualBottomOwnerPair schedule presentations index).2 pair.1.1.2,
            definition73GrowingHistoryAppend index.val (pair.2, (pair.1.1, pair.1.2.1)))) :=
      hF.comp ((hlevel.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_fst))))))
    exact hinner.lintegral_kernel_prod_right' (κ := (backwardPrefixKernel schedule path presentations epsilon
      index.val (Nat.le_of_lt index.isLt)).comap _ (hlevel.comp (measurable_snd.comp measurable_snd)))
  -- every top pair: successor and native pair kernel
  have source (pair : PhasePoint d × PhasePoint d) :
      (∫⁻ history, F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
            pair.1) (actualBottomOwnerPair schedule presentations index).2 pair.2, history)
        ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)
          (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
            (actualBottomOwnerPair schedule presentations index).2 pair.2)) =
        ∫⁻ out, T (pair, out) ∂generalTreeBackward d (M.atomKind (schedule.atomAt index)) epsilon pair := by
    rw [backwardPrefixKernel_succ, lintegral_backwardPrefixSuccessor schedule path presentations index epsilon
      _ _ hF]
    have testMeasurable : Measurable (fun step : ℝ × Lines =>
        ∫⁻ past, F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
              pair.1) (actualBottomOwnerPair schedule presentations index).2 pair.2,
            definition73GrowingHistoryAppend index.val
              (past, (actualTopOutputPair schedule presentations index
                (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
                  (actualBottomOwnerPair schedule presentations index).2 pair.2), step.1)))
          ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt) step.2) := by
      have hinner : Measurable (fun pair' : (ℝ × Lines) × Definition73GrowingHistoryPrefix d M index.val =>
          F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1
                pair.1) (actualBottomOwnerPair schedule presentations index).2 pair.2,
            definition73GrowingHistoryAppend index.val
              (pair'.2, (actualTopOutputPair schedule presentations index
                (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
                  (actualBottomOwnerPair schedule presentations index).2 pair.2), pair'.1.1)))) :=
        hF.comp (measurable_const.prodMk ((measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_snd.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_fst)))))
      exact hinner.lintegral_kernel_prod_right' (κ := (backwardPrefixKernel schedule path presentations epsilon
        index.val (Nat.le_of_lt index.isLt)).comap (fun step : ℝ × Lines => step.2) measurable_snd)
    have pairFormula := ActualReverseLivePairIntegral.lintegral_actualReverseLiveKernel_pair
      schedule path presentations index epsilon
      (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
        (actualBottomOwnerPair schedule presentations index).2 pair.2) testMeasurable
    dsimp only at pairFormula
    rw [pairFormula, levelRead]
    cases hk : M.atomKind (schedule.atomAt index) with
    | C =>
        dsimp only [generalTreeBackward]
        apply lintegral_congr
        intro out
        rw [levelOverwrite]
    | O =>
        dsimp only [generalTreeBackward, generalTreeForward]
        apply lintegral_congr
        intro out
        rw [levelOverwrite]
  have hjoint : Measurable (Function.uncurry (fun (out : ℝ × (PhasePoint d × PhasePoint d))
      (past : Definition73GrowingHistoryPrefix d M index.val) =>
        F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 out.2.1)
            (actualBottomOwnerPair schedule presentations index).2 out.2.2,
          definition73GrowingHistoryAppend index.val (past, (out.2, out.1))))) := by
    change Measurable (fun point : (ℝ × (PhasePoint d × PhasePoint d)) × Definition73GrowingHistoryPrefix d M index.val =>
      F (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 point.1.2.1)
          (actualBottomOwnerPair schedule presentations index).2 point.1.2.2,
        definition73GrowingHistoryAppend index.val (point.2, (point.1.2, point.1.1))))
    exact hF.comp ((hlevel.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))))
  calc
    _ = ∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ out, T (pair, out)
          ∂generalTreeBackward d (M.atomKind (schedule.atomAt index)) epsilon pair := lintegral_congr source
    _ = ∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ out, T (out.2, (out.1, pair))
          ∂generalTreeForward d (M.atomKind (schedule.atomAt index)) epsilon pair :=
      generalTree_backward_forward hd he _ hT
    _ = _ := by
      apply lintegral_congr
      intro pair
      exact lintegral_lintegral_swap (μ := generalTreeForward d (M.atomKind (schedule.atomAt index)) epsilon pair)
        (ν := backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
          (Function.update (Function.update base (actualBottomOwnerPair schedule presentations index).1 pair.1)
            (actualBottomOwnerPair schedule presentations index).2 pair.2)) hjoint.aemeasurable

/-! ## The contact step -/

/-- The fixed-first native angular formula of the forward regular contact law. -/
private theorem forward_fixedFirst_angular {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T ((anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity),
              (time, definition73SerialOutput kind epsilon
                (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)))))
          ∂HardSphere.collisionSphereMeasure d := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d kind).comap
      (fun second => (epsilon, (anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let localIntegral := fun second : PhasePoint d =>
    ∫⁻ output, T (second, output) ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))
  have hlocal : Measurable localIntegral := by
    have h := hT.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, localIntegral, Kernel.comap_apply] using h
  have angular (velocity : Velocity d) :
      (∫⁻ position : Position d, localIntegral (position, velocity)) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
              T ((anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity),
                (time, definition73SerialOutput kind epsilon
                  (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d),
                    velocity)))))
            ∂HardSphere.collisionSphereMeasure d :=
    FixedFirstPositionSurface.lintegral_regularContact_fixedFirst_position_sphere
      hd he kind anchor.1 anchor.2 velocity
      (Q := fun input : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) => T ((input.1, velocity), input.2))
      (hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Position d, localIntegral (position, velocity) :=
      lintegral_prod_symm _ hlocal.aemeasurable
    _ = ∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T ((anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity),
              (time, definition73SerialOutput kind epsilon
                (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)))))
          ∂HardSphere.collisionSphereMeasure d := lintegral_congr fun velocity => angular velocity
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The contact step** at a fixed anchor phase, in either slot, with the
signed clock of the atom kind. -/
theorem generalTree_contact_step (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (slot : Fin 2) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂generalTreeForward d kind epsilon (topAtSlot slot anchor second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ parameters,
        generalTreeContactFlux anchor parameters *
          T (generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters,
            generalTreeContactOutput kind slot epsilon anchor parameters)
        ∂angularVolume := by
  -- move the anchor to the first slot
  let oriented := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    T (pair.1, if slot = 0 then pair.2 else definition73LocalTimePhaseBranchSwap d pair.2)
  have horiented : Measurable oriented := by
    dsimp only [oriented]
    split_ifs
    · exact hT
    · exact hT.comp (measurable_fst.prodMk ((definition73LocalTimePhaseBranchSwap d).measurable.comp measurable_snd))
  have slotted : (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂generalTreeForward d kind epsilon (topAtSlot slot anchor second)) =
      ∫⁻ second : PhasePoint d, ∫⁻ output, oriented (second, output)
        ∂definition73RegularContactKernel d kind (epsilon, (anchor, second)) := by
    apply lintegral_congr
    intro second
    have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) => T (second, output)) :=
      hT.comp measurable_prodMk_left
    unfold generalTreeForward
    rw [Kernel.comap_apply]
    dsimp only [oriented]
    fin_cases slot
    · rfl
    · change (∫⁻ output, T (second, output)
          ∂definition73RegularContactKernel d kind (epsilon, Prod.swap (anchor, second))) =
        ∫⁻ output, T (second, definition73LocalTimePhaseBranchSwap d output)
          ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))
      rw [definition73RegularContactKernel_branchSwap kind epsilon (anchor, second)]
      exact lintegral_map htest (definition73LocalTimePhaseBranchSwap d).measurable
  rw [slotted, forward_fixedFirst_angular hd he kind anchor horiented]
  congr 1
  -- integrand in the native product, then the signed clock substitution
  let G := fun parameters : Param =>
    generalTreeContactFlux anchor parameters *
      T (generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters,
        generalTreeContactOutput kind slot epsilon anchor parameters)
  have hG : Measurable G := by
    have hsecond := measurable_generalTreeContactSecond_of kind epsilon (measurable_const (a := anchor))
      (measurable_id (α := Param))
    have houtput := measurable_generalTreeContactOutput_of kind slot epsilon (measurable_const (a := anchor))
      (measurable_id (α := Param))
    have hflux := measurable_generalTreeContactFlux_of (measurable_const (a := anchor)) (measurable_id (α := Param))
    exact hflux.mul (hT.comp (hsecond.prodMk houtput))
  -- the unsigned integrand
  let H := fun parameters : Param =>
    ENNReal.ofReal (-min (⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ) 0) *
      oriented ((anchor.1 + parameters.1 • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d),
          parameters.2.2),
        (parameters.1, definition73SerialOutput kind epsilon (parameters.1, (anchor,
          (anchor.1 + parameters.1 • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d),
            parameters.2.2)))))
  have hH : Measurable H := by
    have hw : Measurable (fun parameters : Param => ((parameters.2.1 : Velocity d))) :=
      measurable_subtype_coe.comp measurable_snd.fst
    have hsecond : Measurable (fun parameters : Param =>
        ((anchor.1 + parameters.1 • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d),
          parameters.2.2) : PhasePoint d)) := by
      fun_prop
    have hserial : Measurable (fun parameters : Param =>
        definition73SerialOutput kind epsilon (parameters.1, (anchor,
          (anchor.1 + parameters.1 • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d),
            parameters.2.2)))) :=
      (continuous_definition73SerialOutput kind epsilon).measurable.comp
        (measurable_fst.prodMk (measurable_const.prodMk hsecond))
    exact (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_snd.snd).inner hw).min measurable_const).neg)).mul
      (horiented.comp (hsecond.prodMk (measurable_fst.prodMk hserial)))
  -- reorder the native integrals: velocity outermost to time outermost
  have reorder : (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        H (time, (omega, velocity)) ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ parameters, H parameters ∂angularVolume := by
    rw [← native_parameters hH]
    have hcurry : Measurable (Function.uncurry (fun (velocity : Velocity d) (time : ℝ) =>
        ∫⁻ omega : HardSphere.CollisionNormal d, H (time, (omega, velocity)) ∂HardSphere.collisionSphereMeasure d)) := by
      have h3 : Measurable (fun point : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
          H (point.1.2, (point.2, point.1.1))) :=
        hH.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
      exact h3.lintegral_prod_right'
    rw [lintegral_lintegral_swap hcurry.aemeasurable]
    apply lintegral_congr
    intro time
    have hpair : Measurable (Function.uncurry (fun (velocity : Velocity d) (omega : HardSphere.CollisionNormal d) =>
        H (time, (omega, velocity)))) :=
      hH.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    exact lintegral_lintegral_swap hpair.aemeasurable
  have reorderFull : (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            oriented ((anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity),
              (time, definition73SerialOutput kind epsilon
                (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d),
                  velocity)))))
          ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ parameters, H parameters ∂angularVolume := reorder
  rw [reorderFull]
  -- the signed clock substitution
  have signedEq (parameters : Param) :
      G parameters = H (generalTreeSignedClock kind parameters.1, parameters.2) := by
    dsimp only [G, H, oriented, generalTreeContactFlux, generalTreeContactSecond, generalTreeContactOutput]
  have preserving : MeasurePreserving (fun parameters : Param => (generalTreeSignedClock kind parameters.1, parameters.2))
      angularVolume angularVolume := by
    cases kind
    · exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)
    · exact MeasurePreserving.id _
  rw [← preserving.lintegral_comp hH]
  exact (lintegral_congr fun parameters => signedEq parameters).symm

end

end Boltzmann.Molecule.Section14GeneralTree
