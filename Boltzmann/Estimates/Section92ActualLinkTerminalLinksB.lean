module

public import Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB
public import Boltzmann.Estimates.Section92ActualLinkAssignmentB

/-!
# The initial links of the empty ends at the terminal of the weighted fold

Locked arXiv:2408.07818v3: Proposition 9.1(4), (9.8)–(9.9) and Proposition
9.2(3), (9.18)–(9.19) (printed pp. 76–78); Definition 9.4(2b), (3f) (pp. 83–84);
the remark before (9.78) and (9.78) (p. 89); the initial-link factor (3.9)
(p. 33).

The terminal remainder `R_N` of the extended fold carries the first block of
the plan (the terminal piece, the fixed output of the cut of `R_N` selecting
no atom) and every empty end of the leaf target (its free output,
`Section92ActualTerminalEmptyEndMassB`). An empty end `e` initially linked to
an edge `f` is good (Definition 9.4(3f)); its gain is the initial-link factor:
Proposition 9.2(3) integrates `x_e` against
`1*_ε(|x_e − x_f|) ≤ 1_{|x_e − x_f| ≤ ε^(1-υ)} + ε^υ` with `x_f` external, i.e. a
ball of radius `ε^(1-υ)` instead of the logarithmic box. At the terminal this
is literal when `f` is an edge of the terminal piece: the free output (no
atom) is a product of bottom volumes, integrated with the piece's state fixed.

* `lintegral_actualSource_prod_of_isEmpty_atom`: the source of a molecule
  without atoms integrates a product of per-edge functions as the product of
  their phase-space integrals.
* `empty_end_link_integral_le`: one empty end on its phase box (radius
  `≥ 1`) against the majorant of its link to an external position costs at
  most `2 ε^υ` times the box volume (`υ ≤ 1/2`, `d ≥ 1`).
* `normalized_free_link_integral_le`: a molecule without atoms on the
  logarithmic box, against link majorants of some of its edges to external
  positions: at most `emptyEndMass ^ #edges · (2 ε^υ) ^ #linked edges`.
* `normalized_empty_selection_link_le`: the same for the empty selection of a
  full molecule, with the links read between free-output edges and fixed
  (piece) edges and the piece event of normalized mass `m`.
* `weighted_terminal_piece_link_transferB`: the weighted terminal transfer of a
  piece event with a terminal factor that is, on regular target states, the
  product of the majorants of the links of empty ends to terminal-piece
  edges; cost `m · emptyEndMass ^ #ee · (2 ε^υ) ^ #linked empty ends`.
* `TerminalLinkReadingB`, `weighted_terminal_piece_reading_transferB`: the
  terminal links of a link assignment, read (`LinkReadsB`) on an empty end of
  `R_N` and a terminal-piece edge; the weighted terminal transfer with the
  assignment's terminal factor.
* `terminal_empty_link_ledgerB`, `terminal_bound_of_block_linkB`: the terminal
  bound `TerminalBoundB` for that cost, with the premise `linkedEmptyPaid` of
  the unweighted terminal replaced by `goodEmptyCount ≤ #onEmpty + #linked`
  (every good empty end paid by an initial-gain mark or a terminal link) and
  `2 ≤ c₁`.
* `exists_terminal_piece_eventB`: the piece event, its mass and the block
  inequality of each terminal certificate.
* `exists_weighted_terminal_link_transfer_and_boundB`: the dispatch on the
  terminal certificate: one cost per leaf with the weighted terminal transfer
  for the assignment's terminal factor and `TerminalBoundB` for `c₁ ≥ 2`.
* `assignmentWithTerminalLinksB`: an assignment with its terminal links
  replaced (its weights and the node validity are unchanged).

## Nonclaims

Only links of empty ends to edges of the terminal piece are consumed. An empty
end linked to an edge of a block peeled at an earlier node meets its partner's
variable only inside the lift (the fold integrates the empty ends last), and
the per-block ledger of `sector_constant_le_nineEightyOneB` cannot move a gain
paid at that node to the empty-end factor; two empty ends linked to each other
share one link factor, i.e. one `ε^υ` for two good empty ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkTerminalLinksB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open RawIncidence.OvSegment.AffectedSegmentPorts GeneralCutRawStateRecovery
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualTerminalEventTransferB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The source of a molecule without atoms -/

section NoAtom

-- copy of the private rawBottomBoundaryKernel_eq_dirac in Definition91ActualEmptyEndSource
private theorem rawBottomBoundaryKernel_eq_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (zero : M.atomCount = 0) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      Measure.dirac (definition73BottomSeed bottom) := by
  have atoms : List.ofFn schedule.atomAt = [] := by
    calc
      _ = List.ofFn (fun index : Fin 0 =>
          schedule.atomAt (Fin.cast zero.symm index)) :=
        List.ofFn_congr zero schedule.atomAt
      _ = [] := by simp only [List.ofFn_zero]
  rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms]
  simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply]

/-- **The source of a molecule without atoms integrates a product of
per-edge functions as the product of their phase-space integrals**: the raw
kernel is the Dirac mass at the seed of the bottom tuple, every edge is a
bottom end, and the bottom volume is a product. -/
theorem lintegral_actualSource_prod_of_isEmpty_atom (data : MoleculeData)
    (wf : data.WellFormed) [IsEmpty data.incidence.Atom] (d : ℕ) (epsilon : ℝ)
    (ψ : data.incidence.Edge → PhasePoint d → ℝ≥0∞) (measurableψ : ∀ edge, Measurable (ψ edge)) :
    ∫⁻ state, ∏ edge, ψ edge (state.1 edge) ∂actualSource data wf d epsilon =
      ∏ edge, ∫⁻ z, ψ edge z ∂volume := by
  have zero : data.incidence.atomCount = 0 := by
    simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
  have allBottom := isBottomEnd_of_isEmpty_atom data wf
  have measurableF : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      data.incidence => ∏ edge, ψ edge (state.1 edge)) :=
    Finset.measurable_prod _ fun edge _ =>
      (measurableψ edge).comp ((measurable_pi_apply edge).comp measurable_fst)
  unfold actualSource
  rw [(canonicalSchedule wf).lintegral_definition73ScheduledRegularJointMeasure (canonicalFamily wf)
    epsilon measurableF]
  have fiber : ∀ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
      (∫⁻ state, ∏ edge, ψ edge (state.1 edge)
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          bottom) =
        ∏ b : data.incidence.BottomEnd, ψ b.1 (bottom b) := by
    intro bottom
    rw [rawBottomBoundaryKernel_eq_dirac (canonicalSchedule wf) (canonicalFamily wf) zero epsilon
      bottom, lintegral_dirac' _ measurableF]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv allBottom) _ _ fun b => by
      rw [Equiv.subtypeUnivEquiv_apply, definition73BottomSeed_bottom]).symm
  rw [lintegral_congr fiber]
  have sameFintype : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameFintype, MeasureTheory.volume_pi,
    FinitePiDensity.lintegral_pi_prod _ (fun b : data.incidence.BottomEnd => ψ b.1)
      (fun b : data.incidence.BottomEnd => measurableψ b.1)]
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv allBottom) _ _ fun _ => rfl

end NoAtom

/-! ## One empty end against a link majorant -/

section EndIntegral

/-- `υ ≤ 1 - υ`: `υ = 3^(-d-1) ≤ 1/3`. -/
theorem initialLinkUpsilon_le_one_sub (d : ℕ) :
    initialLinkUpsilon d ≤ 1 - initialLinkUpsilon d := by
  have third : initialLinkUpsilon d ≤ 1 / 3 := by
    have power : (3 : ℝ) ^ (-(d : ℤ) - 1) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have inverse : (3 : ℝ) ^ (-1 : ℤ) = 1 / 3 := by norm_num
    unfold initialLinkUpsilon
    rw [← inverse]
    exact power
  linarith

/-- **The near threshold is below the far value**: `ε^(1-υ) ≤ ε^υ` for
`0 < ε ≤ 1`. -/
theorem nearThreshold_le_farThreshold (d : ℕ) {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ 1) :
    RawIncidence.nearThreshold d epsilon ≤ RawIncidence.farThreshold d epsilon := by
  change epsilon ^ (1 - initialLinkUpsilon d) ≤ epsilon ^ initialLinkUpsilon d
  exact Real.rpow_le_rpow_of_exponent_ge positive small (initialLinkUpsilon_le_one_sub d)

/-- **The near ball is a fraction `ε^υ` of a ball of radius at least one**
(`d ≥ 1`, `0 < ε ≤ 1`): `ε^{(1-υ)d} ≤ ε^{1-υ} ≤ ε^υ ≤ ε^υ r^d`. -/
theorem volume_near_ball_le (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ 1) (y : Position d) {rX : ℝ} (rXOne : 1 ≤ rX) :
    (volume : Measure (Position d)) (Metric.closedBall y (RawIncidence.nearThreshold d epsilon)) ≤
      ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
        (volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have nearNonnegative : 0 ≤ RawIncidence.nearThreshold d epsilon := by
    unfold RawIncidence.nearThreshold
    exact Real.rpow_nonneg positive.le _
  have nearOne : RawIncidence.nearThreshold d epsilon ≤ 1 := by
    unfold RawIncidence.nearThreshold
    exact Real.rpow_le_one positive.le small
      (by linarith [initialLinkUpsilon_le_one_sub d, initialLinkUpsilon_pos d])
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon := (farThreshold_pos positive).le
  have power : RawIncidence.nearThreshold d epsilon ^ d ≤
      RawIncidence.farThreshold d epsilon * rX ^ d :=
    calc RawIncidence.nearThreshold d epsilon ^ d ≤ RawIncidence.nearThreshold d epsilon :=
          pow_le_of_le_one nearNonnegative nearOne (by omega)
      _ ≤ RawIncidence.farThreshold d epsilon := nearThreshold_le_farThreshold d positive small
      _ ≤ RawIncidence.farThreshold d epsilon * rX ^ d :=
          le_mul_of_one_le_right farNonnegative (one_le_pow₀ rXOne)
  rw [EuclideanSpace.volume_closedBall (Fin d), EuclideanSpace.volume_closedBall (Fin d),
    Fintype.card_fin, ← mul_assoc, ← ENNReal.ofReal_pow nearNonnegative,
    ← ENNReal.ofReal_pow (zero_le_one.trans rXOne), ← ENNReal.ofReal_mul farNonnegative]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal power) le_rfl

/-- The phase box of one edge: position within `rX` of the center, speed at
most `rV`. -/
def edgeBox {d : ℕ} (center : Position d) (rX rV : ℝ) : Set (PhasePoint d) :=
  Metric.closedBall center rX ×ˢ Metric.closedBall (0 : Velocity d) rV

theorem measurableSet_edgeBox {d : ℕ} (center : Position d) (rX rV : ℝ) :
    MeasurableSet (edgeBox center rX rV) :=
  measurableSet_closedBall.prod measurableSet_closedBall

theorem volume_edgeBox {d : ℕ} (center : Position d) (rX rV : ℝ) :
    (volume : Measure (PhasePoint d)) (edgeBox center rX rV) =
      (volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
        (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV) := by
  rw [edgeBox, phasePoint_volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_closedBall_center (volume : Measure (Position d)) center rX]

/-- **One empty end against the link majorant of its distance to an external
position** (Proposition 9.2(3)): on the phase box of position radius
`rX ≥ 1`, the phase integral of the majorant `1*_ε` of `|x − y|` is at most
`2 ε^υ` times the box volume: the near part is the ball of radius `ε^(1-υ)`
around `y`, the far part is `ε^υ`. -/
theorem empty_end_link_integral_le (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ 1) (center y : Position d) {rX : ℝ} (rXOne : 1 ≤ rX) (rV : ℝ) :
    ∫⁻ z : PhasePoint d, (edgeBox center rX rV).indicator 1 z *
        ENNReal.ofReal (linkMajorant d epsilon (dist z.1 y)) ≤
      2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
        ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV)) := by
  have measurableBox := measurableSet_edgeBox center rX rV
  have measurableNear := measurableSet_edgeBox y (RawIncidence.nearThreshold d epsilon) rV
  have pointwise : ∀ z : PhasePoint d, (edgeBox center rX rV).indicator 1 z *
        ENNReal.ofReal (linkMajorant d epsilon (dist z.1 y)) ≤
      (edgeBox y (RawIncidence.nearThreshold d epsilon) rV).indicator 1 z +
        ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          (edgeBox center rX rV).indicator 1 z := by
    intro z
    by_cases inside : z ∈ edgeBox center rX rV
    · rw [Set.indicator_of_mem inside, Pi.one_apply, one_mul, mul_one]
      refine (ofReal_linkMajorant_le_near_add_far positive _).trans (add_le_add ?_ le_rfl)
      by_cases near : dist z.1 y ∈ Set.Iic (RawIncidence.nearThreshold d epsilon)
      · have member : z ∈ edgeBox y (RawIncidence.nearThreshold d epsilon) rV :=
          ⟨Metric.mem_closedBall.mpr near, inside.2⟩
        simp only [Set.indicator_of_mem near, Set.indicator_of_mem member, Pi.one_apply, le_refl]
      · rw [Set.indicator_of_notMem near]
        exact bot_le
    · rw [Set.indicator_of_notMem inside, zero_mul]
      exact bot_le
  calc ∫⁻ z : PhasePoint d, (edgeBox center rX rV).indicator 1 z *
          ENNReal.ofReal (linkMajorant d epsilon (dist z.1 y))
      ≤ ∫⁻ z : PhasePoint d, ((edgeBox y (RawIncidence.nearThreshold d epsilon) rV).indicator 1 z +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            (edgeBox center rX rV).indicator 1 z) := lintegral_mono pointwise
    _ = (volume : Measure (PhasePoint d)) (edgeBox y (RawIncidence.nearThreshold d epsilon) rV) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            (volume : Measure (PhasePoint d)) (edgeBox center rX rV) := by
      rw [lintegral_add_left (measurable_one.indicator measurableNear),
        lintegral_const_mul _ (measurable_one.indicator measurableBox),
        lintegral_indicator_one measurableNear, lintegral_indicator_one measurableBox]
    _ ≤ ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          (volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV) +
        ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
            (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV)) := by
      rw [volume_edgeBox center rX rV]
      refine add_le_add ?_ le_rfl
      rw [edgeBox, phasePoint_volume_eq_prod, Measure.prod_prod]
      exact mul_le_mul' (volume_near_ball_le d hd positive small y rXOne) le_rfl
    _ = _ := by ring

/-- The box event of all edges is the product of the edge boxes. -/
theorem emptyBoxEvent_indicator_eq_prod {d : ℕ} {M : RawIncidence} (center : M.Edge → Position d)
    (rX rV : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (emptyBoxEvent center rX rV).indicator
        (1 : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) state =
      ∏ edge, (edgeBox (center edge) rX rV).indicator (1 : PhasePoint d → ℝ≥0∞) (state.1 edge) := by
  have member : ∀ edge, state.1 edge ∈ edgeBox (center edge) rX rV ↔
      ‖(state.1 edge).1 - center edge‖ ≤ rX ∧ ‖(state.1 edge).2‖ ≤ rV := by
    intro edge
    simp only [edgeBox, Set.mem_prod, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  by_cases inside : state ∈ emptyBoxEvent center rX rV
  · rw [Set.indicator_of_mem inside, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun edge _ => ?_
    rw [Set.indicator_of_mem ((member edge).mpr (inside edge)), Pi.one_apply]
  · rw [Set.indicator_of_notMem inside]
    simp only [emptyBoxEvent, Set.mem_ofPred_eq, not_forall] at inside
    obtain ⟨edge, outside⟩ := inside
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ edge)
      (Set.indicator_of_notMem (fun h => outside ((member edge).mp h)) _)

/-- **A molecule without atoms on the logarithmic box against link
majorants.** Every edge in its logarithmic phase box, and some edges `g i`
linked to external positions `y i`: the normalized source integral is at most
`emptyEndMass ^ #edges · (2 ε^υ) ^ #(linked edges)`. Each edge is integrated
on its own (the source is the product of the bottom volumes); a linked edge
costs `2 ε^υ` times its box (`empty_end_link_integral_le`, with one of its
links; the others are at most one). -/
theorem normalized_free_link_integral_le (data : MoleculeData) (wf : data.WellFormed)
    (noAtom : IsEmpty data.incidence.Atom) (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ Real.exp (-(emptyThreshold d)))
    (Cx Cv : ℝ) (CxNonnegative : 0 ≤ Cx) (center : data.incidence.Edge → Position d)
    {ι : Type*} (links : Finset ι) (g : ι → data.incidence.Edge) (y : ι → Position d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, (emptyBoxEvent center (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv)).indicator 1 state *
          ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (state.1 (g i)).1 (y i)))
          ∂actualSource data wf d epsilon ≤
      ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) ^ data.incidence.edgeCount *
        (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card := by
  haveI := noAtom
  have thresholdOne : 1 ≤ emptyThreshold d := le_max_left _ _
  have logOne : 1 ≤ |Real.log epsilon| := thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : epsilon ≤ 1 := small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have rXOne : 1 ≤ |Real.log epsilon| ^ Cx := Real.one_le_rpow logOne CxNonnegative
  have measurableψ : ∀ edge, Measurable (fun z : PhasePoint d =>
      (edgeBox (center edge) (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1 z *
        ∏ i ∈ links.filter (fun i => g i = edge),
          ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y i)))) := fun edge =>
    (measurable_one.indicator (measurableSet_edgeBox _ _ _)).mul
      (Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp
        ((measurable_linkMajorant d epsilon).comp (measurable_fst.dist measurable_const)))
  have integrand : ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      (emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1 state *
          ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (state.1 (g i)).1 (y i))) =
        ∏ edge, (edgeBox (center edge) (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv)).indicator 1 (state.1 edge) *
          ∏ i ∈ links.filter (fun i => g i = edge),
            ENNReal.ofReal (linkMajorant d epsilon (dist (state.1 edge).1 (y i))) := by
    intro state
    rw [emptyBoxEvent_indicator_eq_prod, ← Finset.prod_fiberwise links g,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun edge _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i member => ?_
    rw [(Finset.mem_filter.mp member).2]
  rw [lintegral_congr integrand, lintegral_actualSource_prod_of_isEmpty_atom data wf d epsilon
    (fun edge z => (edgeBox (center edge) (|Real.log epsilon| ^ Cx)
      (|Real.log epsilon| ^ Cv)).indicator 1 z *
        ∏ i ∈ links.filter (fun i => g i = edge),
          ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y i)))) measurableψ]
  have endBound : ∀ edge, (∫⁻ z : PhasePoint d,
      (edgeBox (center edge) (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1 z *
        ∏ i ∈ links.filter (fun i => g i = edge),
          ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y i)))) ≤
      (if edge ∈ links.image g then 2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)
        else 1) *
        ((volume : Measure (Position d))
            (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
          (volume : Measure (Velocity d))
            (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))) := by
    intro edge
    by_cases linked : edge ∈ links.image g
    · rw [ite_eq_left linked]
      obtain ⟨i, member, same⟩ := Finset.mem_image.mp linked
      have inFiber : i ∈ links.filter (fun i => g i = edge) :=
        Finset.mem_filter.mpr ⟨member, same⟩
      calc (∫⁻ z : PhasePoint d, (edgeBox (center edge) (|Real.log epsilon| ^ Cx)
              (|Real.log epsilon| ^ Cv)).indicator 1 z *
            ∏ j ∈ links.filter (fun i => g i = edge),
              ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y j))))
          ≤ ∫⁻ z : PhasePoint d, (edgeBox (center edge) (|Real.log epsilon| ^ Cx)
              (|Real.log epsilon| ^ Cv)).indicator 1 z *
              ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y i))) := by
            refine lintegral_mono fun z => mul_le_mul' le_rfl ?_
            rw [← Finset.mul_prod_erase _ _ inFiber]
            refine mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => ?_)
            exact ENNReal.ofReal_le_one.mpr (linkMajorant_le_one positive epsilonOne _)
        _ ≤ _ := empty_end_link_integral_le d hd positive epsilonOne (center edge) (y i) rXOne _
    · rw [ite_eq_right linked, one_mul]
      have emptyFiber : links.filter (fun i => g i = edge) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i inFiber
        exact linked (Finset.mem_image.mpr
          ⟨i, (Finset.mem_filter.mp inFiber).1, (Finset.mem_filter.mp inFiber).2⟩)
      have volumeEq : (∫⁻ z : PhasePoint d, (edgeBox (center edge) (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv)).indicator 1 z *
          ∏ j ∈ links.filter (fun i => g i = edge),
            ENNReal.ofReal (linkMajorant d epsilon (dist z.1 (y j)))) =
          (volume : Measure (Position d))
              (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
            (volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)) := by
        rw [emptyFiber]
        simp only [Finset.prod_empty, mul_one]
        rw [lintegral_indicator_one (measurableSet_edgeBox _ _ _), volume_edgeBox]
      exact volumeEq.le
  have productEq : ∏ edge : data.incidence.Edge,
      (if edge ∈ links.image g then 2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)
        else 1) *
        ((volume : Measure (Position d))
            (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
          (volume : Measure (Velocity d))
            (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))) =
      (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card *
        ((volume : Measure (Position d))
            (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
          (volume : Measure (Velocity d))
            (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))) ^
          data.incidence.edgeCount := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Identity.card]
  have epsilonFactor : ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) =
      ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1))) ^ data.incidence.edgeCount := by
    rw [associatedEpsilonFactor_of_isEmpty_atom data wf d hd positive,
      ENNReal.ofReal_pow (Real.rpow_nonneg positive.le _)]
  have boxLe := empty_end_box_le d (by omega) positive small Cx Cv
  calc _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ((2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card *
          ((volume : Measure (Position d))
              (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
            (volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))) ^
            data.incidence.edgeCount) :=
        mul_le_mul' le_rfl ((Finset.prod_le_prod fun edge _ => endBound edge).trans
          productEq.le)
    _ = (ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1))) *
          ((volume : Measure (Position d))
              (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
            (volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)))) ^
            data.incidence.edgeCount *
        (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card := by
      rw [epsilonFactor]
      ring
    _ ≤ _ := mul_le_mul' (pow_le_pow_left₀ zero_le boxLe _) le_rfl

end EndIntegral

/-! ## The empty selection of a full molecule with links -/

section CutEvent

/-- The position of one edge is a measurable function of the all-edge state. -/
theorem measurable_edge_positionB {d : ℕ} {M : RawIncidence} (e : M.Edge) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M => (state.1 e).1) :=
  measurable_fst.comp ((measurable_pi_apply e).comp measurable_fst)

open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
  RawIncidence.OvSegment.GeneralCutOriginalFactors GeneralCutOutputKernelComposition in
-- copy of the private isolated_output_readback in Section92ActualTerminalEmptyEndMassB
private theorem isolated_output_readback
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (AffectedOriginalClass path.linePathWellFormed selection))
    (dimension : ℕ)
    (pair : Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection false).incidence) :
    generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection
        (recoverOriginalCutPair M path selection dimension pair)) = pair := by
  let whole := MixedFixedRootComposition.wholeOf M path selection pair
  let original := MixedFixedRootComposition.unaffectedInverseState M path selection
    unaffected dimension whole
  have inverse := MixedFixedRootComposition.originalState_unaffectedInverseState M path
    selection unaffected dimension whole
  have outputs : generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection original) =
        pair := by
    rw [inverse]
    exact Prod.ext (MixedFixedRootComposition.outputState_wholeOf_true M path selection pair)
      (MixedFixedRootComposition.outputState_wholeOf_false M path selection pair)
  have recover := recoverOriginalCutPair_read M path selection dimension original
  rw [outputs] at recover
  rw [recover]
  exact outputs

/-- `ofReal m · (ofReal E ^ n · (2 ofReal f) ^ k) = ofReal (m E^n (2f)^k)`. -/
private theorem ofReal_link_cost_eq {m E f : ℝ} (n k : ℕ) (hE : 0 ≤ E) (hf : 0 ≤ f) :
    ENNReal.ofReal m * (ENNReal.ofReal E ^ n * (2 * ENNReal.ofReal f) ^ k) =
      ENNReal.ofReal (m * E ^ n * (2 * f) ^ k) := by
  have twoF : (0 : ℝ) ≤ 2 * f := mul_nonneg zero_le_two hf
  rw [mul_assoc m, ENNReal.ofReal_mul' (mul_nonneg (pow_nonneg hE n) (pow_nonneg twoF k)),
    ENNReal.ofReal_mul (pow_nonneg hE n), ENNReal.ofReal_pow hE, ENNReal.ofReal_pow twoF,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **The normalized mass of the empty selection of a full molecule with
links of empty ends to piece edges.** Split along the cut selecting no atom:
the fixed output (the piece, with its collision constraints) carries the
event `E_piece` of normalized mass at most `m` under its OWN source; every
edge of the free output (the empty ends) lies in its logarithmic box, and the
links `i` join the free edge `g i` and the piece edge `h i`. With the piece
state fixed, the free output is integrated edge by edge
(`normalized_free_link_integral_le` at the external positions of the piece
edges), so the normalized integral is at most
`m · emptyEndMass ^ #ee · (2 ε^υ) ^ #(linked empty ends)`. -/
theorem normalized_empty_selection_link_le (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-(emptyThreshold d))) (Cx Cv : ℝ) (CxNonnegative : 0 ≤ Cx)
    (center : (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
      true).incidence.Edge → Position d)
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence))
    (measurablePiece : MeasurableSet Epiece) (m : ℝ)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
      actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
        (generalCutOutputData_wellFormed data wf ∅ false) d epsilon Epiece ≤ ENNReal.ofReal m)
    {ι : Type*} (links : Finset ι)
    (g : ι → (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence.Edge)
    (h : ι → (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
      false).incidence.Edge) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, (ThirtyThreeB.leafReader data wf (∅ : Finset data.incidence.Atom) d ⁻¹' Epiece ∩
            ActualNativeKeptFreeReadback.freeReader data wf (∅ : Finset data.incidence.Atom) d ⁻¹'
              emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator
          (fun state => ∏ i ∈ links, edgeLinkMajorantB d epsilon
            (isolatedFreeEdgeB data wf ∅ (empty_selection_unaffected data wf) (g i))
            (isolatedPieceEdgeB data wf ∅ (empty_selection_unaffected data wf) (h i)) state) state
          ∂actualSource data wf d epsilon ≤
      ENNReal.ofReal (m * emptyEndMass d epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount data.incidence *
        (2 * RawIncidence.farThreshold d epsilon) ^ (links.image g).card) := by
  have unaffected := empty_selection_unaffected data wf
  let E := ThirtyThreeB.leafReader data wf (∅ : Finset data.incidence.Atom) d ⁻¹' Epiece ∩
    ActualNativeKeptFreeReadback.freeReader data wf (∅ : Finset data.incidence.Atom) d ⁻¹'
      emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
  let π : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ := fun state =>
    ∏ i ∈ links, edgeLinkMajorantB d epsilon (isolatedFreeEdgeB data wf ∅ unaffected (g i))
      (isolatedPieceEdgeB data wf ∅ unaffected (h i)) state
  have measurableE : MeasurableSet E :=
    ((ThirtyThreeB.measurable_leafReader data wf ∅ d) measurablePiece).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader data wf ∅ d)
        (measurableSet_emptyBoxEvent center _ _))
  have measurableπ : Measurable π :=
    Finset.measurable_prod _ fun i _ => measurable_edgeLinkMajorantB epsilon _ _
  let F : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence →
      ℝ≥0∞ := fun free child =>
    Epiece.indicator 1 child *
      ((emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1 free *
        ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (free.1 (g i)).1
          (child.1 (h i)).1)))
  have point : ∀ free child,
      E.indicator π (recoverOriginalCutPair data wf ∅ d (free, child)) = F free child := by
    intro free child
    have fixedRead : ThirtyThreeB.leafReader data wf ∅ d
        (recoverOriginalCutPair data wf ∅ d (free, child)) = child :=
      congrArg Prod.snd (isolated_output_readback data wf ∅ unaffected d (free, child))
    have freeRead : ActualNativeKeptFreeReadback.freeReader data wf ∅ d
        (recoverOriginalCutPair data wf ∅ d (free, child)) = free :=
      ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf ∅ d full (free, child)
    have linkRead : π (recoverOriginalCutPair data wf ∅ d (free, child)) =
        ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (free.1 (g i)).1
          (child.1 (h i)).1)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold edgeLinkMajorantB
      rw [← isolated_free_phaseB data wf ∅ unaffected _ (g i),
        ← isolated_piece_phaseB data wf ∅ unaffected _ (h i), freeRead, fixedRead]
    by_cases inFree : free ∈ emptyBoxEvent center (|Real.log epsilon| ^ Cx)
        (|Real.log epsilon| ^ Cv) <;> by_cases inFixed : child ∈ Epiece
    · have member : recoverOriginalCutPair data wf ∅ d (free, child) ∈ E :=
        ⟨by simpa only [Set.mem_preimage, fixedRead] using inFixed,
          by simpa only [Set.mem_preimage, freeRead] using inFree⟩
      rw [Set.indicator_of_mem member, linkRead]
      simp only [F, Set.indicator_of_mem inFixed, Set.indicator_of_mem inFree, Pi.one_apply,
        one_mul]
    · have outside : recoverOriginalCutPair data wf ∅ d (free, child) ∉ E := by
        rintro ⟨inside, -⟩
        exact inFixed (by simpa only [Set.mem_preimage, fixedRead] using inside)
      rw [Set.indicator_of_notMem outside]
      simp only [F, Set.indicator_of_notMem inFixed, zero_mul]
    · have outside : recoverOriginalCutPair data wf ∅ d (free, child) ∉ E := by
        rintro ⟨-, inside⟩
        exact inFree (by simpa only [Set.mem_preimage, freeRead] using inside)
      rw [Set.indicator_of_notMem outside]
      simp only [F, Set.indicator_of_notMem inFree, zero_mul, mul_zero]
    · have outside : recoverOriginalCutPair data wf ∅ d (free, child) ∉ E := by
        rintro ⟨-, inside⟩
        exact inFree (by simpa only [Set.mem_preimage, freeRead] using inside)
      rw [Set.indicator_of_notMem outside]
      simp only [F, Set.indicator_of_notMem inFree, zero_mul, mul_zero]
  have measurableF : Measurable (Function.uncurry F) := by
    show Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence ×
        Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence =>
      Epiece.indicator 1 pair.2 *
        ((emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1
            pair.1 *
          ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (pair.1.1 (g i)).1
            (pair.2.1 (h i)).1))))
    refine ((measurable_one.indicator measurablePiece).comp measurable_snd).mul
      (((measurable_one.indicator (measurableSet_emptyBoxEvent center _ _)).comp
        measurable_fst).mul
        (Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp
          ((measurable_linkMajorant d epsilon).comp (Measurable.dist ?_ ?_))))
    · exact measurable_fst.comp ((measurable_pi_apply (g i)).comp
        (measurable_fst.comp measurable_fst))
    · exact measurable_fst.comp ((measurable_pi_apply (h i)).comp
        (measurable_fst.comp measurable_snd))
  haveI : SFinite (actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
      (generalCutOutputData_wellFormed data wf ∅ true) d epsilon) :=
    RawIncidence.Definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      _ _ _
  haveI : SFinite (actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
      false) (generalCutOutputData_wellFormed data wf ∅ false) d epsilon) :=
    RawIncidence.Definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      _ _ _
  have rewriteIntegral : ∫⁻ state, E.indicator π state ∂actualSource data wf d epsilon =
      ∫⁻ child, ∫⁻ free, F free child
        ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
          (generalCutOutputData_wellFormed data wf ∅ true) d epsilon
        ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
          (generalCutOutputData_wellFormed data wf ∅ false) d epsilon := by
    rw [MixedFixedRootComposition.lintegral_actualSource_unaffected data wf ∅ unaffected d epsilon
      (measurableπ.indicator measurableE)]
    calc _ = ∫⁻ free, ∫⁻ child, F free child
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
            (generalCutOutputData_wellFormed data wf ∅ false) d epsilon
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
            (generalCutOutputData_wellFormed data wf ∅ true) d epsilon :=
          lintegral_congr fun free => lintegral_congr fun child => point free child
      _ = _ := lintegral_lintegral_swap measurableF.aemeasurable
  have inner : ∀ child, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence epsilon) *
      ∫⁻ free, F free child
        ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
          (generalCutOutputData_wellFormed data wf ∅ true) d epsilon ≤
        Epiece.indicator 1 child *
          (ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) ^
              (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
                true).incidence.edgeCount *
            (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card) := by
    intro child
    have measurableInner : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence =>
        (emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1
            free *
          ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (free.1 (g i)).1
            (child.1 (h i)).1))) :=
      (measurable_one.indicator (measurableSet_emptyBoxEvent center _ _)).mul
        (Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp
          ((measurable_linkMajorant d epsilon).comp
            ((measurable_edge_positionB (g i)).dist measurable_const)))
    have freeBound := normalized_free_link_integral_le
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
      (generalCutOutputData_wellFormed data wf ∅ true) (empty_selection_free_isEmpty_atom data wf)
      d hd positive small Cx Cv CxNonnegative center links g (fun i => (child.1 (h i)).1)
    show ENNReal.ofReal _ * ∫⁻ free, Epiece.indicator 1 child *
        ((emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)).indicator 1
            free *
          ∏ i ∈ links, ENNReal.ofReal (linkMajorant d epsilon (dist (free.1 (g i)).1
            (child.1 (h i)).1))) ∂_ ≤ _
    rw [lintegral_const_mul _ measurableInner, mul_left_comm]
    exact mul_le_mul' le_rfl freeBound
  have splitFactor :=
    MoleculeData.GeneralCutOutputNormalization.generalCutOutput_associatedEpsilonFactor_mul
      data wf (∅ : Finset data.incidence.Atom) d positive.ne'
  have freeNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence epsilon :=
    zpow_nonneg positive.le _
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      ∫⁻ state, E.indicator π state ∂actualSource data wf d epsilon ≤ _
  rw [rewriteIntegral, ← splitFactor, ENNReal.ofReal_mul freeNonnegative,
    ← ofReal_link_cost_eq _ _ (emptyEndMass_nonneg d positive Cx Cv)
      (farThreshold_pos positive).le, ← empty_selection_free_edgeCount data wf]
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence epsilon) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
        ∫⁻ child, ∫⁻ free, F free child
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
            (generalCutOutputData_wellFormed data wf ∅ true) d epsilon
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
            (generalCutOutputData_wellFormed data wf ∅ false) d epsilon =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
        ∫⁻ child, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence
              epsilon) *
          ∫⁻ free, F free child
            ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
              (generalCutOutputData_wellFormed data wf ∅ true) d epsilon
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
            (generalCutOutputData_wellFormed data wf ∅ false) d epsilon := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
        ∫⁻ child, Epiece.indicator 1 child *
          (ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) ^
              (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
                true).incidence.edgeCount *
            (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card)
          ∂actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
            (generalCutOutputData_wellFormed data wf ∅ false) d epsilon :=
        mul_le_mul' le_rfl (lintegral_mono inner)
    _ = (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
        actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
          (generalCutOutputData_wellFormed data wf ∅ false) d epsilon Epiece) *
        (ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) ^
            (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
              true).incidence.edgeCount *
          (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^ (links.image g).card) := by
        rw [lintegral_mul_const _ (measurable_one.indicator measurablePiece),
          lintegral_indicator_one measurablePiece]
        ring
    _ ≤ _ := mul_le_mul' mass le_rfl

end CutEvent

/-! ## The original edges of the terminal remainder -/

section OriginalEdges

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The original (leaf target) edge of an empty end of the terminal remainder,
an edge of the free output of its empty selection. -/
abbrev terminalEmptyOriginalEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge) :
    (output.word.target leaf.1).incidence.Edge :=
  actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
    (isolatedFreeEdgeB (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅
      (terminal_unaffectedB output leaf select noTwo) edge)

/-- The original (leaf target) edge of an edge of the terminal piece. -/
abbrev terminalPieceOriginalEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (terminalPieceB output leaf select noTwo).incidence.Edge) :
    (output.word.target leaf.1).incidence.Edge :=
  actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
    (isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅
      (terminal_unaffectedB output leaf select noTwo) edge)

end OriginalEdges

/-! ## The weighted terminal transfer with terminal links -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted terminal transfer of a piece event with terminal links.**
The setup of `weighted_terminal_piece_event_transferB` (the piece event
`E_piece` read on the support, of normalized mass at most `m` under the
piece's own source), a weight `H ≤ 1`, and a terminal factor `T` that on
regular target states is the product of the majorants of links joining the
empty ends `g i` of `R_N` to the terminal-piece edges `h i`. The terminal
transfers with cost `m · emptyEndMass ^ #ee · (2 ε^υ) ^ #(linked empty ends)`:
on the support of the fold's test the factor is read at the terminal state
(`edgeLinkMajorantB_prefix_read`) and leaves the lift
(`actual_prefix_lift_pull_outB`), the inventory bounds the lift of `G₀ · H`
by its constant, and the remaining integral is
`normalized_empty_selection_link_le`. -/
theorem weighted_terminal_piece_link_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence))
    (measurablePiece : MeasurableSet Epiece)
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Epiece)
    (m : ℝ)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Epiece ≤
        ENNReal.ofReal m)
    {ι : Type*} (links : Finset ι)
    (g : ι → (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge)
    (h : ι → (terminalPieceB output leaf select noTwo).incidence.Edge)
    (H Tfactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (weightOne : ∀ original, H original ≤ 1)
    (factorRead : ∀ original, TargetRegularB output leaf original →
      Tfactor original = ∏ i ∈ links, edgeLinkMajorantB d p.epsilon
        (terminalEmptyOriginalEdgeB output leaf select noTwo (g i))
        (terminalPieceOriginalEdgeB output leaf select noTwo (h i)) original) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor
      (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card)) := by
  intro C inventory
  let R := terminalRemainderB output leaf select noTwo
  have unaffected := terminal_unaffectedB output leaf select noTwo
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let π : Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞ := fun state =>
    ∏ i ∈ links, edgeLinkMajorantB d p.epsilon (isolatedFreeEdgeB R.data R.wf ∅ unaffected (g i))
      (isolatedPieceEdgeB R.data R.wf ∅ unaffected (h i)) state
  change GaussianInventoryAtB packet.1 gamma (fun original => G original * H original) C
    at inventory
  have finiteπ : ∀ state, π state ≠ ⊤ := fun state =>
    ENNReal.prod_ne_top fun i _ => edgeLinkMajorantB_ne_top p.epsilon _ _ state
  have measurableπ : Measurable π :=
    Finset.measurable_prod _ fun i _ => measurable_edgeLinkMajorantB p.epsilon _ _
  have integrandEq : (fun (_ : ℝ≥0∞) original => G original * (H original * Tfactor original)) =
      (fun (_ : ℝ≥0∞) original => G original *
        (π (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select) d
          original) * H original)) := by
    funext b original
    refine speed_gaussian_mul_congr_of_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv q ell before highest
      (fun o => H o * Tfactor o)
      (fun o => π (actualBuildPrefixStateB output leaf select noTwo
        (terminalIndexB output leaf select) d o) * H o) (fun o regular => ?_) original
    show H o * Tfactor o = π (actualBuildPrefixStateB output leaf select noTwo
      (terminalIndexB output leaf select) d o) * H o
    rw [factorRead o regular, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (edgeLinkMajorantB_prefix_read p output leaf select noTwo
      (terminalIndexB output leaf select) p.epsilon _ _ o).symm
  have pulled : ∀ state, packet.1.lift
      (fun _ original => G original * (H original * Tfactor original)) 1 state =
        π state * packet.1.lift (fun _ original => G original * H original) 1 state := by
    intro state
    have rewritten := congrArg (fun F => packet.1.lift F 1 state) integrandEq
    exact rewritten.trans (actual_prefix_lift_pull_outB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv (terminalIndexB output leaf select)
      (terminalIndexB_guard output leaf select) π finiteπ (fun _ original => H original) 1 state)
  have liftBound : ∀ state,
      packet.1.lift (fun _ original => G original * H original) 1 state ≤ C := by
    intro state
    have gaussian : ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
          (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo
            (terminalIndexB output leaf select)).2 d state))
    refine (inventory.2 1 state).trans ?_
    rw [div_eq_mul_inv]
    calc
      C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
          (ENNReal.ofReal
            (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
              (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ C * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl gaussian) inverse
      _ = C := by rw [mul_one, mul_one]
  let center : R.data.incidence.Edge → Position d := fun edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo (terminalIndexB output leaf select)
          edge))))
  let freeCenter : (generalCutOutputData R.data R.wf (∅ : Finset R.data.incidence.Atom)
      true).incidence.Edge → Position d :=
    fun edge => center (isolatedFreeEdgeB R.data R.wf ∅ unaffected edge)
  let E := ThirtyThreeB.leafReader R.data R.wf ∅ d ⁻¹' Epiece ∩
    ActualNativeKeptFreeReadback.freeReader R.data R.wf ∅ d ⁻¹'
      emptyBoxEvent freeCenter (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv)
  have measurableE : MeasurableSet E :=
    ((ThirtyThreeB.measurable_leafReader R.data R.wf ∅ d) measurablePiece).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader R.data R.wf ∅ d)
        (measurableSet_emptyBoxEvent freeCenter _ _))
  have support : ∀ state,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select) 1 state ≠ 0 → state ∈ E := by
    intro state nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) 1 state ≠ 0 := by
      simpa only [mul_one] using nonzero
    have boxed := covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    refine ⟨event 1 state nonzero, ?_⟩
    intro edge
    rw [isolated_free_phaseB R.data R.wf ∅ unaffected state edge]
    exact ⟨(boxed _).trans (radiusBound _), capped _⟩
  have pointwise : ∀ state, packet.1.lift
      (fun _ original => G original * (H original * Tfactor original)) 1 state ≤
        C * E.indicator π state := by
    intro state
    rw [pulled state]
    by_cases zero : packet.1.lift (fun _ original => G original * H original) 1 state = 0
    · rw [zero, mul_zero]
      exact bot_le
    · have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) H weightOne
        1 state zero
      rw [Set.indicator_of_mem (support state plain), mul_comm C]
      exact mul_le_mul' le_rfl (liftBound state)
  have total := normalized_empty_selection_link_le R.data R.wf R.full d (by omega)
    p.epsilon_positive small Cx Cv CxNonnegative freeCenter Epiece measurablePiece m mass links g h
  rw [prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)] at total
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, packet.1.lift (fun _ original => G original * (H original * Tfactor original)) 1
        state ∂actualSource R.data R.wf d p.epsilon ≤ _
  calc _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, C * E.indicator π state ∂actualSource R.data R.wf d p.epsilon :=
        mul_le_mul' le_rfl (lintegral_mono pointwise)
    _ = C * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, E.indicator π state ∂actualSource R.data R.wf d p.epsilon) := by
        rw [lintegral_const_mul _ (measurableπ.indicator measurableE)]
        ring
    _ ≤ C * ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card) :=
        mul_le_mul' le_rfl total
    _ = _ := mul_comm _ _

end Transfers

/-! ## The terminal links of an assignment -/

section Reading

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A terminal reading of the terminal links of an assignment**: every
terminal link is read (`LinkReadsB`: Definition 9.4's maximal ov-segments of
the leaf target) on the original edges of an empty end of the terminal
remainder and of an edge of the terminal piece. -/
structure TerminalLinkReadingB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (a : LinkAssignmentB output leaf select) where
  /-- The empty end of `R_N` of a terminal link. -/
  emptyEdge : source.molecule.data.incidence.Link →
    (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge
  /-- The terminal-piece edge of a terminal link. -/
  pieceEdge : source.molecule.data.incidence.Link →
    (terminalPieceB output leaf select noTwo).incidence.Edge
  /-- The two original edges read the link. -/
  reads : ∀ l ∈ a.terminalLinks, LinkReadsB output leaf l
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
      (isolatedFreeEdgeB (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅
        (terminal_unaffectedB output leaf select noTwo) (emptyEdge l)))
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
      (isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅
        (terminal_unaffectedB output leaf select noTwo) (pieceEdge l)))

/-- **A goodness link (Definition 9.4) between `E₁` and `E₂`, with `E₂` in the
maximal ov-segment of `E₂'`, reads a source link on `E₁`, `E₂'`**
(`exists_linkReadsB_of_linksEdges` and the maximal ov-segment equivalence):
the way to fill `TerminalLinkReadingB.reads` from Definition 9.4(3f). -/
theorem exists_linkReadsB_of_terminal_link (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {E₁ E₂ E₂' : (output.word.target leaf.1).incidence.Edge}
    (linked : RawIncidence.LinksEdges (goodnessContext input output.word leaf).links E₁ E₂)
    (same : (output.word.target leaf.1).incidence.SameMaximalOvSegment E₂ E₂') :
    ∃ l : source.molecule.data.incidence.Link, LinkReadsB output leaf l E₁ E₂' := by
  obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
  refine ⟨l, ?_⟩
  have back := (output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same
  rcases reads with ⟨first, second⟩ | ⟨first, second⟩
  · exact Or.inl ⟨first, (output.word.target leaf.1).incidence.sameMaximalOvSegment_trans back
      second⟩
  · exact Or.inr ⟨first, (output.word.target leaf.1).incidence.sameMaximalOvSegment_trans back
      second⟩

/-- On regular target states the terminal factor of an assignment is the
product of the majorants of its terminal links at their reading edges. -/
theorem terminalFactor_eq_of_readingB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (a : LinkAssignmentB output leaf select)
    (reading : TerminalLinkReadingB output leaf select noTwo a)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : TargetRegularB output leaf original) :
    a.terminalFactor original = ∏ l ∈ a.terminalLinks, edgeLinkMajorantB d epsilon
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
        (isolatedFreeEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo) (reading.emptyEdge l)))
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)
        (isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo) (reading.pieceEdge l))) original := by
  unfold LinkAssignmentB.terminalFactor
  exact Finset.prod_congr rfl fun l member =>
    (linkFactorB_eq_of_reads output leaf l (reading.reads l member) original regular).symm

/-- **An assignment with its terminal links replaced** by a finite set
disjoint from its node links. Its weights and node data are unchanged. -/
def assignmentWithTerminalLinksB {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {select : ℕ → Bool} (a : LinkAssignmentB output leaf select)
    (terminal : Finset source.molecule.data.incidence.Link)
    (disjoint : Disjoint a.nodeLinks terminal) : LinkAssignmentB output leaf select where
  nodeLinks := a.nodeLinks
  node := a.node
  terminalLinks := terminal
  disjoint := disjoint
  unique := a.unique
  beforeTerminal := a.beforeTerminal

theorem assignmentWithTerminalLinksB_weight {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {select : ℕ → Bool} (a : LinkAssignmentB output leaf select)
    (terminal : Finset source.molecule.data.incidence.Link)
    (disjoint : Disjoint a.nodeLinks terminal) (n : ℕ) :
    (assignmentWithTerminalLinksB a terminal disjoint).weight n = a.weight n :=
  rfl

end Reading

section ReadingTransfer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted terminal transfer of a piece event with the terminal factor
of an assignment**, given a terminal reading of its terminal links. -/
theorem weighted_terminal_piece_reading_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence))
    (measurablePiece : MeasurableSet Epiece)
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Epiece)
    (m : ℝ)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Epiece ≤
        ENNReal.ofReal m)
    (a : LinkAssignmentB output leaf select)
    (reading : TerminalLinkReadingB output leaf select noTwo a)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (weightOne : ∀ original, H original ≤ 1) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H a.terminalFactor
      (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^
          (a.terminalLinks.image reading.emptyEdge).card)) :=
  weighted_terminal_piece_link_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx CxNonnegative radiusBound small
    Epiece measurablePiece event m mass a.terminalLinks reading.emptyEdge reading.pieceEdge H
    a.terminalFactor weightOne
    (fun original regular => terminalFactor_eq_of_readingB output leaf select noTwo a reading
      original regular)

end ReadingTransfer

/-! ## The terminal ledger with terminal links -/

section Ledger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The once-gain ledger of the empty ends with terminal links.** If every
good empty end is paid by an initial-gain mark or by a terminal link
(`goodEmptyCount ≤ #onEmpty + k`), `k ≤ #ee` and `c₁ ≥ 2`, the empty-end
weight times the empty-end masses times `(2 ε^υ)^k` is at most
`(c₁ |log ε|^K₁)^#ee` times the empty-end factors
`ε^{-(d-1)·#ee} ε^{υ·#good ee}` of (9.79). -/
theorem terminal_empty_link_ledgerB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (logOne : 1 ≤ |Real.log epsilon|) (c₁ K₁ : ℝ) (two_le_c₁ : 2 ≤ c₁) (Cx Cv : ℝ)
    (exponent : emptyEndLogExponent d Cx Cv ≤ K₁) (k : ℕ)
    (kLe : k ≤ RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card + k) :
    emptyGainWeightCore output leaf * (emptyEndMass d epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
      (2 * RawIncidence.farThreshold d epsilon) ^ k) ≤
      (c₁ * |Real.log epsilon| ^ K₁) ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e := by
  rw [emptyEndFactorCore_prod output leaf positive]
  set L := |Real.log epsilon| with LDef
  set ee := RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence
    with eeDef
  set good := goodEmptyCount input output.word leaf with goodDef
  set marks := (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card with marksDef
  have positiveL : 0 < L := zero_lt_one.trans_le logOne
  have weightEq : emptyGainWeightCore output leaf = (epsilon ^ RawIncidence.upsilon d) ^ marks :=
    rfl
  have farEq : RawIncidence.farThreshold d epsilon = epsilon ^ RawIncidence.upsilon d := rfl
  have badPower : epsilon ^ (-((d : ℝ) - 1) * (ee : ℝ)) = (epsilon ^ (-((d : ℝ) - 1))) ^ ee :=
    Real.rpow_mul_natCast positive.le _ _
  have goodPower : epsilon ^ (RawIncidence.upsilon d * (good : ℝ)) =
      (epsilon ^ RawIncidence.upsilon d) ^ good :=
    Real.rpow_mul_natCast positive.le _ _
  rw [weightEq, farEq, badPower, goodPower]
  unfold emptyEndMass
  have uNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have uOne : epsilon ^ RawIncidence.upsilon d ≤ 1 :=
    Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le
  have bNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have logNonnegative : 0 ≤ L ^ emptyEndLogExponent d Cx Cv := Real.rpow_nonneg positiveL.le _
  have gains : (epsilon ^ RawIncidence.upsilon d) ^ marks * (epsilon ^ RawIncidence.upsilon d) ^ k ≤
      (epsilon ^ RawIncidence.upsilon d) ^ good := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one uNonnegative uOne paid
  have logs : 2 ^ k * (L ^ emptyEndLogExponent d Cx Cv) ^ ee ≤ (c₁ * L ^ K₁) ^ ee := by
    rw [mul_pow]
    apply mul_le_mul
    · calc (2 : ℝ) ^ k ≤ 2 ^ ee := pow_le_pow_right₀ (by norm_num) kLe
        _ ≤ c₁ ^ ee := pow_le_pow_left₀ (by norm_num) two_le_c₁ ee
    · exact pow_le_pow_left₀ logNonnegative (Real.rpow_le_rpow_of_exponent_le logOne exponent) ee
    · exact pow_nonneg logNonnegative ee
    · exact pow_nonneg (by linarith) ee
  calc (epsilon ^ RawIncidence.upsilon d) ^ marks *
        ((epsilon ^ (-((d : ℝ) - 1)) * L ^ emptyEndLogExponent d Cx Cv) ^ ee *
          (2 * epsilon ^ RawIncidence.upsilon d) ^ k)
      = (epsilon ^ (-((d : ℝ) - 1))) ^ ee *
          ((epsilon ^ RawIncidence.upsilon d) ^ marks * (epsilon ^ RawIncidence.upsilon d) ^ k) *
          (2 ^ k * (L ^ emptyEndLogExponent d Cx Cv) ^ ee) := by ring
    _ ≤ (epsilon ^ (-((d : ℝ) - 1))) ^ ee * (epsilon ^ RawIncidence.upsilon d) ^ good *
          (c₁ * L ^ K₁) ^ ee :=
        mul_le_mul (mul_le_mul_of_nonneg_left gains (pow_nonneg bNonnegative ee)) logs
          (mul_nonneg (pow_nonneg (by norm_num) k) (pow_nonneg logNonnegative ee))
          (mul_nonneg (pow_nonneg bNonnegative ee) (pow_nonneg uNonnegative good))
    _ = (c₁ * L ^ K₁) ^ ee *
          ((epsilon ^ (-((d : ℝ) - 1))) ^ ee * (epsilon ^ RawIncidence.upsilon d) ^ good) := by
        ring

private theorem ofReal_terminal_link_le {wN We m X fN P a : ℝ} (n : ℕ) (hwN : 0 ≤ wN)
    (hWe : 0 ≤ We) (hm : 0 ≤ m) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (block : wN * m ≤ a * fN) (empty : We * X ≤ a ^ n * P) :
    ENNReal.ofReal (wN * We) * ENNReal.ofReal (m * X) ≤
      ENNReal.ofReal (a ^ (1 + n)) * ENNReal.ofReal (fN * P) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hwN hWe), ← ENNReal.ofReal_mul (pow_nonneg ha _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    wN * We * (m * X) = (wN * m) * (We * X) := by ring
    _ ≤ (a * fN) * (a ^ n * P) :=
      mul_le_mul block empty (mul_nonneg hWe hX) ((mul_nonneg hwN hm).trans block)
    _ = a ^ (1 + n) * (fN * P) := by ring

/-- **The terminal bound with terminal links.** A terminal cost
`m · emptyEndMass ^ #ee · (2 ε^υ)^k` satisfies `TerminalBoundB` when the block
inequality `w_N · m ≤ c₁ |log ε|^K₁ · f_N` holds at the terminal index,
`k ≤ #ee`, `c₁ ≥ 2`, and every good empty end is paid by an initial-gain mark
or one of the `k` linked empty ends. -/
theorem terminal_bound_of_block_linkB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (logOne : 1 ≤ |Real.log epsilon|) (c₁ K₁ : ℝ) (two_le_c₁ : 2 ≤ c₁) (Cx Cv : ℝ)
    (exponent : emptyEndLogExponent d Cx Cv ≤ K₁) (k : ℕ)
    (kLe : k ≤ RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card + k)
    (m : ℝ) (mNonnegative : 0 ≤ m)
    (block : prefixGainWeightB output leaf select (terminalIndexB output leaf select) * m ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select)) :
    TerminalBoundB output leaf select c₁ K₁ (ENNReal.ofReal (m * emptyEndMass d epsilon Cx Cv ^
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d epsilon) ^ k)) := by
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon := (farThreshold_pos positive).le
  rw [mul_assoc m]
  exact ofReal_terminal_link_le _ (prefixGainWeightB_nonneg output leaf select positive _)
    (emptyGainWeightCore_nonneg output leaf positive) mNonnegative
    (mul_nonneg (pow_nonneg (emptyEndMass_nonneg d positive Cx Cv) _)
      (pow_nonneg (mul_nonneg zero_le_two farNonnegative) _))
    (mul_nonneg (by linarith) (Real.rpow_nonneg (zero_le_one.trans logOne) _)) block
    (terminal_empty_link_ledgerB output leaf positive small logOne c₁ K₁ two_le_c₁ Cx Cv exponent
      k kLe paid)

end Ledger

/-! ## The piece event of a terminal certificate, and the dispatch -/

section Certificate

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The piece event of a terminal certificate.** Below the terminal
threshold, a terminal certificate gives one mass `m ≥ 0` with the block
inequality `w_N · m ≤ c₁ |log ε|^K₁ · f_N` (every `c₁ ≥ 1`,
`K₁ ≥ max 0 terminalLogExponent`), and at every lattice label a measurable
piece event of normalized mass at most `m` (the box, (9.16) pair or (9.49)
event of the terminal piece, or the empty event of a piece without edges)
that carries the piece reading on the support of the terminal lift at every
choice, orientation, schedule and angle. These are the data that the four
cases of `exists_weighted_terminal_transfer_and_boundB` pass to the piece
transfer, extracted once. -/
theorem exists_terminal_piece_eventB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (certificate : TerminalBlockCertificateB output leaf select noTwo) :
    ∃ m : ℝ, 0 ≤ m ∧
      (∀ c₁ K₁ : ℝ, 1 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        prefixGainWeightB output leaf select (terminalIndexB output leaf select) * m ≤
          (c₁ * |Real.log p.epsilon| ^ K₁) *
            prefixBlockFactorB output leaf select (terminalIndexB output leaf select)) ∧
      ∀ alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        ∃ Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
            (terminalPieceB output leaf select noTwo).incidence),
          MeasurableSet Epiece ∧
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
            actualSource (terminalPieceB output leaf select noTwo)
              (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Epiece ≤
              ENNReal.ofReal m ∧
          ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) scalar parent,
            actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices
                orientations schedule theta beta Bq q ell before highest alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
                scalar parent ≠ 0 →
              ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Epiece := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have pairThresholdLe : goodFourThreshold d input.tau ≤ terminalThreshold d input.tau :=
    le_max_left _ _
  have fortyFourThresholdLe : goodFortyFourThreshold d input.tau ≤
      terminalThreshold d input.tau :=
    (le_max_left _ _).trans (le_max_right _ _)
  have smallOf : ∀ {threshold : ℝ}, threshold ≤ terminalThreshold d input.tau →
      p.epsilon ≤ Real.exp (-threshold) := fun le =>
    small.trans (Real.exp_le_exp.mpr (neg_le_neg le))
  have farNonnegative : 0 ≤ p.epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have badNonnegative : 0 ≤ p.epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have logNonnegative : ∀ K : ℝ, 0 ≤ |Real.log p.epsilon| ^ K := fun K =>
    Real.rpow_nonneg (abs_nonneg _) K
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  cases certificate with
  | box X lookup four paid one =>
      refine ⟨_, mul_nonneg badNonnegative (logNonnegative _),
        fun c₁ K₁ one_le_c₁ _ exponent => terminal_box_blockB output leaf select lookup four paid
          positive epsilonOne logOne c₁ K₁ one_le_c₁ Cx Cv
          (((le_max_left _ _).trans (le_max_left _ _)).trans exponent), fun alpha => ?_⟩
      have pieceOne : (terminalPieceB output leaf select noTwo).incidence.atomCount = 1 :=
        (terminalPieceB_atomCount output leaf select noTwo).trans one
      have bound := isolated_four_kernel_box_mass_le (terminalPieceB output leaf select noTwo)
        pieceWf (by omega) (canonicalSchedule pieceWf)
        (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
          unaffected)
        (canonicalFamily pieceWf) pieceOne (fixed_output_single_bottom_shapeB _ _ ∅ _ _ pieceOne)
        (terminalPieceB output leaf select noTwo).layers input.tau positive
        (smallOf ((fourThreshold_le_goodFourThreshold d input.tau).trans pairThresholdLe)) Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
          unaffected) (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at bound
      exact ⟨_, measurableSet_boxEvent _ _ _ _ _ _, bound,
        fun choices orientations schedule theta =>
          covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
            unaffected Cx radiusBound⟩
  | pair X lookup four shape i j hij hlegal pairNear =>
      refine ⟨_, mul_nonneg (mul_nonneg farNonnegative badNonnegative) (logNonnegative _),
        fun c₁ K₁ one_le_c₁ _ exponent => terminal_pair_blockB output leaf select lookup four
          positive epsilonOne logOne c₁ K₁ one_le_c₁ Cx Cv
          (((le_max_right _ _).trans (le_max_left _ _)).trans exponent), fun alpha => ?_⟩
      have bound := isolated_good_four_kernel_event_mass_le (terminalPieceB output leaf select noTwo)
        pieceWf hd shape.schedule
        (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
          unaffected)
        shape.presentations shape.one
        (fixed_output_single_bottom_shapeB _ _ ∅ shape.schedule shape.presentations shape.one) i j
        hij hlegal (terminalPieceB output leaf select noTwo).layers input.tau positive
        (smallOf pairThresholdLe) Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select)
          ∅ unaffected) 0 (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at bound
      exact ⟨_, measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _, bound,
        fun choices orientations schedule theta scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected Cx radiusBound scalar parent nonzero,
            covered_speed_gaussian_actual_prefix_piece_four_pair_nearB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
                ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv
                  (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                    unaffected (shape.slot i) (shape.slot j) pairNear 0 scalar parent nonzero⟩⟩
  | noAtom empty =>
      obtain ⟨blockOne, weightOne⟩ := terminal_noAtom_ledger output leaf select empty
      refine ⟨1, zero_le_one, fun c₁ K₁ one_le_c₁ K₁Nonnegative _ => ?_, fun alpha => ?_⟩
      · rw [blockOne, weightOne, one_mul, mul_one]
        exact one_le_mul_of_one_le_of_one_le one_le_c₁ (Real.one_le_rpow logOne K₁Nonnegative)
      · have pieceZero : (terminalPieceB output leaf select noTwo).incidence.atomCount = 0 :=
          (terminalPieceB_atomCount output leaf select noTwo).trans
            (terminal_noAtom_atomCount output leaf select noTwo empty)
        haveI : IsEmpty (terminalPieceB output leaf select noTwo).incidence.Atom :=
          Fintype.card_eq_zero_iff.mp (by rw [Identity.card]; exact pieceZero)
        haveI noEdge : IsEmpty (terminalPieceB output leaf select noTwo).incidence.Edge :=
          ⟨fun edge => fixed_output_no_emptyB (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ edge
              (emptyEnd_of_isEmpty_atom (terminalPieceB output leaf select noTwo) pieceWf edge)⟩
        have edgeZero : (terminalPieceB output leaf select noTwo).incidence.edgeCount = 0 := by
          simpa only [Identity.card] using
            (Fintype.card_eq_zero (α := (terminalPieceB output leaf select noTwo).incidence.Edge))
        have mass := normalized_actualSource_emptyBox_of_isEmpty_atom
          (terminalPieceB output leaf select noTwo) pieceWf d (by omega) positive
          (fun _ => 0) 0 0
        rw [edgeZero, pow_zero] at mass
        exact ⟨emptyBoxEvent (fun _ => 0) 0 0, measurableSet_emptyBoxEvent _ _ _,
          by rw [mass, ENNReal.ofReal_one], fun _ _ _ _ _ _ _ edge => isEmptyElim edge⟩
  | fortyFour X lookup ff shape positionsNear velocitiesNear =>
      refine ⟨_, mul_nonneg farNonnegative (logNonnegative _),
        fun c₁ K₁ one_le_c₁ _ exponent => terminal_fortyFour_blockB output leaf select lookup ff
          positive epsilonOne logOne c₁ K₁ one_le_c₁ Cx Cv
          (((le_max_left _ _).trans (le_max_right _ _)).trans exponent), fun alpha => ?_⟩
      have bound := isolated_good_fortyFour_kernel_event_mass_le hd
        (terminalPieceB output leaf select noTwo) pieceWf
        shape.pieceShape shape.F shape.G shape.different shape.wholePair
        shape.first shape.last shape.firstOwner shape.lastOwner
        shape.firstFree shape.lastFree shape.firstRegular shape.lastRegular
        shape.after shape.bond shape.bondForm shape.single input.tau
        positive (smallOf fortyFourThresholdLe) Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select)
          ∅ unaffected) (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at bound
      exact ⟨_, measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _, bound,
        fun choices orientations schedule theta scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected Cx radiusBound scalar parent nonzero,
            covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
                ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv
                  (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                    unaffected _ _ positionsNear velocitiesNear scalar parent nonzero⟩⟩

/-- **The weighted terminal of the fold with terminal links, and its (9.78)
bound.** For a leaf with a terminal certificate and a link assignment whose
terminal links are read on empty ends of `R_N` and terminal-piece edges,
below the terminal threshold: one cost `t` (the same at every lattice label,
choice, orientation, schedule and angle) with the weighted terminal transfer
of every weight `H ≤ 1` and the assignment's terminal factor, satisfying
`TerminalBoundB` for every `c₁ ≥ 2` and `K₁ ≥ max 0 terminalLogExponent`,
provided every good empty end is paid by an initial-gain mark or a terminal
link (`goodEmptyCount ≤ #onEmpty + #(linked empty ends)`). This discharges
the premise `linkedEmptyPaid` of `exists_weighted_terminal_transfer_and_boundB`
for the empty ends linked to the terminal piece. -/
theorem exists_weighted_terminal_link_transfer_and_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ) (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (certificate : TerminalBlockCertificateB output leaf select noTwo)
    (a : LinkAssignmentB output leaf select)
    (reading : TerminalLinkReadingB output leaf select noTwo a)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (a.terminalLinks.image reading.emptyEdge).card) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
          ℝ≥0∞), (∀ original, H original ≤ 1) →
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv H
          a.terminalFactor t) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))))
  have kLe : (a.terminalLinks.image reading.emptyEdge).card ≤
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    calc (a.terminalLinks.image reading.emptyEdge).card ≤
          Fintype.card (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge :=
          Finset.card_le_univ _
      _ = (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.edgeCount :=
          Identity.card
      _ = RawIncidence.GoodnessContext.emptyEndCount
            (terminalRemainderB output leaf select noTwo).data.incidence :=
          empty_selection_free_edgeCount _ _
      _ = _ := prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select)
  obtain ⟨m, mNonnegative, block, events⟩ := exists_terminal_piece_eventB p hd two f0 finite
    output leaf select noTwo tau_same beta betaPositive q ell before highest T horizon Bq
    BqNonnegative solutionBound Cv Cx radiusBound small certificate
  refine ⟨ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^
          (a.terminalLinks.image reading.emptyEdge).card),
    fun alpha choices orientations schedule theta H weightOne => ?_,
    fun c₁ K₁ two_le_c₁ K₁Nonnegative exponent => ?_⟩
  · obtain ⟨Epiece, measurablePiece, mass, event⟩ := events alpha
    exact weighted_terminal_piece_reading_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx CxNonnegative
      radiusBound emptySmall Epiece measurablePiece (event choices orientations schedule theta) m
      mass a reading H weightOne
  · exact terminal_bound_of_block_linkB output leaf select positive epsilonOne logOne c₁ K₁
      two_le_c₁ Cx Cv (((le_max_right _ _).trans (le_max_right _ _)).trans exponent) _ kLe paid m
      mNonnegative (block c₁ K₁ (by linarith) K₁Nonnegative exponent)

end Certificate

end

end Boltzmann.Estimates.Section92ActualLinkTerminalLinksB
