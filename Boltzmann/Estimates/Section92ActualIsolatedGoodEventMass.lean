module

public import Boltzmann.Estimates.ActualFullCompositeWeakEventGain
public import Boltzmann.Estimates.ActualFullOriginalSupportLogBound
public import Boltzmann.Estimates.Prop1217ActualWholePairStrongCloseGain
public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.StrongDegeneracy

/-!
# Isolated good `{4}` and good `{44}` event masses on the canonical kernel

Locked arXiv:2408.07818v3: Definition 9.4(3d),(3e) and Remark 9.5(1),
printed pp. 83--84; Proposition 9.1(3), (9.6)--(9.7), Proposition 9.2(2)--(4),
(9.16)--(9.20), and Proposition 9.3(3), (9.24)--(9.25), printed pp. 75--83;
the per-molecule bound (9.78), printed p. 89; the initial-link factor (3.9),
printed p. 33.

This module gives the (9.78) per-step event-mass bounds of the ISOLATED
co-spine leaf (`KeptStep.isolated`) whose component is good, in the form of
the pilot for the isolated bad `{4}` node (adapted from GAIN's
`Section92ActualIsolatedFourEventMass`, worktree `boltzmann-gain-t1-r2`,
commit f6c511671): the normalized mass of an explicit measurable event under
the piece's OWN canonical kernel `isolatedKernel` (the constant
`actualSource` of the piece), pointwise at every boundary value,
`ofReal(epsilon factor) * kernel boundary E <= factor * C * |log epsilon|^K`.
The events live on the piece's own all-edge variables (the variables of
Definition 9.4) and use Definition 9.4's own thresholds `nearThreshold`
(`epsilon^(1-upsilon)`) and `farThreshold` (`epsilon^upsilon`).

* Good `{4}` (Definition 9.4(3e), Proposition 9.2(2)): `goodFourEvent` is the
  phase box and strict time domain of the bad pilot intersected with the
  three alternatives of (9.16)/(9.50): position pair, external position,
  velocity pair, for a legal original slot pair. The mass is
  `epsilon^upsilon * epsilon^(-(d-1)) * |log epsilon|^K` (coefficient one),
  the factor of a `{4}` that is both good and bad (Remark 9.5(1),
  `Section92ActualWordComponentFactor.componentFactor`). This covers the
  (3e) branches `|x_e - x_e'|`, `|x_ei - x_ej|`, `|v_ei - v_ej|`.
* The (3e) initial-link branches `(e, e')`, `(ei, ej) ∈ L` gain through the
  factor (3.9), which is at most `1_{near} + epsilon^upsilon`
  (`initialLinkDistanceFactor_le_near_add_far`); the matching weighted mass
  `mass(goodFourEvent) + epsilon^upsilon * mass(box)` is bounded by the same
  factor. The corrected initial-gain branch (`InitialGainGoodness`,
  `HasGainAt`) gains a constant `epsilon^upsilon` weight; its weighted box
  mass is bounded by the same factor.
* Good `{44}` (Definition 9.4(3d), Proposition 9.3(3)): `goodFortyFourEvent`
  is the box and time domain intersected with the two (9.49) conditions. The
  mass is `epsilon^upsilon * |log epsilon|^K` times the explicit normalized
  box mass of the piece's empty spectator components, which is one when the
  piece has a single component. No clock-gap condition is used: the
  existing whole-pair strong-close backend needs only (9.49).

The analytic content is the reuse of the public full one-atom estimates
`ActualFullCompositeWeakEventGain` and `ActualFullOriginalSupportLogBound`
and of the whole-pair `{44}` estimate `ActualWholePairStrongCloseGain`,
applied to the measurable indicator of the event. The full-real measure is
carried to the canonical source by the chart identity
`definition73FullRegularAssociatedMeasure_map_allEdge`; the canonical
schedule and presentation family are replaced by any other ones by the
choice-independence law `definition73ScheduledRegularJointMeasure_eq_of_choices`.
Every constant and threshold depends only on `d`, `tau` and the box
exponents, and is fixed before `epsilon`.

## Nonclaims

No support statement `W <= b * 1_E` for the fold integrand (the G5 reading of
the corrected-goodness certificate) is proved here: the structural shape
premises (fullness, one atom and its bottom carriers for `{4}`; the
whole-`{44}` pair ports, their regularity after fixing, the raw `{33A}`
after-fixing reading and the bond for `{44}`) are explicit hypotheses on the
piece, as in the pilot, and are not derived from `IsGoodFour` or
`IsGoodFortyFour`. In particular the `{44}` regularity after fixing is not a
clause of Definition 9.4(3d). The reading of Definition 9.4 ports as legal
original slot indices, and of the initial-link factor of the fold integrand,
are not done here. The `recoveredStepKernel` wrapper of `KeptStep.isolated`
is not restated. No `NoThirtyThreeB`, `{33A}`, empty-end or kept-`{3}` bound,
whole (9.78) rate or Proposition 9.7 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualIsolatedGoodEventMass

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine MixedFixedRootComposition RawIncidence.Definition73AtomLinearization
open ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The paper exponent and Definition 9.4's thresholds -/

/-- `nearThreshold` of Definition 9.4 is `epsilon^(1 - upsilon)`. -/
theorem nearThreshold_eq (d : ℕ) (epsilon : ℝ) :
    RawIncidence.nearThreshold d epsilon = epsilon ^ (1 - RawIncidence.upsilon d) := rfl

/-- `farThreshold` of Definition 9.4 is `epsilon^upsilon`. -/
theorem farThreshold_eq (d : ℕ) (epsilon : ℝ) :
    RawIncidence.farThreshold d epsilon = epsilon ^ RawIncidence.upsilon d := rfl

/-- The paper exponent `upsilon = 3^(-d-1)` lies in `(0, 1/(4d))`. -/
theorem upsilon_range {d : ℕ} (hd : 1 ≤ d) :
    0 < RawIncidence.upsilon d ∧ RawIncidence.upsilon d < 1 / (4 * (d : ℝ)) := by
  have naturalLower : ∀ n : ℕ, 1 ≤ n → 4 * n < 3 ^ (n + 1) := by
    intro n lower
    induction n, lower using Nat.le_induction with
    | base => norm_num
    | succ n lower ih =>
      rw [pow_succ]
      omega
  have powerLower : 4 * (d : ℝ) < (3 : ℝ) ^ (d + 1) := by
    exact_mod_cast naturalLower d hd
  have dimension : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 4 * (d : ℝ) := by linarith
  refine ⟨RawIncidence.upsilon_pos d, ?_⟩
  rw [RawIncidence.upsilon_eq]
  simpa only [one_div] using one_div_lt_one_div_of_lt denominatorPositive powerLower

/-- In particular `upsilon < 1/2`, as the full one-atom gains require. -/
theorem upsilon_lt_half {d : ℕ} (hd : 1 ≤ d) : RawIncidence.upsilon d < 1 / 2 := by
  have range := (upsilon_range hd).2
  have dimension : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have comparison : 1 / (4 * (d : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The literal inverse epsilon power of the full one-atom estimates is the
real power `epsilon^(-(d-1))` of the factor convention. -/
theorem inv_pow_eq_rpow_neg {epsilon : ℝ} (he : 0 < epsilon) (hd : 1 ≤ d) :
    (epsilon ^ (d - 1))⁻¹ = epsilon ^ (-((d : ℝ) - 1)) := by
  rw [← Real.rpow_natCast epsilon (d - 1), ← Real.rpow_neg_one, ← Real.rpow_mul he.le]
  congr 1
  rw [Nat.cast_sub hd, Nat.cast_one]
  ring

/-! ## Events on the piece's own all-edge variables -/

/-- The phase box and strict real time domain (7.5) of the bad-`{4}` pilot,
on the piece's own all-edge variables. -/
def boxEvent {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
    ∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv}

/-- The three alternatives of (9.16)/(9.50) with Definition 9.4's thresholds:
position pair, external position (`xStar` is the fixed variable of an
earlier component), velocity pair. -/
def fourNearEvent {M : RawIncidence} (epsilon : ℝ) (a b : M.Edge) (xStar : Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | dist (state.1 a).1 (state.1 b).1 ≤ RawIncidence.nearThreshold d epsilon ∨
    dist (state.1 a).1 xStar ≤ RawIncidence.nearThreshold d epsilon ∨
    dist (state.1 a).2 (state.1 b).2 ≤ RawIncidence.farThreshold d epsilon}

/-- The good-`{4}` event: box, time domain and one (9.16) alternative. -/
def goodFourEvent {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d) (a b : M.Edge) (xStar : Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  boxEvent layers tau epsilon Cx Cv centers ∩ fourNearEvent epsilon a b xStar

/-- The two conditions (9.49) of a good `{44}` with Definition 9.4's
threshold `epsilon^(1-upsilon)` for both. -/
def fortyFourNearEvent {M : RawIncidence} (epsilon : ℝ) (a b : M.Edge) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | dist (state.1 a).1 (state.1 b).1 ≤ RawIncidence.nearThreshold d epsilon ∧
    dist (state.1 a).2 (state.1 b).2 ≤ RawIncidence.nearThreshold d epsilon}

/-- The good-`{44}` event: box, time domain and both (9.49) conditions. -/
def goodFortyFourEvent {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d) (a b : M.Edge) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  boxEvent layers tau epsilon Cx Cv centers ∩ fortyFourNearEvent epsilon a b

theorem measurableSet_boxEvent {M : RawIncidence} (layers : LayerData M)
    (tau : PositiveLayerWidth) (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d) :
    MeasurableSet (boxEvent layers tau epsilon Cx Cv centers) := by
  refine MeasurableSet.inter
    ((measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd) ?_
  show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M | ∀ edge : M.Edge,
    ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv}
  rw [← Set.iInter_ofPred]
  refine MeasurableSet.iInter fun edge => ?_
  refine MeasurableSet.inter ?_ ?_
  · show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx}
    exact measurableSet_le (by fun_prop) measurable_const
  · show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv}
    exact measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_fourNearEvent {M : RawIncidence} (epsilon : ℝ) (a b : M.Edge)
    (xStar : Position d) : MeasurableSet (fourNearEvent epsilon a b xStar) := by
  show MeasurableSet
    ({state : Definition73AllEdgeRealAssociatedVariables d M |
        dist (state.1 a).1 (state.1 b).1 ≤ RawIncidence.nearThreshold d epsilon} ∪
      ({state : Definition73AllEdgeRealAssociatedVariables d M |
          dist (state.1 a).1 xStar ≤ RawIncidence.nearThreshold d epsilon} ∪
        {state : Definition73AllEdgeRealAssociatedVariables d M |
          dist (state.1 a).2 (state.1 b).2 ≤ RawIncidence.farThreshold d epsilon}))
  exact (measurableSet_le (by fun_prop) measurable_const).union
    ((measurableSet_le (by fun_prop) measurable_const).union
      (measurableSet_le (by fun_prop) measurable_const))

theorem measurableSet_goodFourEvent {M : RawIncidence} (layers : LayerData M)
    (tau : PositiveLayerWidth) (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d)
    (a b : M.Edge) (xStar : Position d) :
    MeasurableSet (goodFourEvent layers tau epsilon Cx Cv centers a b xStar) :=
  (measurableSet_boxEvent layers tau epsilon Cx Cv centers).inter
    (measurableSet_fourNearEvent epsilon a b xStar)

theorem measurableSet_fortyFourNearEvent {M : RawIncidence} (epsilon : ℝ) (a b : M.Edge) :
    MeasurableSet (fortyFourNearEvent (d := d) epsilon a b) := by
  show MeasurableSet
    ({state : Definition73AllEdgeRealAssociatedVariables d M |
        dist (state.1 a).1 (state.1 b).1 ≤ RawIncidence.nearThreshold d epsilon} ∩
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        dist (state.1 a).2 (state.1 b).2 ≤ RawIncidence.nearThreshold d epsilon})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem measurableSet_goodFortyFourEvent {M : RawIncidence} (layers : LayerData M)
    (tau : PositiveLayerWidth) (epsilon Cx Cv : ℝ) (centers : M.Edge → Position d)
    (a b : M.Edge) :
    MeasurableSet (goodFortyFourEvent layers tau epsilon Cx Cv centers a b) :=
  (measurableSet_boxEvent layers tau epsilon Cx Cv centers).inter
    (measurableSet_fortyFourNearEvent epsilon a b)

/-! ## The canonical isolated kernel and the full-real chart -/

/-- The four original slot edges of the single atom, in the order of the
full one-atom gain family: bottom slots `0, 1`, then top slots `0, 1`. -/
def slotEdge {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (i : Fin 4) : M.Edge :=
  Fin.append (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
    (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot i

/-- Every slot has a legal partner: distinct, and not an O-serial pair. -/
theorem exists_legal_partner (i : Fin 4) :
    ∃ j : Fin 4, i ≠ j ∧ ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3} := by
  fin_cases i
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨0, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨0, by decide, by decide, by decide⟩

/-- The full-real chart reads each original edge at its star-edge copy. -/
theorem chart_phase {M : RawIncidence} (hfull : M.IsFull)
    (input : Definition73RealAssociatedVariables d M) (edge : M.Edge) :
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull) input).1 edge =
      input.1 ((definition73FullStarEdgeEquiv hfull).symm edge) :=
  definition73FullStarPhaseMeasurableEquiv_apply hfull d input.1
    ((definition73FullStarEdgeEquiv hfull).symm edge)

/-- The full-real chart keeps the real atom times. -/
theorem chart_time {M : RawIncidence} (hfull : M.IsFull)
    (input : Definition73RealAssociatedVariables d M) :
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull) input).2 =
      input.2 := rfl

/-- At every boundary value the canonical isolated kernel is the piece's
scheduled regular joint measure for ANY schedule and presentation family. -/
theorem isolatedKernel_apply (data : MoleculeData) (wf : data.WellFormed) (epsilon : ℝ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    isolatedKernel data wf d epsilon boundary =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  rw [isolatedKernel, Kernel.const_apply, actualSource]
  exact (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_eq_of_choices schedule
    wf.linePathWellFormed (canonicalFamily wf) presentations epsilon

/-- For a full piece, the kernel mass of a measurable all-edge event is the
full-real associated mass of its chart preimage. -/
theorem isolatedKernel_apply_of_full (data : MoleculeData) (wf : data.WellFormed)
    (epsilon : ℝ) (schedule : data.incidence.Definition73AtomLinearization)
    (hfull : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence)
    {S : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)}
    (hS : MeasurableSet S) :
    isolatedKernel data wf d epsilon boundary S =
      schedule.definition73FullRegularAssociatedMeasure hfull wf.linePathWellFormed presentations
        epsilon ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull) ⁻¹' S) := by
  rw [isolatedKernel_apply data wf epsilon schedule presentations boundary,
    ← definition73FullRegularAssociatedMeasure_map_allEdge schedule hfull wf.linePathWellFormed
      presentations epsilon,
    Measure.map_apply (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable
      hS]

/-- A signed coefficient bound for the integral of the indicator of a
measurable set, with integrability, is a normalized-mass bound. -/
theorem ofReal_mul_measure_le_of_indicator_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {c R : ℝ} (hc : 0 ≤ c)
    (integrable : Integrable (S.indicator (1 : α → ℝ)) μ)
    (bound : |c * ∫ x, S.indicator (1 : α → ℝ) x ∂μ| ≤ R) :
    ENNReal.ofReal c * μ S ≤ ENNReal.ofReal R := by
  have finite : μ S ≠ ⊤ := by
    have on : IntegrableOn (fun _ => (1 : ℝ)) S μ := (integrable_indicator_iff hS).mp integrable
    rcases (integrableOn_const_iff).mp on with zero | lt
    · simp at zero
    · exact lt.ne
  rw [integral_indicator_one hS] at bound
  have nonnegative : 0 ≤ c * μ.real S := mul_nonneg hc measureReal_nonneg
  rw [abs_of_nonneg nonnegative] at bound
  calc ENNReal.ofReal c * μ S = ENNReal.ofReal (c * μ.real S) := by
        rw [ENNReal.ofReal_mul hc, Measure.real, ENNReal.ofReal_toReal finite]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal bound

private theorem abs_indicator_one_le {α : Type*} (S : Set α) (x : α) :
    |S.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases member : x ∈ S
  · simp [Set.indicator_of_mem member]
  · simp [Set.indicator_of_notMem member]

private theorem mem_of_indicator_one_ne_zero {α : Type*} {S : Set α} {x : α}
    (nonzero : S.indicator (1 : α → ℝ) x ≠ 0) : x ∈ S := by
  by_contra absent
  exact nonzero (Set.indicator_of_notMem absent 1)

/-! ## The bad `{4}` box, re-proved on the all-edge variables -/

/-- The real logarithmic exponent of the full one-atom box bound. -/
def fourLogExponent (d : ℕ) (Cx Cv : ℝ) : ℝ :=
  (d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1

/-- The threshold of the full one-atom box bound, fixed by `d` and `tau`. -/
def fourThreshold (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  max 1 (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3)

/-- The bad-`{4}` pilot on the piece's own all-edge variables, for any
schedule and presentation family: the box mass is at most
`epsilon^(-(d-1)) * |log epsilon|^K`. -/
theorem isolated_four_kernel_box_mass_le (data : MoleculeData) (wf : data.WellFormed)
    (hd : 0 < d) (schedule : data.incidence.Definition73AtomLinearization)
    (hfull : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : data.incidence.Edge, data.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ Real.exp (-(fourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers) ≤
      ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log epsilon| ^ fourLogExponent d Cx Cv) := by
  have hS := measurableSet_boxEvent layers tau epsilon Cx Cv centers
  rw [isolatedKernel_apply_of_full data wf epsilon schedule hfull presentations boundary hS]
  have hS' : MeasurableSet
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull) ⁻¹'
        boxEvent layers tau epsilon Cx Cv centers) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable hS
  obtain ⟨integrable, bound⟩ :=
    ActualFullOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log
      hd schedule wf.linePathWellFormed hfull presentations one bottom_shape layers tau he hsmall
      Cx Cv centers _ (measurable_const.indicator hS') 1 zero_le_one
      (abs_indicator_one_le _) (by
        intro input nonzero
        obtain ⟨times, boxes⟩ := mem_of_indicator_one_ne_zero nonzero
        refine ⟨times, fun edge => ?_⟩
        have box := boxes edge
        rw [chart_phase hfull input edge] at box
        exact box)
  refine (ofReal_mul_measure_le_of_indicator_integral hS' (zpow_nonneg he.le _) integrable
    bound).trans (le_of_eq ?_)
  congr 1
  rw [inv_pow_eq_rpow_neg he hd, mul_one]
  rfl

/-! ## The good `{4}` -/

/-- The threshold of the three-way (9.16) gain, fixed by `d` and `tau`. -/
def goodFourThreshold (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
    ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
  let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
  let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
  max 3 (max Kv (max Kp Ke))

/-- The real logarithmic exponent of the three-way (9.16) gain. -/
def goodFourLogExponent (d : ℕ) (Cx Cv : ℝ) : ℝ :=
  max (max ((d : ℝ) * (Cx + Cv))
      (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1)
    (max ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2)
      ((2 * (d : ℝ) + 1) * Cv + 1)) + 1

/-- The three-way threshold dominates the box threshold. -/
theorem fourThreshold_le_goodFourThreshold (d : ℕ) (tau : PositiveLayerWidth) :
    fourThreshold d tau ≤ goodFourThreshold d tau := by
  unfold fourThreshold goodFourThreshold
  dsimp only
  refine max_le ((by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _)) ?_
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Good `{4}` (Definition 9.4(3e), Proposition 9.2(2)).** For a legal
original slot pair `(i, j)` and any external center, the normalized kernel
mass of the good-`{4}` event is at most
`epsilon^upsilon * epsilon^(-(d-1)) * |log epsilon|^K`, the factor of a
`{4}` that is good and bad, with coefficient one. -/
theorem isolated_good_four_kernel_event_mass_le (data : MoleculeData) (wf : data.WellFormed)
    (hd2 : 2 ≤ d) (schedule : data.incidence.Definition73AtomLinearization)
    (hfull : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : data.incidence.Edge, data.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : data.incidence.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ Real.exp (-(goodFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d) (xStar : Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary
          (goodFourEvent layers tau epsilon Cx Cv centers (slotEdge schedule presentations one i)
            (slotEdge schedule presentations one j) xStar) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log epsilon| ^ goodFourLogExponent d Cx Cv) := by
  have hS := measurableSet_goodFourEvent layers tau epsilon Cx Cv centers
    (slotEdge schedule presentations one i) (slotEdge schedule presentations one j) xStar
  rw [isolatedKernel_apply_of_full data wf epsilon schedule hfull presentations boundary hS]
  have hS' : MeasurableSet
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull) ⁻¹'
        goodFourEvent layers tau epsilon Cx Cv centers (slotEdge schedule presentations one i)
          (slotEdge schedule presentations one j) xStar) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable hS
  have hd1 : 1 ≤ d := by omega
  have composite :=
    ActualFullCompositeWeakEventGain.integrable_and_abs_associatedIntegral_le_composite_weak_event_log
      hd2 schedule wf.linePathWellFormed hfull presentations one bottom_shape i j hij hlegal
      layers tau he hsmall (RawIncidence.upsilon d)
      ⟨RawIncidence.upsilon_pos d, upsilon_lt_half hd1⟩ Cx Cv centers xStar _
      (measurable_const.indicator hS') 1 zero_le_one (abs_indicator_one_le _) (by
        intro _presentation _edge input nonzero
        obtain ⟨⟨times, boxes⟩, near⟩ := mem_of_indicator_one_ne_zero nonzero
        refine ⟨times, fun edge => ?_, ?_⟩
        · have box := boxes edge
          rw [chart_phase hfull input edge] at box
          exact box
        · rcases near with near | near | near
          · left
            rw [dist_eq_norm, chart_phase hfull input, chart_phase hfull input,
              nearThreshold_eq] at near
            exact near
          · right; left
            rw [dist_eq_norm, chart_phase hfull input, nearThreshold_eq] at near
            exact near
          · right; right
            rw [dist_eq_norm, chart_phase hfull input, chart_phase hfull input,
              farThreshold_eq] at near
            exact near)
  obtain ⟨integrable, bound⟩ := composite
  refine (ofReal_mul_measure_le_of_indicator_integral hS' (zpow_nonneg he.le _) integrable
    bound).trans (le_of_eq ?_)
  congr 1
  rw [inv_pow_eq_rpow_neg he hd1, mul_one]
  unfold goodFourLogExponent
  ring

/-! ## Weighted good `{4}` branches: initial links and initial gain -/

/-- The initial-link factor (3.9) is at most the indicator of Definition
9.4's near event plus `epsilon^upsilon`, at every boundary convention. -/
theorem initialLinkDistanceFactor_le_near_add_far (convention : InitialLinkBoundaryConvention)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (separation : ℝ) :
    initialLinkDistanceFactor convention d epsilon separation ≤
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
        RawIncidence.farThreshold d epsilon := by
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon :=
    (initialLinkFarFactor_pos he).le
  have epsilonNear : epsilon ≤ RawIncidence.nearThreshold d epsilon := by
    rw [nearThreshold_eq]
    calc epsilon = epsilon ^ (1 : ℝ) := (Real.rpow_one epsilon).symm
      _ ≤ epsilon ^ (1 - RawIncidence.upsilon d) :=
        Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith [RawIncidence.upsilon_pos d])
  have indicatorNonnegative :
      0 ≤ (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ) separation :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) separation
  have nearValue (close : separation ≤ epsilon) :
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ) separation = 1 :=
    Set.indicator_of_mem (show separation ∈ Set.Iic (RawIncidence.nearThreshold d epsilon) from
      close.trans epsilonNear) 1
  unfold initialLinkDistanceFactor
  split_ifs with below above
  · rw [nearValue below.le]
    linarith
  · exact le_add_of_nonneg_left indicatorNonnegative
  · have equal : separation = epsilon := le_antisymm (not_lt.mp above) (not_lt.mp below)
    cases convention
    · rw [nearValue equal.le]
      dsimp only
      linarith
    · exact le_add_of_nonneg_left indicatorNonnegative

/-- **Initial-link branches of (3e).** The weighted mass
`mass(goodFourEvent) + epsilon^upsilon * mass(box)` dominating the
initial-link factor of a link `(e, e')` (external) or `(ei, ej)` (pair) is at
most `epsilon^upsilon * epsilon^(-(d-1)) * |log epsilon|^K'`. -/
theorem isolated_good_four_link_weighted_mass_le (data : MoleculeData) (wf : data.WellFormed)
    (hd2 : 2 ≤ d) (schedule : data.incidence.Definition73AtomLinearization)
    (hfull : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : data.incidence.Edge, data.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : data.incidence.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ Real.exp (-(goodFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d) (xStar : Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (isolatedKernel data wf d epsilon boundary
            (goodFourEvent layers tau epsilon Cx Cv centers (slotEdge schedule presentations one i)
              (slotEdge schedule presentations one j) xStar) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log epsilon| ^ (max (goodFourLogExponent d Cx Cv) (fourLogExponent d Cx Cv) + 1)) := by
  set L := |Real.log epsilon| with hLdef
  have logarithm : Real.log epsilon ≤ -(goodFourThreshold d tau) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have thresholdLeLog : goodFourThreshold d tau ≤ L :=
    (by linarith : goodFourThreshold d tau ≤ -Real.log epsilon).trans (neg_le_abs _)
  have threeLeL : (3 : ℝ) ≤ L := (le_max_left _ _).trans thresholdLeLog
  have oneLeL : (1 : ℝ) ≤ L := (by norm_num : (1 : ℝ) ≤ 3).trans threeLeL
  have boxSmall : epsilon ≤ Real.exp (-(fourThreshold d tau)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (fourThreshold_le_goodFourThreshold d tau)))
  have good := isolated_good_four_kernel_event_mass_le data wf hd2 schedule hfull presentations one
    bottom_shape i j hij hlegal layers tau he hsmall Cx Cv centers xStar boundary
  have box := isolated_four_kernel_box_mass_le data wf (by omega) schedule hfull presentations one
    bottom_shape layers tau he boxSmall Cx Cv centers boundary
  set K := max (goodFourLogExponent d Cx Cv) (fourLogExponent d Cx Cv) with hKdef
  set A := epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) with hAdef
  have nonnegativeA : 0 ≤ A :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg he.le _)
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon :=
    (initialLinkFarFactor_pos he).le
  have goodLe : A * L ^ goodFourLogExponent d Cx Cv ≤ A * L ^ K :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_left _ _))
      nonnegativeA
  have boxLe : RawIncidence.farThreshold d epsilon *
      (epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv) ≤ A * L ^ K := by
    rw [farThreshold_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_right _ _))
      nonnegativeA
  have twoLe : A * L ^ K + A * L ^ K ≤ A * L ^ (K + 1) := by
    rw [Real.rpow_add_one (by linarith : L ≠ 0)]
    have powerNonnegative : 0 ≤ A * L ^ K :=
      mul_nonneg nonnegativeA (Real.rpow_nonneg (by linarith) K)
    nlinarith
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (isolatedKernel data wf d epsilon boundary
            (goodFourEvent layers tau epsilon Cx Cv centers (slotEdge schedule presentations one i)
              (slotEdge schedule presentations one j) xStar) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers))
      = ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            isolatedKernel data wf d epsilon boundary
              (goodFourEvent layers tau epsilon Cx Cv centers (slotEdge schedule presentations one i)
                (slotEdge schedule presentations one j) xStar) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
              isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers)) := by
        rw [mul_add]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (A * L ^ goodFourLogExponent d Cx Cv) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
            ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv) :=
        add_le_add good (mul_le_mul' le_rfl box)
    _ = ENNReal.ofReal (A * L ^ goodFourLogExponent d Cx Cv) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon *
            (epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv)) := by
        rw [ENNReal.ofReal_mul farNonnegative]
    _ ≤ ENNReal.ofReal (A * L ^ K) + ENNReal.ofReal (A * L ^ K) :=
        add_le_add (ENNReal.ofReal_le_ofReal goodLe) (ENNReal.ofReal_le_ofReal boxLe)
    _ = ENNReal.ofReal (A * L ^ K + A * L ^ K) := by
        rw [ENNReal.ofReal_add (mul_nonneg nonnegativeA (Real.rpow_nonneg (by linarith) K))
          (mul_nonneg nonnegativeA (Real.rpow_nonneg (by linarith) K))]
    _ ≤ ENNReal.ofReal (A * L ^ (K + 1)) := ENNReal.ofReal_le_ofReal twoLe

/-- **Initial-gain branch of the corrected (3e)** (`HasGainAt`): the marked
original bottom end contributes the constant weight `epsilon^upsilon` of its
isolated point in the initial-link factor, and the weighted box mass is at
most `epsilon^upsilon * epsilon^(-(d-1)) * |log epsilon|^K`. -/
theorem isolated_four_gain_weighted_box_mass_le (data : MoleculeData) (wf : data.WellFormed)
    (hd : 0 < d) (schedule : data.incidence.Definition73AtomLinearization)
    (hfull : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : data.incidence.Edge, data.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ Real.exp (-(fourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log epsilon| ^ fourLogExponent d Cx Cv) := by
  have box := isolated_four_kernel_box_mass_le data wf hd schedule hfull presentations one
    bottom_shape layers tau he hsmall Cx Cv centers boundary
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon :=
    (initialLinkFarFactor_pos he).le
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers))
      = ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            isolatedKernel data wf d epsilon boundary (boxEvent layers tau epsilon Cx Cv centers)) := by
        ring
    _ ≤ ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
          ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1)) *
            |Real.log epsilon| ^ fourLogExponent d Cx Cv) := mul_le_mul' le_rfl box
    _ = ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log epsilon| ^ fourLogExponent d Cx Cv) := by
        rw [← ENNReal.ofReal_mul farNonnegative, farThreshold_eq, mul_assoc]

/-! ## The good `{44}` -/

/-- The threshold of the whole-pair `{44}` gain, fixed by `d` and `tau`. -/
def goodFortyFourThreshold (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  max 1 (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 5)

/-- The real logarithmic exponent of the whole-pair `{44}` gain. -/
def goodFortyFourLogExponent (d : ℕ) (Cx Cv : ℝ) : ℝ :=
  (3 * (d : ℝ) + 1) * max Cx Cv + 1

/-- **Good `{44}` (Definition 9.4(3d), Proposition 9.3(3)).** For a whole
`{44}` piece with its two free ends `first` at `F` and `last` at `G`, regular
after fixing, becoming `{33A}` after fixing (either orientation), the
normalized kernel mass of the good-`{44}` event is at most
`epsilon^upsilon * |log epsilon|^K` times the normalized box mass of the
piece's empty spectator components. -/
theorem isolated_good_fortyFour_kernel_event_mass_le_spectators (hd : 2 ≤ d)
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (firstRegular : (data.incidence.pairPiece F G).RegularAfterFixing first)
    (lastRegular : (data.incidence.pairPiece F G).RegularAfterFixing last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(goodFortyFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary
          (goodFortyFourEvent data.layers tau epsilon Cx Cv centers
            (data.incidence.portEdge first) (data.incidence.portEdge last)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        (ActualWholePairStrongCloseGain.spectatorBoxMass data d epsilon |Real.log epsilon|
          (max Cx Cv) centers bond).toReal *
        |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) := by
  set L := |Real.log epsilon| with hLdef
  have logarithm : Real.log epsilon ≤ -(goodFortyFourThreshold d tau) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have thresholdLeLog : goodFortyFourThreshold d tau ≤ L :=
    (by linarith : goodFortyFourThreshold d tau ≤ -Real.log epsilon).trans (neg_le_abs _)
  have oneLeL : (1 : ℝ) ≤ L := (le_max_left _ _).trans thresholdLeLog
  have positiveL : 0 < L := zero_lt_one.trans_le oneLeL
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left _ _))))
  set S := goodFortyFourEvent data.layers tau epsilon Cx Cv centers
    (data.incidence.portEdge first) (data.incidence.portEdge last) with hSdef
  have hS : MeasurableSet S := measurableSet_goodFortyFourEvent data.layers tau epsilon Cx Cv
    centers (data.incidence.portEdge first) (data.incidence.portEdge last)
  let Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ := S.indicator 1
  have hQ : Measurable Q := measurable_const.indicator hS
  have support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ max Cx Cv ∧
          ‖(state.1 edge).2‖ ≤ L ^ max Cx Cv) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    intro state nonzero
    obtain ⟨⟨times, boxes⟩, _⟩ := mem_of_indicator_one_ne_zero nonzero
    refine ⟨fun edge => ⟨(boxes edge).1.trans ?_, (boxes edge).2.trans ?_⟩, times⟩
    · exact Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_left _ _)
    · exact Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_right _ _)
  have near : ∀ state, Q state ≠ 0 →
      ‖(state.1 (data.incidence.portEdge first)).1 - (state.1 (data.incidence.portEdge last)).1‖ ≤
          epsilon ^ (1 - RawIncidence.upsilon d) ∧
        ‖(state.1 (data.incidence.portEdge first)).2 -
            (state.1 (data.incidence.portEdge last)).2‖ ≤
          epsilon ^ (1 - RawIncidence.upsilon d) := by
    intro state nonzero
    obtain ⟨_, nearX, nearV⟩ := mem_of_indicator_one_ne_zero nonzero
    rw [dist_eq_norm, nearThreshold_eq] at nearX nearV
    exact ⟨nearX, nearV⟩
  have range := upsilon_range (d := d) (by omega)
  have result : Integrable Q (actualSource data wf d epsilon) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂actualSource data wf d epsilon| ≤
        ActualWholePairStrongCloseGain.pairGainCoefficient d epsilon L tau (max Cx Cv)
            (RawIncidence.upsilon d) 1 *
          (ActualWholePairStrongCloseGain.spectatorBoxMass data d epsilon L (max Cx Cv) centers
            bond).toReal := by
    rcases after with forward | backward
    · exact ActualWholePairStrongCloseGain.q1217_actual_whole_pair_integrable_and_abs_jointIntegral_le
        hd data wf shape F G different wholePair first last firstOwner lastOwner firstFree lastFree
        firstRegular lastRegular forward bond bondForm he heOne positiveL tau centers (max Cx Cv)
        (RawIncidence.upsilon d) 1 range Q hQ (abs_indicator_one_le S) support (by
          intro state nonzero
          obtain ⟨nearX, nearV⟩ := near state nonzero
          exact ⟨(norm_sub_rev _ _).le.trans nearX, (norm_sub_rev _ _).le.trans nearV⟩)
    · have swappedPair : ({G, F} : Finset data.incidence.Atom) = Finset.univ := by
        rw [Finset.pair_comm G F]
        exact wholePair
      have swappedPiece : data.incidence.pairPiece G F = data.incidence.pairPiece F G := by
        simp only [RawIncidence.pairPiece, Finset.pair_comm G F]
      exact ActualWholePairStrongCloseGain.q1217_actual_whole_pair_integrable_and_abs_jointIntegral_le
        hd data wf shape G F different.symm swappedPair last first lastOwner firstOwner
        (by rw [swappedPiece]; exact lastFree) (by rw [swappedPiece]; exact firstFree)
        (by rw [swappedPiece]; exact lastRegular) (by rw [swappedPiece]; exact firstRegular)
        backward bond bondForm he heOne positiveL tau centers (max Cx Cv)
        (RawIncidence.upsilon d) 1 range Q hQ (abs_indicator_one_le S) support near
  rw [isolatedKernel, Kernel.const_apply]
  refine (ofReal_mul_measure_le_of_indicator_integral hS (zpow_nonneg he.le _) result.1
    result.2).trans (ENNReal.ofReal_le_ofReal ?_)
  set spectator := (ActualWholePairStrongCloseGain.spectatorBoxMass data d epsilon L (max Cx Cv)
    centers bond).toReal with hspectator
  have coefficientLe : 2 * 1 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 5 ≤ L := by
    rw [mul_one]
    exact (le_max_right _ _).trans thresholdLeLog
  have restNonnegative : 0 ≤ L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) *
      epsilon ^ RawIncidence.upsilon d * spectator :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg positiveL.le _) (Real.rpow_nonneg he.le _))
      ENNReal.toReal_nonneg
  calc ActualWholePairStrongCloseGain.pairGainCoefficient d epsilon L tau (max Cx Cv)
          (RawIncidence.upsilon d) 1 * spectator
      = (2 * 1 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
          (L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) * epsilon ^ RawIncidence.upsilon d * spectator) := by
        unfold ActualWholePairStrongCloseGain.pairGainCoefficient
        ring
    _ ≤ L * (L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) * epsilon ^ RawIncidence.upsilon d *
          spectator) := mul_le_mul_of_nonneg_right coefficientLe restNonnegative
    _ = epsilon ^ RawIncidence.upsilon d * spectator * L ^ goodFortyFourLogExponent d Cx Cv := by
        unfold goodFortyFourLogExponent
        rw [Real.rpow_add_one positiveL.ne']
        ring

/-- A piece whose only molecule component is the bond's has no empty
spectator, and its spectator box mass is one. -/
theorem spectatorBoxMass_eq_one_of_single (data : MoleculeData) (d : ℕ)
    (epsilon L Cstar : ℝ) (centers : data.incidence.Edge → Position d)
    (bond : data.incidence.Edge)
    (single : ∀ c : data.incidence.MoleculeComponent,
      c = data.incidence.moleculeComponentOfEdge bond) :
    ActualWholePairStrongCloseGain.spectatorBoxMass data d epsilon L Cstar centers bond = 1 := by
  haveI : IsEmpty {c : data.incidence.MoleculeComponent //
      c ≠ data.incidence.moleculeComponentOfEdge bond} := ⟨fun c => c.2 (single c.1)⟩
  unfold ActualWholePairStrongCloseGain.spectatorBoxMass
  exact Finset.prod_eq_one fun c _ => isEmptyElim c

/-- **Good `{44}` on a single-component piece:** the normalized kernel mass of
the good-`{44}` event is at most `epsilon^upsilon * |log epsilon|^K`, with
coefficient one. -/
theorem isolated_good_fortyFour_kernel_event_mass_le (hd : 2 ≤ d)
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (firstRegular : (data.incidence.pairPiece F G).RegularAfterFixing first)
    (lastRegular : (data.incidence.pairPiece F G).RegularAfterFixing last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (single : ∀ c : data.incidence.MoleculeComponent,
      c = data.incidence.moleculeComponentOfEdge bond)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(goodFortyFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary
          (goodFortyFourEvent data.layers tau epsilon Cx Cv centers
            (data.incidence.portEdge first) (data.incidence.portEdge last)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) := by
  have general := isolated_good_fortyFour_kernel_event_mass_le_spectators hd data wf shape F G
    different wholePair first last firstOwner lastOwner firstFree lastFree firstRegular
    lastRegular after bond bondForm tau he hsmall Cx Cv centers boundary
  rw [spectatorBoxMass_eq_one_of_single data d epsilon |Real.log epsilon| (max Cx Cv) centers bond
    single, ENNReal.toReal_one, mul_one] at general
  exact general

end

end Boltzmann.Estimates.Section92ActualIsolatedGoodEventMass
