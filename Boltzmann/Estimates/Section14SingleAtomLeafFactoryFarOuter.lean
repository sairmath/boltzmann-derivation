module

public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarInner
public import Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost

/-!
# The far `{33A}` pair on sided leaves: the tube bound of the `{3}` leaf (node B5r, H1)

Locked arXiv:2408.07818v3, Proposition 9.3(1), (9.22) and (9.25)--(9.29) (printed pp. 78--79),
Proposition 9.1(2), (9.5) (printed pp. 75--77), Definition 9.4(3b) and (9.47) (printed p. 83),
Section 14.3 Points 3 and 5 (printed pp. 176--177).

The outer step of a far `{33A}` pair integrates the `{3}` leaf `first` with its one-sided
kernel `K = fixedSideKernel first fwf (canonicalFamily fwf) side d ε` at a boundary `fixed`,
against its localized factor times ANY inner function bounded by the indicator that the line of
the bond edge of `first` meets the line of the other fixed end `own` of the pair at distance `ε`
at a clock of `[-T, T]` (the `{2}` contact support of `Section14SingleAtomLeafFactoryFarInner`).
In the FAR case (`nearThreshold d ε < dist x₁ x_own`, `x₁` the fixed end of `first`):

`section14_far_pair_outer_bound`:
  `ofReal c₁ · ∫⁻ E₁ · inner dK ≤ ofReal (ε^υ |log ε|^((d+1) max 0 Cv + 3))`, `υ = initialLinkUpsilon d`,

for every `ε ≤ tubeThreshold d T` (a threshold depending on `d` and `T` only).

Route: `K fixed` is the retained kernel of the anchored family through the single-fixed chart;
its normalized integral is the angular integral of the bottom chart, the original top C chart
(`.plus` partner) or the top O chart. At each chart point the flux times the factor is at most
one (the factor divides by the relative speed of the fixed side, its Gaussian has a nonnegative
signed energy), and a chart point whose state is in the support lies in the tube estimate's
`contactEvent` (`mem_contactEvent_of_far`, the bond at its chart slot, legal at an O atom). The
uniform tube bound `(iterated_)lintegral_le_of_support_subset_contactEvent_log` concludes.

The hypothesis `legal` (at an O atom the bond is not on the line of the fixed end) holds in every
regular molecule (`Section14SingleAtomLeafFactory.line_ne_of_isRegular_bond_fixedEnd`); for the
actual tally pair its source is the regularity of the two-atom pair terminal
(`section14_tally_pair_terminal`), read at the `{3}` atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface TerminalRawAppendReadback
open MixedFixedRootComposition ActualNativeFreeSpine Section14FixedTopCutStepLaw
open Section14SingleAtomLeafFactory ActualNormalThreeAngularChart
open Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
open Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
open Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost
open Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEventO (bottomChart topChartO)
open scoped ENNReal InnerProductSpace

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-! ## Single-atom geometry of the chart slots -/

/-- In a single-atom acyclic molecule without empty edges every edge is a bottom or a top end. -/
private theorem edge_bottom_or_top {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd) (edge : M.Edge) :
    M.IsBottomEnd edge ∨ M.IsTopEnd edge := by
  have notBond : M.edgeForm edge ≠ .bond := by
    intro form
    let bond : M.BondEdge := ⟨edge, form⟩
    have parent : M.Parent (hpath.bondOrientation.parentAtom bond)
        (hpath.bondOrientation.childAtom bond) :=
      ⟨edge, hpath.bondOrientation.parentVia_endpoints bond⟩
    exact hacyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)
  cases form : M.edgeForm edge with
  | bond => exact absurd form notBond
  | emptyEnd => exact absurd form (noEmpty edge)
  | nonemptyEnd status =>
      have arity := hpath.nonemptyEndArity edge status form
      obtain ⟨port, member⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge edge).card)
      have endMember : edge ∈ M.endEdges := by
        rw [M.mem_endEdges]
        cases status <;> simp [form]
      cases side : M.portSide port with
      | bottom => exact Or.inl ((M.isBottomEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, member, side⟩⟩)
      | top => exact Or.inr ((M.isTopEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, member, side⟩⟩)

/-- Every edge other than the fixed slot of the fixed side is a chart slot edge. -/
private theorem exists_chart_slot {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (P : M.Definition73AtomBranchPresentation atom) (side : Side) (edge : M.Edge)
    (different : edge ≠ slotEdge P side 0) :
    ∃ slot : BondSlot, edge = chartSlotEdge P side slot := by
  have bottomShape := OrientedTwoAtomCutCarriers.single_atom_bottom_shape hpath hacyclic atom
    onlyAtom noEmpty P edge
  have topShape := single_atom_top_shape hpath hacyclic atom onlyAtom noEmpty P edge
  rcases edge_bottom_or_top hpath hacyclic atom onlyAtom noEmpty edge with bottom | top
  · rcases bottomShape.mp bottom with zero | one
    · cases side with
      | bottom => exact absurd zero different
      | top => exact ⟨.serialFirst, zero⟩
    · cases side with
      | bottom => exact ⟨.partner, one⟩
      | top => exact ⟨.serialSecond, one⟩
  · rcases topShape.mp top with zero | one
    · cases side with
      | bottom => exact ⟨.serialFirst, zero⟩
      | top => exact absurd zero different
    · cases side with
      | bottom => exact ⟨.serialSecond, one⟩
      | top => exact ⟨.partner, one⟩

/-- At an O atom the serial-first slot edge lies on the line of the fixed slot. -/
private theorem serialFirst_line {M : RawIncidence} {atom : M.Atom}
    (P : M.Definition73AtomBranchPresentation atom) (side : Side) :
    M.lineOfEdge (chartSlotEdge P side .serialFirst) = M.lineOfEdge (slotEdge P side 0) := by
  have serial := P.first_serial.2.2
  cases side with
  | bottom => exact serial.symm
  | top => exact serial

/-! ## The retained top decoder of a one-atom molecule -/

-- copy of the private `first_incoming_of_bottom` in ActualTopCFixedState
private theorem first_incoming_of_bottomFar
    {N : RawIncidence} {d : ℕ} (schedule : N.Definition73AtomLinearization)
    (path : N.LinePathWellFormed) (presentations : N.Definition73AtomBranchPresentationFamily)
    (positive : 0 < N.atomCount) (state : Definition73AllEdgeRealAssociatedVariables d N)
    (live : Definition73LinePhaseConfiguration d N)
    (bottom : definition73BottomEndPhaseRestriction state.1 = (backwardZeroHistory path live).1) :
    let index : Fin N.atomCount := ⟨0, positive⟩
    let owners := actualBottomOwnerPair schedule presentations index
    (presentations (schedule.atomAt index)).incomingPhasePair state.1 =
      (live owners.1, live owners.2) := by
  let index : Fin N.atomCount := ⟨0, positive⟩
  let chart := definition73AtomOutputHistoryMeasurableEquiv path presentations (d := d)
  have read := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    path presentations index (chart state)
  rw [chart.symm_apply_apply] at read
  have causal : schedule.definition73CausalHistoryPrefixProjection index (chart state) =
      definition73GrowingHistoryPhaseProjection 0 (backwardZeroHistory path live) := by
    apply Prod.ext
    · exact bottom
    · funext position
      exact Fin.elim0 position
  rw [causal, schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive,
    actualZeroLive_backwardZeroHistory] at read
  exact read

/-- The literal retained-top decoder of a one-atom molecule at the top pair
`(fixed first, second)` and the local output `(t, out)`. -/
def section14TopDecode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (fixed : FixedTopPhase d M) (first : FixedTopEdge M) (second : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) : Definition73AllEdgeRealAssociatedVariables d M :=
  terminalRawChart schedule hpath presentations ⟨0, by omega⟩ one.symm
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory hpath
        (Function.update (Function.update ((topSplit hpath).symm
          (fixed, fun _ : ComplementTopLine hpath => second))
          (actualBottomOwnerPair schedule presentations ⟨0, by omega⟩).1 output.2.1)
          (actualBottomOwnerPair schedule presentations ⟨0, by omega⟩).2 output.2.2),
        ((fixed first, second), output.1)))

/-- The decoder reads the top pair, the clock and the output as the bottom pair. -/
theorem section14TopDecode_coordinates {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (fixed : FixedTopPhase d M) (first : FixedTopEdge M) (second : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let child := section14TopDecode schedule hpath presentations one fixed first second output
    (presentations (schedule.atomAt index)).outgoingPhasePair child.1 = (fixed first, second) ∧
      child.2 (schedule.atomAt index) = output.1 ∧
      (presentations (schedule.atomAt index)).incomingPhasePair child.1 = output.2 := by
  intro index child
  let owners := actualBottomOwnerPair schedule presentations index
  let previous := Function.update (Function.update ((topSplit hpath).symm
    (fixed, fun _ : ComplementTopLine hpath => second)) owners.1 output.2.1) owners.2 output.2.2
  have decodeRead := terminalRawChart_append_output schedule hpath presentations index one.symm
    (backwardZeroHistory hpath previous) ((fixed first, second), output.1)
  refine ⟨congrArg Prod.fst decodeRead, congrArg Prod.snd decodeRead, ?_⟩
  have chart := terminalRawChart_coordinates schedule hpath presentations index one.symm
    (definition73GrowingHistoryAppend 0 (backwardZeroHistory hpath previous,
      ((fixed first, second), output.1)))
  have bottom : definition73BottomEndPhaseRestriction child.1 =
      (backwardZeroHistory hpath previous).1 := congrArg Prod.fst chart
  have inputs := first_incoming_of_bottomFar schedule hpath presentations index.isLt child
    previous bottom
  have distinct := actualBottomOwnerPair_distinct schedule hpath presentations index
  change (presentations (schedule.atomAt index)).incomingPhasePair child.1 =
    (previous owners.1, previous owners.2) at inputs
  dsimp only [previous] at inputs
  rw [Function.update_of_ne distinct, Function.update_self, Function.update_self] at inputs
  exact inputs

/-- The literal top angular law of `ActualOneFixedTopAngular` at an O atom, on `topChartO`. -/
private theorem top_angular_O_far {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (kindO : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let first : FixedTopEdge M :=
      ⟨⟨(presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0,
        (top_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min (⟪(fixed first).2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          Q (topChartO schedule hpath presentations one fixed first epsilon
            (time, (omega, velocity)))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  intro first
  have angular := ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule hpath presentations one top_shape fixed_shape he fixed hQ
  dsimp only at angular
  rw [kindO] at angular
  exact angular

/-! ## The factor at a chart point -/

/-- On regular contact, a one-sided boundary has nonnegative signed end energy. -/
private theorem signedEndEnergy_nonneg {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (family : M.Definition73AtomBranchPresentationFamily)
    (side : Side) (sided : ∀ edge ∈ M.fixedEndEdges, M.IsEndOnSide side edge) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (family atom).definition73RegularContactStateSet epsilon) :
    0 ≤ (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  have subset : M.fixedEndEdges ⊆ M.endEdgesOnSide side := fun edge member => sided edge member
  have le := Finset.sum_le_sum_of_subset_of_nonneg subset
    (fun edge _ _ => sq_nonneg ‖(state.1 edge).2‖)
  have sideSum : (∑ edge ∈ M.endEdgesOnSide side, ‖(state.1 edge).2‖ ^ 2) =
      ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
    cases side with
    | bottom => rfl
    | top =>
        exact ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy M hpath family
          (fun edge => (state.1 edge).2)
          (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (family atom)
            epsilon state (contact atom))
  linarith

/-- The flux of the chart times the supported factor of a one-sided single-atom leaf is at most
one at every chart point whose fixed-side pair is the fixed end and the partner. -/
private theorem flux_mul_factor_le_one (L : MoleculeData) (hpath : L.incidence.LinePathWellFormed)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (atom : L.incidence.Atom) (onlyAtom : ∀ other : L.incidence.Atom, other = atom)
    (P : L.incidence.Definition73AtomBranchPresentation atom)
    (side : Side) (sided : ∀ edge ∈ L.incidence.fixedEndEdges, L.incidence.IsEndOnSide side edge)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon) {beta : ℝ} (hbeta : 0 ≤ beta)
    {d : ℕ} (child : Definition73AllEdgeRealAssociatedVariables d L.incidence)
    (sign : ChartSign) (anchor : PhasePoint d) (theta : AngularVariables d)
    (fixedPair : sidePair P side child.1 = (anchor, chartPartner sign epsilon anchor theta)) :
    ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) *
      ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8)
        child) ≤ 1 := by
  rw [Section14SupportedTerminalAmplitude.factor_eq_native_one_atom L family atom onlyAtom tau he
    beta side child]
  have partnerVelocity : (chartPartner sign epsilon anchor theta).2 = theta.2.2 := by
    cases sign <;> rfl
  -- the relative speed of the fixed side, read in any presentation
  have relative : ‖(child.1 (slotEdge (family atom) side 0)).2 -
      (child.1 (slotEdge (family atom) side 1)).2‖ = ‖anchor.2 - theta.2.2‖ := by
    have pair : child.1 (slotEdge P side 0) = anchor ∧
        child.1 (slotEdge P side 1) = chartPartner sign epsilon anchor theta := by
      cases side with
      | bottom =>
          simp only [sidePair] at fixedPair
          rw [incoming_slots] at fixedPair
          exact ⟨congrArg Prod.fst fixedPair, congrArg Prod.snd fixedPair⟩
      | top =>
          simp only [sidePair] at fixedPair
          rw [outgoing_slots] at fixedPair
          exact ⟨congrArg Prod.fst fixedPair, congrArg Prod.snd fixedPair⟩
    rcases RawIncidence.Definition73AtomBranchPresentation.direct_or_simultaneouslySwapped hpath
        (family atom) P with direct | swapped
    · have zero : slotEdge (family atom) side 0 = slotEdge P side 0 := by
        cases side
        · exact congrArg L.incidence.portEdge direct.1
        · exact congrArg L.incidence.portEdge direct.2.2.1
      have one : slotEdge (family atom) side 1 = slotEdge P side 1 := by
        cases side
        · exact congrArg L.incidence.portEdge direct.2.1
        · exact congrArg L.incidence.portEdge direct.2.2.2
      rw [zero, one, pair.1, pair.2, partnerVelocity]
    · have zero : slotEdge (family atom) side 0 = slotEdge P side 1 := by
        cases side
        · exact congrArg L.incidence.portEdge swapped.1
        · exact congrArg L.incidence.portEdge swapped.2.2.1
      have one : slotEdge (family atom) side 1 = slotEdge P side 0 := by
        cases side
        · exact congrArg L.incidence.portEdge swapped.2.1
        · exact congrArg L.incidence.portEdge swapped.2.2.2
      rw [zero, one, pair.1, pair.2, partnerVelocity, norm_sub_rev]
  have flux : -min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0 ≤
      1 + ‖anchor.2 - theta.2.2‖ := by
    have inner : |⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ| ≤ ‖anchor.2 - theta.2.2‖ := by
      simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
        abs_real_inner_le_norm (anchor.2 - theta.2.2) (theta.2.1 : Velocity d)
    rw [← max_neg_neg, neg_zero]
    exact (max_le ((neg_le_abs _).trans inner) (norm_nonneg _)).trans (by linarith)
  have positive : 0 < 1 + ‖anchor.2 - theta.2.2‖ := by positivity
  have value : section14ThreeEndGaussianFactor L tau epsilon beta atom side family child ≤
      1 / (1 + ‖anchor.2 - theta.2.2‖) := by
    cases side with
    | bottom =>
        unfold section14ThreeEndGaussianFactor
        split_ifs with support
        · have energy := signedEndEnergy_nonneg hpath family .bottom sided child
            (fun other => by rw [onlyAtom other]; exact support.2)
          change Real.exp _ / ((1 : ℝ) + ‖(child.1 (slotEdge (family atom) .bottom 0)).2 -
            (child.1 (slotEdge (family atom) .bottom 1)).2‖) ≤ _
          rw [relative]
          apply div_le_div_of_nonneg_right _ positive.le
          exact Real.exp_le_one_iff.mpr (by nlinarith)
        · exact div_nonneg zero_le_one positive.le
    | top =>
        unfold section14ThreeEndGaussianFactor
        split_ifs with support
        · have energy := signedEndEnergy_nonneg hpath family .top sided child
            (fun other => by rw [onlyAtom other]; exact support.2)
          change Real.exp _ / ((1 : ℝ) + ‖(child.1 (slotEdge (family atom) .top 0)).2 -
            (child.1 (slotEdge (family atom) .top 1)).2‖) ≤ _
          rw [relative]
          apply div_le_div_of_nonneg_right _ positive.le
          exact Real.exp_le_one_iff.mpr (by nlinarith)
        · exact div_nonneg zero_le_one positive.le
  calc
    _ ≤ ENNReal.ofReal (1 + ‖anchor.2 - theta.2.2‖) *
        ENNReal.ofReal (1 / (1 + ‖anchor.2 - theta.2.2‖)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal flux) (ENNReal.ofReal_le_ofReal value)
    _ = 1 := by
      rw [← ENNReal.ofReal_mul positive.le, mul_one_div_cancel positive.ne', ENNReal.ofReal_one]

/-! ## The chart integrand -/

/-- **The chart integrand is at most the indicator of the tube event.** At a chart point whose
child has the fixed end and the partner on the fixed side and the Definition 7.3 output on the
other side, the flux times the localized factor times the contact indicator is at most the
indicator of `contactEvent` (in the far case, with the bond at the chart slot `slot`). -/
private theorem chart_integrand_le (L : MoleculeData) (hpath : L.incidence.LinePathWellFormed)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (atom : L.incidence.Atom) (onlyAtom : ∀ other : L.incidence.Atom, other = atom)
    (P : L.incidence.Definition73AtomBranchPresentation atom)
    (side : Side) (sided : ∀ edge ∈ L.incidence.fixedEndEdges, L.incidence.IsEndOnSide side edge)
    (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon) {beta : ℝ} (hbeta : 0 ≤ beta)
    (window : max 1 (L.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {d : ℕ} (centers : L.incidence.Edge → Position d) (radius speed Rcap : ℝ)
    (speedCap : speed ≤ Rcap)
    (fixedEnd bondEdge : L.incidence.Edge) (slot : BondSlot)
    (fixedIsSlot : fixedEnd = slotEdge P side 0)
    (bondIsSlot : bondEdge = chartSlotEdge P side slot)
    (anchor own : PhasePoint d)
    (far : RawIncidence.nearThreshold d epsilon < dist anchor.1 own.1)
    (child : Definition73AllEdgeRealAssociatedVariables d L.incidence)
    (sign : ChartSign) (theta : AngularVariables d)
    (fixedPair : sidePair P side child.1 = (anchor, chartPartner sign epsilon anchor theta))
    (otherPair : sidePair P (oppositeSide side) child.1 =
      definition73SerialOutput (L.incidence.atomKind atom) epsilon
        (theta.1, (anchor, chartPartner sign epsilon anchor theta)))
    (time : child.2 atom = theta.1) :
    ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) *
        (section14LeafFactor L family tau epsilon beta centers radius speed child *
          {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
            (state.1 bondEdge, own) ∈ lineContactPairs epsilon (-T) T ∩
              {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}}.indicator 1 child) ≤
      (contactEvent (L.incidence.atomKind atom) sign slot epsilon (initialLinkUpsilon d) T Rcap
        anchor own).indicator 1 theta := by
  by_cases zero : section14LeafFactor L family tau epsilon beta centers radius speed child *
      {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
        (state.1 bondEdge, own) ∈ lineContactPairs epsilon (-T) T ∩
          {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}}.indicator 1 child = 0
  · rw [zero, mul_zero]
    exact zero_le
  have leaf : section14LeafFactor L family tau epsilon beta centers radius speed child ≠ 0 :=
    left_ne_zero_of_mul zero
  have inContact : child ∈ {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      (state.1 bondEdge, own) ∈ lineContactPairs epsilon (-T) T ∩
        {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}} := by
    by_contra outside
    exact zero (by rw [Set.indicator_of_notMem outside, mul_zero])
  obtain ⟨⟨clock, _contact⟩, located⟩ := section14LeafFactor_support L family tau epsilon beta
    centers radius speed child leaf
  obtain ⟨⟨s, window', meet⟩, sevenCap⟩ := inContact
  have fixedIsAnchor : child.1 fixedEnd = anchor := by
    have read := chart_fixed P child side epsilon sign anchor theta fixedPair
    cases side <;> (rw [fixedIsSlot]; exact read)
  have inEvent : theta ∈ contactEvent (L.incidence.atomKind atom) sign slot epsilon
      (initialLinkUpsilon d) T Rcap anchor own := by
    apply mem_contactEvent_of_far P child side (L.incidence.atomKind atom) sign slot epsilon
      (initialLinkUpsilon d) T Rcap anchor own theta
      (chart_slots P child side (L.incidence.atomKind atom) sign epsilon anchor theta fixedPair
        otherPair) time bondEdge fixedEnd bondIsSlot fixedIsAnchor
      (fun edge => (located edge).2.trans speedCap) (sevenCap.trans speedCap)
      (abs_le_of_mem_timeDomain L.layers tau window clock atom)
    refine ⟨s, abs_le.mpr window', le_of_eq meet, Or.inl ?_⟩
    rw [fixedIsAnchor]
    have threshold : RawIncidence.nearThreshold d epsilon =
        epsilon ^ (1 - initialLinkUpsilon d) := rfl
    rw [threshold, dist_eq_norm] at far
    exact far.le.trans (le_max_left _ _)
  rw [Set.indicator_of_mem inEvent, Pi.one_apply]
  have located' : child ∈ section14LeafLocalization L centers radius speed := located
  calc
    _ ≤ ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8)
          child) := by
      gcongr
      unfold section14LeafFactor
      rw [Set.indicator_of_mem located', Pi.one_apply, mul_one]
      calc
        _ ≤ ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon
            (beta / 8) child) * 1 := by
          gcongr
          by_cases member : child ∈ {state : Definition73AllEdgeRealAssociatedVariables d
              L.incidence | (state.1 bondEdge, own) ∈ lineContactPairs epsilon (-T) T ∩
                {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}}
          · rw [Set.indicator_of_mem member, Pi.one_apply]
          · rw [Set.indicator_of_notMem member]
            exact zero_le_one
        _ = _ := mul_one _
    _ ≤ 1 := flux_mul_factor_le_one L hpath family atom onlyAtom P side sided tau he hbeta child
      sign anchor theta fixedPair

/-- A function below the indicator of a set is at most one and supported in the set. -/
private theorem bound_and_support_of_le_indicator {X : Type*} {F : X → ℝ≥0∞} {E : Set X}
    (dominated : ∀ x, F x ≤ E.indicator 1 x) :
    (∀ x, F x ≤ 1) ∧ ∀ x, F x ≠ 0 → x ∈ E := by
  refine ⟨fun x => (dominated x).trans ?_, fun x nonzero => ?_⟩
  · by_cases member : x ∈ E
    · rw [Set.indicator_of_mem member, Pi.one_apply]
    · rw [Set.indicator_of_notMem member]
      exact zero_le_one
  · by_contra outside
    apply nonzero
    have := dominated x
    rw [Set.indicator_of_notMem outside] at this
    exact le_antisymm this zero_le

/-- **The far `{33A}` pair, outer step: the tube bound of the `{3}` leaf.** At every boundary of
the `{3}` leaf in the far case, its normalized integral of the localized factor times any inner
function dominated by the `{2}` contact indicator of the bond line and the other fixed end `own`
is at most `ε^υ |log ε|^((d+1) max 0 Cv + 3)`, `υ = initialLinkUpsilon d`, for every
`ε ≤ tubeThreshold d T`. -/
theorem section14_far_pair_outer_bound
    {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) {beta : ℝ} (hbeta : 0 ≤ beta)
    (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    (first : MoleculeData) (fwf : first.WellFormed)
    (noEmpty : ∀ edge : first.incidence.Edge, first.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : first.incidence.PieceIsThree Finset.univ Finset.univ)
    (side : Side) (sided : FixedEndsOnSide first side)
    (window : max 1 (first.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (fixedEnd bondEdge : first.incidence.Edge)
    (fixedEndMem : fixedEnd ∈ first.incidence.fixedEndEdges) (bondNotFixed : bondEdge ≠ fixedEnd)
    (legal : ∀ atom : first.incidence.Atom, first.incidence.atomKind atom = .O →
      first.incidence.lineOfEdge bondEdge ≠ first.incidence.lineOfEdge fixedEnd)
    (family : first.incidence.Definition73AtomBranchPresentationFamily)
    (centers : first.incidence.Edge → Position d) (radius : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d first.incidence) (own : PhasePoint d)
    (inner : Definition73AllEdgeRealAssociatedVariables d first.incidence → ℝ≥0∞)
    (innerContact : ∀ state, inner state ≤ (lineContactPairs epsilon (-T) T ∩
        {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
          (state.1 bondEdge, own))
    (far : RawIncidence.nearThreshold d epsilon < dist (fixed ⟨fixedEnd, fixedEndMem⟩).1 own.1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d first.incidence epsilon) *
        (∫⁻ state, section14LeafFactor first family tau epsilon beta centers radius speed state *
            inner state
          ∂fixedSideKernel first fwf (canonicalFamily fwf) side d epsilon fixed) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) := by
  classical
  -- the contact majorant
  let pairs : Set (PhasePoint d × PhasePoint d) := lineContactPairs epsilon (-T) T ∩
    {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}
  let C : Set (Definition73AllEdgeRealAssociatedVariables d first.incidence) :=
    {state | (state.1 bondEdge, own) ∈ pairs}
  have measurablePairs : MeasurableSet pairs :=
    (measurableSet_lineContactPairs epsilon (-T) T).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have measurableC : MeasurableSet C :=
    measurablePairs.preimage
      (((measurable_pi_apply bondEdge).comp measurable_fst).prodMk measurable_const)
  let Q := fun state : Definition73AllEdgeRealAssociatedVariables d first.incidence =>
    section14LeafFactor first family tau epsilon beta centers radius speed state *
      C.indicator 1 state
  have measurableQ : Measurable Q :=
    (measurable_section14LeafFactor first family tau epsilon beta centers radius speed).mul
      (measurable_one.indicator measurableC)
  have dominated (state : Definition73AllEdgeRealAssociatedVariables d first.incidence) :
      section14LeafFactor first family tau epsilon beta centers radius speed state * inner state ≤
        Q state := by
    show section14LeafFactor first family tau epsilon beta centers radius speed state * inner state ≤
      section14LeafFactor first family tau epsilon beta centers radius speed state * C.indicator 1 state
    gcongr
    calc
      inner state ≤ pairs.indicator 1 (state.1 bondEdge, own) := innerContact state
      _ = C.indicator 1 state := by
        by_cases member : state ∈ C
        · rw [Set.indicator_of_mem member, Set.indicator_of_mem (show (state.1 bondEdge, own) ∈ pairs
            from member), Pi.one_apply, Pi.one_apply]
        · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem (show (state.1 bondEdge, own) ∉
            pairs from member)]
  -- the single atom, its anchored family and the bond's chart slot
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  have onlyChosen (other : first.incidence.Atom) : other = chosen :=
    onlyAtom_of_univ_eq_singleton allAtoms chosen other
  have one : first.incidence.atomCount = 1 := by
    have cardinal : Fintype.card first.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨chosen, onlyChosen⟩
    simpa only [Identity.card] using cardinal
  let schedule := canonicalSchedule fwf
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have onlyAtom (other : first.incidence.Atom) : other = atom :=
    (onlyChosen other).trans (onlyChosen atom).symm
  obtain ⟨port, presentations, _atAtom, fixedForm, _uniqueFixed, sides, bottom_shape, top_shape⟩ :=
    exists_single_fixed_family_and_carriers first fwf noEmpty ⟨chosen, allAtoms, degree⟩ atom
  have sideRead : first.incidence.portSide port = side :=
    portSide_eq_of_sided first fwf port fixedForm side sided
  have sidedEnds := endOnSide_of_sided first side sided
  have positiveTau : (0 : ℝ) < (tau.1 : ℝ) := NNReal.coe_pos.mpr tau.2
  have hT : 0 ≤ T := by
    have : 0 ≤ max 1 (first.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) positiveTau.le
    linarith
  have hupsilon : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 3 :=
    upsilon_mem_paper_range (by omega)
  let P := presentations atom
  have fixedSlot : fixedEnd = slotEdge P side 0 := by
    rcases sides with ⟨_side, _read, fixed_shape⟩ | ⟨_side, _read, fixed_shape⟩
    · cases side with
      | top => exact (fixed_shape fixedEnd).mp fixedEndMem
      | bottom =>
          have impossible := _side.symm.trans sideRead
          cases impossible
    · cases side with
      | bottom => exact (fixed_shape fixedEnd).mp fixedEndMem
      | top =>
          have impossible := _side.symm.trans sideRead
          cases impossible
  obtain ⟨slot, bondIsSlot⟩ := exists_chart_slot fwf.linePathWellFormed fwf.parentAcyclic atom
    onlyAtom noEmpty P side bondEdge (fixedSlot ▸ bondNotFixed)
  have slotLegal : slot.Legal (first.incidence.atomKind atom) := by
    cases kind : first.incidence.atomKind atom with
    | C => exact Or.inl rfl
    | O =>
        refine Or.inr fun serial => ?_
        apply legal atom kind
        rw [bondIsSlot, fixedSlot, serial]
        exact serialFirst_line P side
  have farAnchor (anchor : PhasePoint d) (read : fixed ⟨fixedEnd, fixedEndMem⟩ = anchor) :
      RawIncidence.nearThreshold d epsilon < dist anchor.1 own.1 := by
    rw [← read]
    exact far
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d first.incidence epsilon) *
        (∫⁻ state, Q state ∂fixedSideKernel first fwf (canonicalFamily fwf) side d epsilon fixed) := by
      gcongr with state
      exact dominated state
    _ ≤ _ := by
      cases side with
      | bottom =>
          rcases sides with ⟨wrong, _read, _fixed_shape⟩ | ⟨_side, _read, fixed_shape⟩
          · have impossible := wrong.symm.trans sideRead
            cases impossible
          rw [fixedSideKernel_bottom_apply_eq_chart first fwf (canonicalFamily fwf) d epsilon
            schedule presentations atom fixed_shape fixed, Kernel.comap_apply,
            ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
              (by omega) schedule fwf.linePathWellFormed presentations one bottom_shape fixed_shape he
              _ measurableQ]
          let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
          let firstEdge : FixedBottomEdge first.incidence :=
            ⟨⟨P.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          have anchorRead : fixed ⟨fixedEnd, fixedEndMem⟩ = chart fixed firstEdge :=
            congrArg fixed (Subtype.ext fixedSlot)
          have secondFree : P.bottomEdgeAtSlot 1 ∉ first.incidence.fixedEndEdges := by
            intro member
            have slots : (1 : Fin 2) = 0 :=
              P.bottomEdgeAtSlot_injective fwf.linePathWellFormed ((fixed_shape _).mp member)
            exact absurd slots (by decide)
          let F := fun theta : AngularVariables d =>
            ENNReal.ofReal (-min (⟪(chart fixed firstEdge).2 - theta.2.2,
              (theta.2.1 : Velocity d)⟫_ℝ) 0) *
              Q (bottomChart P (chart fixed) firstEdge epsilon theta)
          have pointwise (theta : AngularVariables d) :
              F theta ≤ (contactEvent (first.incidence.atomKind atom) .minus slot epsilon
                (initialLinkUpsilon d) T (|Real.log epsilon| ^ Cv) (chart fixed firstEdge)
                own).indicator 1 theta := by
            have coordinates := bottomChart_coordinates fwf.linePathWellFormed P (chart fixed)
              firstEdge epsilon theta rfl ((bottom_shape _).mpr (Or.inr rfl)) secondFree
            exact chart_integrand_le first fwf.linePathWellFormed family atom onlyAtom P .bottom
              sidedEnds tau he hbeta window centers radius speed _ speedCap fixedEnd bondEdge slot
              fixedSlot bondIsSlot (chart fixed firstEdge) own (farAnchor _ anchorRead)
              (bottomChart P (chart fixed) firstEdge epsilon theta) .minus theta coordinates.1
              coordinates.2.1 coordinates.2.2
          obtain ⟨bound, support⟩ := bound_and_support_of_le_indicator pointwise
          have tube := iterated_lintegral_le_of_support_subset_contactEvent_log hd
            (first.incidence.atomKind atom) .minus slot slotLegal hT Cv he hsmall
            (initialLinkUpsilon d) hupsilon (chart fixed firstEdge) own F 1 bound support
          rw [one_mul] at tube
          exact tube
      | top =>
          rcases sides with ⟨_side, _read, fixed_shape⟩ | ⟨wrong, _read, _fixed_shape⟩
          swap
          · have impossible := wrong.symm.trans sideRead
            cases impossible
          rw [fixedSideKernel_top_apply_eq_chart first fwf (canonicalFamily fwf) d he schedule
            presentations atom fixed_shape fixed, Kernel.comap_apply]
          let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
          let firstEdge : FixedTopEdge first.incidence :=
            ⟨⟨P.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          have anchorRead : fixed ⟨fixedEnd, fixedEndMem⟩ = chart fixed firstEdge :=
            congrArg fixed (Subtype.ext fixedSlot)
          cases kind : first.incidence.atomKind atom with
          | C =>
              rw [ActualTopCAngularVariables.lintegral_retainedFixedTopKernel_C_original_angular
                (by omega) schedule fwf.linePathWellFormed presentations one top_shape fixed_shape
                kind he _ measurableQ]
              let F := fun theta : AngularVariables d =>
                ENNReal.ofReal (-min (⟪(chart fixed firstEdge).2 - theta.2.2,
                  (theta.2.1 : Velocity d)⟫_ℝ) 0) *
                  Q (section14TopDecode schedule fwf.linePathWellFormed presentations one
                    (chart fixed) firstEdge (chartPartner .plus epsilon (chart fixed firstEdge) theta)
                    (theta.1, definition73SerialOutput .C epsilon
                      (theta.1, (chart fixed firstEdge,
                        chartPartner .plus epsilon (chart fixed firstEdge) theta))))
              have pointwise (theta : AngularVariables d) :
                  F theta ≤ (contactEvent (first.incidence.atomKind atom) .plus slot epsilon
                    (initialLinkUpsilon d) T (|Real.log epsilon| ^ Cv) (chart fixed firstEdge)
                    own).indicator 1 theta := by
                have coordinates := section14TopDecode_coordinates schedule fwf.linePathWellFormed
                  presentations one (chart fixed) firstEdge
                  (chartPartner .plus epsilon (chart fixed firstEdge) theta)
                  (theta.1, definition73SerialOutput .C epsilon
                    (theta.1, (chart fixed firstEdge,
                      chartPartner .plus epsilon (chart fixed firstEdge) theta)))
                obtain ⟨outgoing, time, incoming⟩ := coordinates
                refine chart_integrand_le first fwf.linePathWellFormed family atom onlyAtom P .top
                  sidedEnds tau he hbeta window centers radius speed _ speedCap fixedEnd bondEdge
                  slot fixedSlot bondIsSlot (chart fixed firstEdge) own (farAnchor _ anchorRead)
                  _ .plus theta outgoing ?_ time
                rw [kind]
                exact incoming
              obtain ⟨bound, support⟩ := bound_and_support_of_le_indicator pointwise
              have tube := lintegral_le_of_support_subset_contactEvent_log hd
                (first.incidence.atomKind atom) .plus slot slotLegal hT Cv he hsmall
                (initialLinkUpsilon d) hupsilon (chart fixed firstEdge) own F 1 bound support
              rw [one_mul] at tube
              exact tube
          | O =>
              rw [top_angular_O_far (by omega) schedule fwf.linePathWellFormed presentations one
                top_shape fixed_shape kind he _ measurableQ]
              let F := fun theta : AngularVariables d =>
                ENNReal.ofReal (-min (⟪(chart fixed firstEdge).2 - theta.2.2,
                  (theta.2.1 : Velocity d)⟫_ℝ) 0) *
                  Q (topChartO schedule fwf.linePathWellFormed presentations one (chart fixed)
                    firstEdge epsilon theta)
              have pointwise (theta : AngularVariables d) :
                  F theta ≤ (contactEvent (first.incidence.atomKind atom) .minus slot epsilon
                    (initialLinkUpsilon d) T (|Real.log epsilon| ^ Cv) (chart fixed firstEdge)
                    own).indicator 1 theta := by
                have coordinates := topChartO_coordinates schedule fwf.linePathWellFormed
                  presentations one (chart fixed) firstEdge epsilon theta
                obtain ⟨outgoing, time, incoming⟩ := coordinates
                refine chart_integrand_le first fwf.linePathWellFormed family atom onlyAtom P .top
                  sidedEnds tau he hbeta window centers radius speed _ speedCap fixedEnd bondEdge
                  slot fixedSlot bondIsSlot (chart fixed firstEdge) own (farAnchor _ anchorRead)
                  _ .minus theta outgoing ?_ time
                rw [kind]
                exact incoming
              obtain ⟨bound, support⟩ := bound_and_support_of_le_indicator pointwise
              have tube := iterated_lintegral_le_of_support_subset_contactEvent_log hd
                (first.incidence.atomKind atom) .minus slot slotLegal hT Cv he hsmall
                (initialLinkUpsilon d) hupsilon (chart fixed firstEdge) own F 1 bound support
              rw [one_mul] at tube
              exact tube

end

end Boltzmann.HardSphere
