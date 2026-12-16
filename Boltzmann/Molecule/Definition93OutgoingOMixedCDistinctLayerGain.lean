module

public import Boltzmann.Molecule.Definition93OutgoingOMixedNormalization
public import Boltzmann.Molecule.Definition93OutgoingOMixedSupportTransport
public import Boltzmann.Molecule.Definition93OutgoingOMixedSignedSource
public import Boltzmann.Molecule.Definition93ActualDistinctLayerCOutputSourceGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Original mixed-fixed C-output slice gain for distinct original layers

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79, especially the
final paragraph of case (1) on printed page 79.

The original outgoing bond is F.top(slot)=G.bottom0, with F=C, G=O and
original fixed labels F.bottom0/G.top1. The source is the independently
constructed original raw-bottom kernel after insertion of the native free
second-bottom phase through the literal three-bottom chart. No fixed flag
is moved and the original phase-pair boundary is retained.

One SAME original Q-nonzero witness supplies all three actual free speed
bounds, the original domain, the original F clock and the strict G contact.
The existing distinct-layer C-output theorem supplies the short-window
coefficient exactly once and requires no (9.22) hypothesis. It derives
profile L1, which the exact no-cancellation signed source theorem transports
to genuine original-slice Q integrability and its signed value.

All five existing coefficients, native sphere factors and signed clocks
remain unchanged. No supplied source identity, profile L1, endpoint-speed,
window or ambient-AE premise is added. Global fixed-volume L1, every
physical mixed fiber, unrestricted Delta and full Proposition 9.3 are not
claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedCDistinctLayerGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OutgoingOMixedOriginalMiddleLift OutgoingOMixedCutoffProfile
open OutgoingOMixedSupportTransport OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Different original layers and original speed/domain support give the
unchanged short-plus-four-term gain on the original native mixed slice,
for either literal C output slot. No literal (9.22) premise remains. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layers_C
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (boundary : PhasePoint d × PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ originalState, |Q originalState| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
    let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map bottom
    let z₁ := boundary.1
    let z₇ := boundary.2
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal (tau.1 : ℝ) +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal (tau.1 : ℝ))
    let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal
      ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
        (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) * ENNReal.ofReal (tau.1 : ℝ)
    let Kserial : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal * V.toReal
    let Kcross : ℝ := B * (2 * R) * (tau.1 : ℝ) * sigma.toReal * (2 * R) *
      (2 * (3 + T)) ^ (d - 1)
    let Kshort : ℝ := B * (2 * R) * sigma.toReal * V.toReal
    Integrable Q originalSlice ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState ∂originalSlice| ≤
        epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let freePath := (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let z₁ := boundary.1
  let z₇ := boundary.2
  let freeFixed : FixedBottomPhase d free := fun _ => z₁
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
    signedProfile data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
  have hH : Measurable H := measurable_signedProfile
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond noEmpty freePresentation boundary epsilon Q hQ
  have boundH (state : Definition73AllEdgeRealAssociatedVariables d free) : |H state| ≤ B :=
    abs_signedProfile_le data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty freePresentation boundary epsilon Q hQ B bound state
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have fixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    OrientedTwoAtomFixedEnds.free_output_fixed_iff_bottom_zero
      data wellFormed F G different presentations 1 fixed_shape freeAtom
  have freeKind : free.atomKind freeAtom = .C := by
    have original :
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
      Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).property)
    calc
      _ = data.incidence.atomKind
          (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val :=
        generalCutOutput_atomKind data wellFormed {F} true freeAtom
      _ = data.incidence.atomKind F := congrArg data.incidence.atomKind original
      _ = .C := hC
  have absoluteSupport (originalState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (nonzero : ENNReal.ofReal |Q originalState| ≠ 0) :
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    have originalNonzero : Q originalState ≠ 0 := by
      intro zero
      exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])
    exact support originalState originalNonzero
  have supportH (state : Definition73AllEdgeRealAssociatedVariables d free)
      (nonzero : H state ≠ 0) :
      let zFirst := state.1 (freePresentation.bottomEdgeAtSlot 0)
      let zSecond := state.1 (freePresentation.bottomEdgeAtSlot 1)
      let selected := state.1 (freePresentation.topEdgeAtSlot slot)
      ‖zFirst.2‖ ≤ R ∧ ‖zSecond.2‖ ≤ R ∧ ‖selected.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = state.2 freeAtom ∧
          ‖selected.1 - z₇.1 + times G • (selected.2 - z₇.2)‖ ≤ epsilon := by
    obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond noEmpty freePresentation boundary epsilon Q hQ state nonzero
    obtain ⟨outputG, _originalNonzero, _firstInput, _firstOutput, _lastRead,
        firstClock, _secondClock, domain, firstSpeed, secondSpeed, selectedSpeed,
        _strictContact, contactRadius⟩ :=
      exists_original_support_witness data wellFormed F G different exhaustive
        presentations slot bond bondForm uniqueBond firstBond secondBond hO
        noEmpty freeAtom boundary state epsilon tau R
        (fun originalState => ENNReal.ofReal |Q originalState|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    let originalState := (presentations G).updateAllEdgePhaseTimeState
      (originalMiddleLift data wellFormed F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty freePresentation boundary state) outputG
    exact ⟨firstSpeed, secondSpeed, selectedSpeed, originalState.2,
      domain, firstClock, contactRadius.le⟩
  have gain :=
    ActualDistinctLayerCOutputSourceGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_C_output
      (M := free) (N := data.incidence) hd2 freeSchedule freePath freePresentations
      one bottomShape fixedShape freeKind slot data.layers tau F G layerDifferent he heOne
      upsilon hupsilon freeFixed z₇ H hH B R hB hR boundH supportH
  have transported :=
    OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon boundary Q hQ
  have originalIntegrable : Integrable Q originalSlice := transported.1.mpr gain.1
  have originalIntegral : (∫ state, Q state ∂originalSlice) = ∫ state, H state ∂mu :=
    transported.2.1
  have originalFactor := OutgoingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty epsilon
  have freeFactor := ActualOneFixedBottomNormalization.associatedEpsilonFactor_eq_inv_pow
    (d := d) freeSchedule freePresentations one freePath bottomShape fixedShape epsilon
  have sameFactor : definition73AssociatedEpsilonFactor d free epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    freeFactor.trans originalFactor.symm
  refine ⟨originalIntegrable, ?_⟩
  have estimate := gain.2
  rw [sameFactor] at estimate
  rw [originalIntegral]
  exact estimate

end

end Boltzmann.Molecule.OutgoingOMixedCDistinctLayerGain
