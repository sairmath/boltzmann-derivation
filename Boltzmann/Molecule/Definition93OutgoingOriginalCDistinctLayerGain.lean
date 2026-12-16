module

public import Boltzmann.Molecule.Definition93OutgoingOriginalCutoffProfile
public import Boltzmann.Molecule.Definition93OutgoingOriginalSupportTransport
public import Boltzmann.Molecule.Definition93OutgoingOriginalSignedSource
public import Boltzmann.Molecule.Definition93OutgoingOriginalNormalization
public import Boltzmann.Molecule.Definition93ActualDistinctLayerCOutputSourceGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Different original layers give the original outgoing C source gain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, case (i) for the literal outgoing orientation
F.top(slot)=G.bottom0 with original fixed F.bottom0 and G.bottom1.

The cutoff profile of the SAME original Q is evaluated on the actual
free F retained-bottom source. Its original-domain and strict G-contact
witness, incoming/output speeds and first clock are all derived together
from one original nonzero-Q state. The original layer inequality is passed
unchanged to the proved distinct-layer C-output estimate; there is no
literal (9.22), supplied time window or second-clock selection premise.

The actual free source supplies the cutoff equality only almost everywhere.
Its derived L1 and signed estimate are transported back to the ORIGINAL
retained-bottom kernel using the actual raw G zero/unit-Dirac law, with
the original epsilon factor identified by proved carrier normalizations.
The exact short-window coefficient is added once to the four existing
coefficients. No new analytic estimate or independent volume is used.

Both literal C output slots, arbitrary G kind, every original fixed tuple,
the full original Q and signed original clocks remain. Other orientations,
O-output estimates, physical Delta correspondence, logarithmic closure,
general Proposition 9.3 and Section 6 are not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalCDistinctLayerGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalMiddleLift OutgoingOriginalCutoffProfile
open OutgoingOriginalSupportTransport OrientedTwoAtomCutCarriers
open OutgoingActualFreeFixedEnd
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Different ORIGINAL layers, original all-edge speed support and the
original real domain give genuine original source L1 and the explicit
normalized C-output bound, with no alternative or window premise. -/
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
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C)
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : FixedBottomPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ originalState, |Q originalState| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let last : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations G).bottomEdgeAtSlot 1,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let z₁ := originalFixed first
    let z₇ := originalFixed last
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
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState
            ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed| ≤
        epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) := by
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
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let last : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations G).bottomEdgeAtSlot 1,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let z₁ := originalFixed first
  let z₇ := originalFixed last
  let freeFixed : FixedBottomPhase d free := fun _ => z₁
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
    signedProfile (presentations F) (presentations G) freePresentation
      originalFixed first epsilon Q
  let rawProfile := fun freeState : Definition73AllEdgeRealAssociatedVariables d free =>
    ∫ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift (presentations F) freePresentation originalFixed freeState)
  have hH : Measurable H := measurable_signedProfile (presentations F) (presentations G)
    freePresentation originalFixed first epsilon Q hQ
  have boundH (state : Definition73AllEdgeRealAssociatedVariables d free) : |H state| ≤ B :=
    abs_signedProfile_le (presentations F) (presentations G) freePresentation
      originalFixed first epsilon Q hQ B bound state
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have fixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations fixed_shape freeAtom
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
      (presentations F) (presentations G) freePresentation originalFixed first epsilon
      Q hQ state nonzero
    obtain ⟨outputG, _originalNonzero, _firstInput, _firstOutput, _lastRead,
        firstClock, _secondClock, domain, firstSpeed, secondSpeed, selectedSpeed,
        _strictContact, contactRadius⟩ :=
      exists_original_support_witness data wellFormed F G different exhaustive
        presentations slot bond bondForm uniqueBond firstBond secondBond fixed_shape
        noEmpty freeAtom originalFixed state epsilon tau R
        (fun originalState => ENNReal.ofReal |Q originalState|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    let originalState := (presentations G).updateAllEdgePhaseTimeState
      (originalMiddleLift (presentations F) freePresentation originalFixed state) outputG
    exact ⟨firstSpeed, secondSpeed, selectedSpeed, originalState.2,
      domain, firstClock, contactRadius.le⟩
  have gain :=
    ActualDistinctLayerCOutputSourceGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_C_output
      (M := free) (N := data.incidence) hd2 freeSchedule freePath freePresentations
      one bottomShape fixedShape freeKind slot data.layers tau F G layerDifferent he heOne
      upsilon hupsilon freeFixed z₇ H hH B R hB hR boundH supportH
  have actualAE : H =ᵐ[mu] rawProfile :=
    (signedProfile_ae_eq_actualFree data wellFormed F G different exhaustive
      presentations fixed_shape noEmpty schedule epsilon originalFixed Q hQ).1
  have transported :=
    OutgoingOriginalSignedSource.integrable_iff_and_integral_eq_actualFree_rawG
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed Q hQ
  have originalIntegrable :
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) :=
    transported.1.mpr (gain.1.congr actualAE)
  have originalIntegral :
      (∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed) =
        ∫ state, H state ∂mu := transported.2.trans (integral_congr_ae actualAE).symm
  have originalFactor := OutgoingOriginalNormalization.associatedEpsilonFactor_eq_inv_pow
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

end Boltzmann.Molecule.OutgoingOriginalCDistinctLayerGain
