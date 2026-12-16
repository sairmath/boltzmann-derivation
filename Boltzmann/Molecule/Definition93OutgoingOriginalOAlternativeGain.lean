module

public import Boltzmann.Molecule.Definition93OutgoingOriginalCutoffProfile
public import Boltzmann.Molecule.Definition93OutgoingOriginalSupportTransport
public import Boltzmann.Molecule.Definition93OutgoingOriginalSignedSource
public import Boltzmann.Molecule.Definition93OutgoingOriginalNormalization
public import Boltzmann.Molecule.Definition93ActualOOutputOriginalAlternativeSourceGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Original outgoing source gain for the legal O second output

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. The literal original bond is F.top1=G.bottom0,
F has kind O, and the original fixed ends are F.bottom0 and G.bottom1.

The measurable first-phase equality cutoff retains the SAME original Q
inside the actual original G kernel. One nonzero absolute-fiber witness
transports the original all-edge speed support, original time domain and
literal (9.22) to the already proved legal O output estimate. Its actual
source-AE second-output identity is used only by that existing estimate,
never asserted on arbitrary raw states here.

The actual zero/unit-Dirac G law gives genuine ORIGINAL Q integrability
from the integrable free-source profile. Signed source transport and the
literal original/free prefactors then give exactly the existing O gain
coefficient. No profile support, L1, contact, source-law or alignment
premise is supplied. This covers only the stated bottom-fixed orientation,
not arbitrary O slots, physical Delta, all Proposition 9.3 or Section 6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalOAlternativeGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OrientedTwoAtomCutCarriers OutgoingActualFreeFixedEnd
open OutgoingOriginalMiddleLift OutgoingOriginalCutoffProfile
open OutgoingOriginalSupportTransport
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Original support and the literal original clock alternative imply
genuine original-source L1 and the unchanged legal O second-output gain,
for every supplied original fixed-bottom tuple. -/
theorem integrable_and_abs_normalizedIntegral_le_original_alternative_O
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : FixedBottomPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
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
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
    let Khigh : ℝ≥0∞ := c *
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
    let Khalf : ℝ≥0∞ := c *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
      ENNReal.ofReal (tau.1 : ℝ) * sigma
    let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
      (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState
            ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed| ≤
        epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) := by
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let freeWF := generalCutOutputData_wellFormed data wellFormed {F} true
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
  let rawProfile := fun state : Definition73AllEdgeRealAssociatedVariables d free =>
    ∫ original, Q original ∂(presentations G).definition73RawAtomStateKernel epsilon
      (originalMiddleLift (presentations F) freePresentation originalFixed state)
  have hH : Measurable H := measurable_signedProfile (presentations F) (presentations G)
    freePresentation originalFixed first epsilon Q hQ
  have profileBound (state : Definition73AllEdgeRealAssociatedVariables d free) :
      |H state| ≤ B := abs_signedProfile_le (presentations F) (presentations G)
    freePresentation originalFixed first epsilon Q hQ B bound state
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have freeFixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations fixed_shape freeAtom
  have kindO : free.atomKind freeAtom = .O := by
    rw [generalCutOutput_atomKind]
    have original :
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
      Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).property)
    exact (congrArg data.incidence.atomKind original).trans hO
  have supportH (state : Definition73AllEdgeRealAssociatedVariables d free)
      (nonzero : H state ≠ 0) :
      let firstPhase := state.1 (freePresentation.bottomEdgeAtSlot 0)
      let selected := state.1 (freePresentation.topEdgeAtSlot 1)
      ‖selected.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = state.2 freeAtom ∧
          (epsilon ^ (1 - upsilon) ≤
              max ‖firstPhase.1 - z₇.1‖ ‖firstPhase.2 - z₇.2‖ ∨
            epsilon ^ upsilon ≤ |times F - times G|) ∧
          ‖selected.1 - z₇.1 + times G • (selected.2 - z₇.2)‖ ≤ epsilon := by
    obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
      (presentations F) (presentations G) freePresentation originalFixed first
      epsilon Q hQ state nonzero
    have absoluteSupport (original : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (absNonzero : ENNReal.ofReal |Q original| ≠ 0) :
        (∀ edge : data.incidence.Edge, ‖(original.1 edge).2‖ ≤ R) ∧
          original.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
      have originalNonzero : Q original ≠ 0 := by
        intro zero
        exact absNonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])
      exact ⟨(support original originalNonzero).1, (support original originalNonzero).2.1⟩
    obtain ⟨outputG, originalNonzero, incomingRead, _outputRead, lastRead,
        firstClock, _secondClock, domain, _firstSpeed, _secondSpeed,
        selectedSpeed, _strictContact, contactRadius⟩ :=
      exists_original_support_witness data wellFormed F G different exhaustive
        presentations 1 bond bondForm uniqueBond firstBond secondBond fixed_shape
        noEmpty freeAtom originalFixed state epsilon tau R
        (fun original => ENNReal.ofReal |Q original|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    let originalState := (presentations G).updateAllEdgePhaseTimeState
      (originalMiddleLift (presentations F) freePresentation originalFixed state) outputG
    have originalQNonzero : Q originalState ≠ 0 := by
      intro zero
      apply originalNonzero
      change ENNReal.ofReal |Q originalState| = 0
      exact (congrArg (fun value : ℝ => ENNReal.ofReal |value|) zero).trans
        (by simp only [abs_zero, ENNReal.ofReal_zero])
    have firstRead : originalState.1 ((presentations F).bottomEdgeAtSlot 0) =
        state.1 (freePresentation.bottomEdgeAtSlot 0) := congrArg Prod.fst incomingRead
    have alternative := (support originalState originalQNonzero).2.2
    rw [firstRead, lastRead] at alternative
    exact ⟨selectedSpeed, originalState.2, domain, firstClock, alternative, contactRadius.le⟩
  have gain :=
    ActualOOutputOriginalAlternativeSourceGain.integrable_and_abs_normalizedIntegral_le_original_alternative_O_output
      (M := free) (N := data.incidence) hd2 freeSchedule freeWF.linePathWellFormed
      freePresentations one bottomShape freeFixedShape kindO data.layers tau F G
      he heOne upsilon hupsilon freeFixed z₇ H hH B R hB hR profileBound supportH
  have profileAE : H =ᵐ[mu] rawProfile :=
    (signedProfile_ae_eq_actualFree data wellFormed F G different exhaustive
      presentations fixed_shape noEmpty schedule epsilon originalFixed Q hQ).1
  have transport := OutgoingOriginalSignedSource.integrable_iff_and_integral_eq_actualFree_rawG
    data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed Q hQ
  have originalIntegrable :
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) :=
    transport.1.mpr (gain.1.congr profileAE)
  have signedIdentity :
      (∫ originalState, Q originalState
        ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed) =
      ∫ state, H state ∂mu :=
    transport.2.trans (integral_congr_ae profileAE).symm
  have factor : definition73AssociatedEpsilonFactor d data.incidence epsilon =
      definition73AssociatedEpsilonFactor d free epsilon :=
    (OutgoingOriginalNormalization.associatedEpsilonFactor_eq_inv_pow d
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty epsilon).trans
        (ActualOneFixedBottomNormalization.associatedEpsilonFactor_eq_inv_pow
          (d := d) freeSchedule freePresentations one freeWF.linePathWellFormed
          bottomShape freeFixedShape epsilon).symm
  refine ⟨originalIntegrable, ?_⟩
  calc
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ originalState, Q originalState
          ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed| =
        |definition73AssociatedEpsilonFactor d free epsilon * ∫ state, H state ∂mu| := by
      rw [factor, signedIdentity]
    _ ≤ _ := gain.2

end

end Boltzmann.Molecule.OutgoingOriginalOAlternativeGain
