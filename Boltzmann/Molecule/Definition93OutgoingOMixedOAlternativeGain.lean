module

public import Boltzmann.Molecule.Definition93OutgoingOMixedSignedSource
public import Boltzmann.Molecule.Definition93OutgoingOMixedSupportTransport
public import Boltzmann.Molecule.Definition93OutgoingOMixedNormalization
public import Boltzmann.Molecule.Definition93ActualOOutputOriginalAlternativeSourceGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Original mixed-boundary gain for the legal O second output

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. The original fixed ends remain F.bottom0 and G.top1,
the bond is F.top1=G.bottom0, and both F and G have kind O.

The source is the independently constructed original raw-bottom kernel
following the native second-phase volume in the literal three-bottom chart.
Its actual free-F cutoff profile retains the SAME original Q and original
raw G kernel. One nonzero absolute-fiber witness gives all original speeds,
the original time domain and the literal original clock alternative, with
G.top1 read from the actual O output rather than an arbitrary-state identity.

The existing legal O output estimate supplies profile L1 and its unchanged
three coefficients. The exact signed source transport then gives genuine
original-slice L1, and the literal mixed/free normalizations give the bound.
No profile support, L1, source-law or alignment premise is supplied. This
is a native mixed-boundary slice result, whose original joint interpretation
has been separately proved; it asserts neither every physical mixed fiber
nor unrestricted Delta or all Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedOAlternativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open OutgoingOMixedOriginalMiddleLift OutgoingOMixedCutoffProfile
open OutgoingOMixedSupportTransport
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Original mixed-boundary support and the original clock alternative give
native-slice L1 and the unchanged legal O second-output gain. -/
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
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    (hOG : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (boundary : PhasePoint d × PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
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
    Integrable Q originalSlice ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState ∂originalSlice| ≤
        epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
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
  let z₁ := boundary.1
  let z₇ := boundary.2
  let freeFixed : FixedBottomPhase d free := fun _ => z₁
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
    signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
  have hH : Measurable H := measurable_signedProfile
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
    noEmpty freePresentation boundary epsilon Q hQ
  have profileBound (state : Definition73AllEdgeRealAssociatedVariables d free) :
      |H state| ≤ B := abs_signedProfile_le
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
    noEmpty freePresentation boundary epsilon Q hQ B bound state
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have freeFixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations 1 fixed_shape freeAtom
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
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
      noEmpty freePresentation boundary epsilon Q hQ state nonzero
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
        presentations 1 bond bondForm uniqueBond firstBond secondBond hOG
        noEmpty freeAtom boundary state epsilon tau R
        (fun original => ENNReal.ofReal |Q original|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    let originalState := (presentations G).updateAllEdgePhaseTimeState
      (originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state) outputG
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
  have transport := OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
    data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon boundary Q hQ
  have originalIntegrable : Integrable Q originalSlice := transport.1.mpr gain.1
  have signedIdentity : (∫ originalState, Q originalState ∂originalSlice) =
      ∫ state, H state ∂mu := transport.2.1
  have factor : definition73AssociatedEpsilonFactor d data.incidence epsilon =
      definition73AssociatedEpsilonFactor d free epsilon :=
    (OutgoingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow d
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty epsilon).trans
        (ActualOneFixedBottomNormalization.associatedEpsilonFactor_eq_inv_pow
          (d := d) freeSchedule freePresentations one freeWF.linePathWellFormed
          bottomShape freeFixedShape epsilon).symm
  refine ⟨originalIntegrable, ?_⟩
  calc
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ originalState, Q originalState ∂originalSlice| =
        |definition73AssociatedEpsilonFactor d free epsilon * ∫ state, H state ∂mu| := by
      rw [factor, signedIdentity]
    _ ≤ _ := gain.2

end

end Boltzmann.Molecule.OutgoingOMixedOAlternativeGain
