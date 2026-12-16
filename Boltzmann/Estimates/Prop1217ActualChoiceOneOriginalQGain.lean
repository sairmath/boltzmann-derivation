module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNativeJointSource
public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadPhysicalGain
public import Boltzmann.Molecule.OriginalPaperBoxBorelIntegration
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition83GeneralCutParent
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The same original signed Q through its actual Choice1 head

The original paper box produces L1. Each genuine original rest fiber is
zero or a unit Dirac, so its real conditional test is measurable and keeps
the original amplitude. A measurable native-contact indicator permits
pointwise use of the actual readback law. It equals one almost everywhere
under the independently constructed native source; the signed integral
and all observations remain those of the same original Q.

Every native box center is read from the actual original edge supplying
that cut phase. Every complementary center is read from the same original
descendant-prefix frontier edge. No box is enlarged and no empty line or
normal tail is omitted. The finite complement-box volume is derived from
these actual fiber readers, not from the rest kernel's mass bound.

The resulting normalized bound explicitly retains the original/native
epsilon-factor ratio and both spectator costs. Paying that ratio by the
remaining actual normal Run is a later operation-tree obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutAnchors RawIncidence.OvSegment.GeneralCutParent
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualNativeFreeSpine TerminalFixedLine IntermediateRegularSource
open Boltzmann.Estimates.ActualWholePairStrongCloseGain
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def whole_original_edge
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (edge : (generalCutData data wf A).incidence.Edge) : data.incidence.Edge :=
  if star : edge ∈ (generalCutData data wf A).incidence.starEdges then
    (generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic A ⟨edge, star⟩).val
  else
    match generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic A
      ⟨edge, ((generalCutData data wf A).incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩ with
    | Sum.inl original => original.val
    | Sum.inr block => (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic A block.1).val.val

private theorem whole_original_edge_phase
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (phase : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : (generalCutData data wf A).incidence.Edge) :
    generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d phase edge =
      phase (whole_original_edge data wf A edge) := by
  by_cases star : edge ∈ (generalCutData data wf A).incidence.starEdges
  · rw [whole_original_edge, dite_eq_left star]
    exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic A d phase ⟨edge, star⟩
  · rw [whole_original_edge, dite_eq_right star]
    have evaluate := generalCutPhaseReader_fixed wf.linePathWellFormed wf.parentAcyclic A d phase
      ⟨edge, ((generalCutData data wf A).incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    rw [evaluate]
    cases generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic A
      ⟨edge, ((generalCutData data wf A).incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩ <;> rfl

/-- The actual original star/inherited-fixed/anchor-bond supplying this
native phase, before any test or source point is chosen. -/
def q1217ActualChoiceOneOriginalEdge
    (data : MoleculeData) (wf : data.WellFormed) (n n' : data.incidence.Atom)
    (edge : (generalCutOutputData data wf {n, n'} true).incidence.Edge) : data.incidence.Edge :=
  whole_original_edge data wf {n, n'} (generalCutOutputEdgeEquiv data wf {n, n'} true edge).val

private theorem actual_original_edge_phase
    (data : MoleculeData) (wf : data.WellFormed) (n n' : data.incidence.Atom)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf {n, n'} true).incidence.Edge) :
    (q1217ActualOutputState data wf {n, n'} true d state).1 edge =
      state.1 (q1217ActualChoiceOneOriginalEdge data wf n n' edge) :=
  whole_original_edge_phase data wf {n, n'} state.1
    (generalCutOutputEdgeEquiv data wf {n, n'} true edge).val

private theorem actual_output_time_domain
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (q1217ActualOutputState data wf A true d state).2 ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData data wf A true).layers tau := by
  have whole : state.2 ∈ definition73RealAssociatedTimeDomain (generalCutData data wf A).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    have chain := generalCutRaw_parent_original_transGen wf.linePathWellFormed wf.parentAcyclic
      A parent child relation
    clear relation
    induction chain with
    | single step => exact domain.2 _ _ step
    | tail _ step ih => exact (domain.2 _ _ step).trans ih
  exact (generalCutOutputRealization data wf A true).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau state.2 whole

private def complement_box
    (data : MoleculeData) (wf : data.WellFormed) (n n' : data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (centers : data.incidence.Edge → Position d) (radius : ℝ) :
    Set ({line : data.incidence.Line //
      line ∉ Set.range (outputOldLine data wf {n, n'} true)} → PhasePoint d) :=
  Set.pi Set.univ (fun line =>
    Metric.closedBall (centers (schedule.definition73ScheduledFrontierEdges wf.linePathWellFormed p
      ((schedule.indexOf n).val + 1) (Nat.succ_le_of_lt (schedule.indexOf n).isLt) line.val)) radius ×ˢ
      Metric.closedBall (0 : Velocity d) radius)

/-- Full volume of the literal original complementary frontier boxes.
No normalization or unit-mass assertion about this volume is made. -/
def q1217ActualChoiceOneOriginalQBoxMass
    (data : MoleculeData) (wf : data.WellFormed) (n n' : data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (centers : data.incidence.Edge → Position d) (radius : ℝ) : ℝ≥0∞ :=
  volume (complement_box data wf n n' schedule p d centers radius)

private theorem pair_bond_at_every_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (form : data.incidence.edgeForm bond = .bond) :
    ∀ atom : data.incidence.Atom, ∃ side, data.incidence.EdgeAtAtomOnSide atom side bond := by
  obtain ⟨first, second, _different, allAtoms, _pairBond, _firstDegree, _secondDegree⟩ := shape
  let certified : data.incidence.BondEdge := ⟨bond, form⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive : ∀ atom : data.incidence.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset data.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have firstAt : ∃ side, data.incidence.EdgeAtAtomOnSide first side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
      · exact False.elim (different (parent.trans child.symm))
  have secondAt : ∃ side, data.incidence.EdgeAtAtomOnSide second side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact False.elim (different (parent.trans child.symm))
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
  intro atom
  rcases exhaustive atom with same | same
  · exact same.symm ▸ firstAt
  · exact same.symm ▸ secondAt

private theorem pair_bonds_same_component
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (bond other : data.incidence.Edge)
    (form : data.incidence.edgeForm bond = .bond)
    (otherForm : data.incidence.edgeForm other = .bond) :
    data.incidence.moleculeComponentOfEdge other = data.incidence.moleculeComponentOfEdge bond := by
  let certified : data.incidence.BondEdge := ⟨other, otherForm⟩
  obtain ⟨side, bondAt⟩ := pair_bond_at_every_atom data wf shape bond form
    (wf.bondOrientation.parentAtom certified)
  exact (data.incidence.moleculeComponentOfEdge_eq_iff other bond).mpr
    (Relation.EqvGen.rel _ _ ⟨wf.bondOrientation.parentAtom certified, .bottom, side,
      (wf.bondOrientation.parentVia_endpoints certified).2.1, bondAt⟩)

/-- Real conditional Q with a measurable true-native-contact cutoff.
The cutoff is one almost everywhere under the actual native source. -/
def q1217ActualChoiceOneConditionalOriginalQ
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments) (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) :
    ({line : data.incidence.Line // line ∉ Set.range (outputOldLine data wf {n, n'} true)} →
      PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} true).incidence → ℝ :=
  let nativeP := generalCutOutputBranchPresentationFamily data wf {n, n'} true
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {n, n'} p)
  let contact : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf {n, n'} true).incidence) := {native | ∀ atom,
    native ∈ (nativeP atom).definition73RegularContactStateSet epsilon}
  fun point => contact.indicator
    (fun native => ∫ original, Q original
      ∂q1217ActualChoiceOneRestKernel data wf noTwo n n' primitive schedule p epsilon
        (point.1, native)) point.2

/-- Original paper support produces L1 and an exact signed conditional
formula, followed by the actual strong-head gain and BOTH literal spectator
costs. The epsilon-factor ratio is retained for the later normal-tail Run. -/
theorem q1217_actual_choice_one_original_q_gain
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (dimension : 2 ≤ d)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (D : N.data.incidence.SplittingData d)
    (n n' : N.data.incidence.Atom)
    (primitive : N.data.incidence.PrimitivePair N.data.layers n n')
    (R : N.data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (cell : Set (Definition94Variables d N.data.incidence))
    (point : Definition94Variables d N.data.incidence) (pointMember : point ∈ cell)
    (certificate : N.data.incidence.ActualUniformStrongPairPorts D cell n n')
    (physical : ∀ z ∈ cell, ∀ e f : N.data.incidence.Edge,
      N.data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (small : D.eps ≤ 1) {L : ℝ} (large : 0 < L)
    (tau : PositiveLayerWidth) (centers : N.data.incidence.Edge → Position d)
    (Cstar B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d N.data.incidence → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : N.data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain N.data.layers tau)
    (cellSupport : ∀ state, Q state ≠ 0 → state ∈ cell) :
    let F := generalCutOutputData N.data N.wellFormed {n, n'} true
    let wfF := generalCutOutputData_wellFormed N.data N.wellFormed {n, n'} true
    let nativeCenters := fun edge : F.incidence.Edge =>
      centers (q1217ActualChoiceOneOriginalEdge N.data N.wellFormed n n' edge)
    let p := canonicalFamily N.wellFormed
    Integrable Q (actualSource N.data N.wellFormed d D.eps) ∧
    ∃ schedule : N.data.incidence.Definition73AtomLinearization,
      R.steps.head? = some (Finset.univ, {n, n'}) ∧
      (∀ atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
        atom ∈ N.data.incidence.descendantsIn Finset.univ n) ∧
      let Rest := {line : N.data.incidence.Line //
        line ∉ Set.range (outputOldLine N.data N.wellFormed {n, n'} true)} → PhasePoint d
      let Native := Definition73AllEdgeRealAssociatedVariables d F.incidence
      let test := q1217ActualChoiceOneConditionalOriginalQ N.data N.wellFormed noTwo n n'
        primitive schedule p d D.eps Q
      Measurable test ∧
      Integrable test ((volume : Measure Rest).prod (actualSource F wfF d D.eps)) ∧
      (∀ spectators : Rest, Integrable (fun native : Native => test (spectators, native))
        (actualSource F wfF d D.eps)) ∧
      (∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps) =
        ∫ spectators : Rest, ∫ native : Native, test (spectators, native)
          ∂actualSource F wfF d D.eps ∧
      q1217ActualChoiceOneOriginalQBoxMass N.data N.wellFormed n n' schedule p d centers (L ^ Cstar) < ⊤ ∧
      ∃ bond : F.incidence.Edge, F.incidence.edgeForm bond = .bond ∧
        |definition73AssociatedEpsilonFactor d N.data.incidence D.eps *
          ∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps| ≤
          (definition73AssociatedEpsilonFactor d N.data.incidence D.eps /
            definition73AssociatedEpsilonFactor d F.incidence D.eps) *
          (pairGainCoefficient d D.eps L tau Cstar (upsilon d) B *
            (spectatorBoxMass F d D.eps L Cstar nativeCenters bond).toReal) *
          (q1217ActualChoiceOneOriginalQBoxMass N.data N.wellFormed n n' schedule p d centers
            (L ^ Cstar)).toReal := by
  intro F wfF nativeCenters p
  have nonnegativeB : 0 ≤ B :=
    (abs_nonneg (Q (fun _ => 0, fun _ => 0))).trans (bound _)
  have originalL1 : Integrable Q (actualSource N.data N.wellFormed d D.eps) :=
    OriginalPaperBoxBorelIntegration.integrable_scheduledRegularJointMeasure_of_original_phase_box
      d N.data.incidence (canonicalSchedule N.wellFormed) N.wellFormed.linePathWellFormed p D.eps
      N.data.layers tau centers (L ^ Cstar) B Q measurableQ bound
      (fun state nonzero => ⟨(support state nonzero).2,
        fun edge => ((support state nonzero).1 edge).1,
        fun edge => ((support state nonzero).1 edge).2⟩)
  obtain ⟨_volume, schedule, sameHead, prefixOrder, finite, _mass, _fibers, readSupport, joint⟩ :=
    q1217_actual_choice_one_native_joint_source M N sourceForests trace regular full noTwo n n' primitive
      R head p (show 0 < d by omega) D.eps_pos
  let Rest := {line : N.data.incidence.Line //
    line ∉ Set.range (outputOldLine N.data N.wellFormed {n, n'} true)} → PhasePoint d
  let Native := Definition73AllEdgeRealAssociatedVariables d F.incidence
  let State := Definition73AllEdgeRealAssociatedVariables d N.data.incidence
  let rest := q1217ActualChoiceOneRestKernel N.data N.wellFormed noTwo n n' primitive schedule p D.eps (d := d)
  let test := q1217ActualChoiceOneConditionalOriginalQ N.data N.wellFormed noTwo n n'
    primitive schedule p d D.eps Q
  let nativeP := generalCutOutputBranchPresentationFamily N.data N.wellFormed {n, n'} true
    (generalCutOriginalBranchPresentationFamily N.wellFormed.linePathWellFormed
      N.wellFormed.parentAcyclic {n, n'} p)
  let contact : Set Native := {native | ∀ atom,
    native ∈ (nativeP atom).definition73RegularContactStateSet D.eps}
  let muNative := actualSource F wfF d D.eps
  let mu := (volume : Measure Rest).prod muNative
  let index := schedule.indexOf n
  let oldLine := outputOldLine N.data N.wellFormed {n, n'} true
  let chart := definition73SelectedLinePhaseMeasurableEquiv (d := d) oldLine
    (q1217_actual_choice_one_outputOldLine_injective N.data N.wellFormed noTwo n n' primitive)
  let top := fun native : Native =>
    fun line => native.1 (wfF.linePathWellFormed.lineEnds.topEndOf line).val
  let assemble := fun nativeTop spectators => chart.symm (nativeTop, spectators)
  letI : IsFiniteKernel rest := finite
  letI : SigmaFinite muNative :=
    (canonicalSchedule wfF).sigmaFinite_definition73ScheduledRegularJointMeasure
      wfF.linePathWellFormed (canonicalFamily wfF) D.eps
  letI : SigmaFinite (volume : Measure Rest) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have contactMeasurable : MeasurableSet contact := by
    simp only [contact, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (nativeP atom).measurableSet_definition73RegularContactStateSet D.eps
  have contactAE : ∀ᵐ native ∂muNative, native ∈ contact := by
    have regularNative := (canonicalSchedule wfF).ae_definition73ScheduledRegularJointMeasure_contact (d := d)
      wfF.linePathWellFormed nativeP D.eps
    have same := (canonicalSchedule wfF).definition73ScheduledRegularJointMeasure_eq_of_choices (d := d)
      (canonicalSchedule wfF) wfF.linePathWellFormed nativeP (canonicalFamily wfF) D.eps
    rw [same] at regularNative
    exact regularNative
  have rawMeasurable : Measurable (fun pair : Rest × Native => ∫ original, Q original ∂rest pair) :=
    (measurableQ.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have testMeasurable : Measurable test := by
    change Measurable ((Prod.snd ⁻¹' contact).indicator
      (fun pair : Rest × Native => ∫ original, Q original ∂rest pair))
    exact rawMeasurable.indicator (contactMeasurable.preimage measurable_snd)
  have testEq (pair : Rest × Native) : test pair =
      contact.indicator (fun native : Native => ∫ original : State, Q original
        ∂rest (pair.1, native)) pair.2 := rfl
  have actualFiber (pair : Rest × Native) :
      rest pair = 0 ∨ ∃ original : State,
        (∀ atom, original ∈ (p atom).definition73RegularContactStateSet D.eps) ∧
        (fun line => original.1 (schedule.definition73ScheduledFrontierEdges
          N.wellFormed.linePathWellFormed p (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)) =
            assemble (top pair.2) pair.1 ∧
        rest pair = Measure.dirac original :=
    q1217_actual_intermediate_zero_or_dirac schedule N.wellFormed.linePathWellFormed p D.eps_pos
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) (assemble (top pair.2) pair.1)
  have testTransform (pair : Rest × Native) (nativeContact : pair.2 ∈ contact)
      (transform : ℝ → ℝ≥0∞) (zeroTransform : transform 0 = 0) :
      transform (test pair) = ∫⁻ original, transform (Q original) ∂rest pair := by
    change transform (contact.indicator
      (fun native => ∫ original, Q original ∂rest (pair.1, native)) pair.2) = _
    rw [Set.indicator_of_mem nativeContact]
    rcases actualFiber pair with zero | ⟨original, _contact, _frontier, dirac⟩
    · rw [zero, integral_zero_measure, lintegral_zero_measure, zeroTransform]
    · rw [dirac, integral_dirac, lintegral_dirac]
  have transformedJoint (transform : ℝ → ℝ≥0∞) (measurableTransform : Measurable transform)
      (zeroTransform : transform 0 = 0) :
      (∫⁻ original, transform (Q original) ∂actualSource N.data N.wellFormed d D.eps) =
        ∫⁻ pair : Rest × Native, transform (test pair) ∂mu := by
    have original := joint (fun pair => transform (Q pair.1))
      (measurableTransform.comp (measurableQ.comp measurable_fst))
    have innerMeasurable := measurableTransform.comp testMeasurable
    change _ = ∫⁻ pair : Rest × Native, transform (test pair)
      ∂(volume : Measure Rest).prod muNative
    rw [lintegral_prod (fun pair : Rest × Native => transform (test pair))
      innerMeasurable.aemeasurable]
    refine original.trans ?_
    change (∫⁻ spectators : Rest, ∫⁻ native : Native, ∫⁻ original : State,
      transform (Q original) ∂rest (spectators, native) ∂muNative) =
        ∫⁻ spectators : Rest, ∫⁻ native : Native, transform (test (spectators, native)) ∂muNative
    apply lintegral_congr
    intro spectators
    apply lintegral_congr_ae
    filter_upwards [contactAE] with native nativeContact
    exact (testTransform (spectators, native) nativeContact transform zeroTransform).symm
  have absJoint := transformedJoint (fun x => ENNReal.ofReal |x|)
    (measurable_id.abs.ennreal_ofReal) (by simp)
  have testL1 : Integrable test mu := by
    refine ⟨testMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have originalNorm : (∫⁻ original, ENNReal.ofReal |Q original|
        ∂actualSource N.data N.wellFormed d D.eps) < ∞ := by
      simpa only [Real.norm_eq_abs] using
        (hasFiniteIntegral_iff_norm Q).mp originalL1.hasFiniteIntegral
    simpa only [Real.norm_eq_abs] using (absJoint ▸ originalNorm)
  have signedJoint : (∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps) =
      ∫ pair : Rest × Native, test pair ∂mu := by
    have positive := transformedJoint ENNReal.ofReal measurable_id.ennreal_ofReal (by simp)
    have negative := transformedJoint (fun x => ENNReal.ofReal (-x))
      (measurable_id.neg.ennreal_ofReal) (by simp)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part originalL1,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part testL1, positive, negative]
  have signedFubini : (∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps) =
      ∫ spectators : Rest, ∫ native : Native, test (spectators, native) ∂muNative :=
    signedJoint.trans (integral_prod test testL1)
  have nonzeroFiber (pair : Rest × Native) (nonzero : test pair ≠ 0) :
      ∃ original : State, Q original ≠ 0 ∧
        q1217ActualOutputState N.data N.wellFormed {n, n'} true d original = pair.2 ∧
        (fun line => original.1 (schedule.definition73ScheduledFrontierEdges
          N.wellFormed.linePathWellFormed p (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)) =
            assemble (top pair.2) pair.1 := by
    have nativeContact : pair.2 ∈ contact := by
      by_contra absent
      exact nonzero (by
        rw [testEq]
        exact Set.indicator_of_notMem absent _)
    rcases actualFiber pair with zero | ⟨original, _originalContact, frontier, dirac⟩
    · exact False.elim (nonzero (by
        rw [testEq]
        rw [Set.indicator_of_mem nativeContact, zero, integral_zero_measure]))
    · have same := readSupport pair.1 pair.2 nativeContact
      change ∀ᵐ state ∂rest pair, _ at same
      rw [dirac] at same
      simp only [ae_dirac_eq, Filter.eventually_pure] at same
      have qNonzero : Q original ≠ 0 := by
        have value : test pair = Q original := by
          rw [testEq]
          rw [Set.indicator_of_mem nativeContact, dirac, integral_dirac]
        exact value ▸ nonzero
      exact ⟨original, qNonzero, same.2, frontier⟩
  have testBound (pair : Rest × Native) : |test pair| ≤ B := by
    rw [testEq]
    by_cases nativeContact : pair.2 ∈ contact
    ·
      rw [Set.indicator_of_mem nativeContact]
      rcases actualFiber pair with zero | ⟨original, _contact, _frontier, dirac⟩
      · rw [zero, integral_zero_measure, abs_zero]
        exact nonnegativeB
      · rw [dirac, integral_dirac]
        exact bound original
    ·
      rw [Set.indicator_of_notMem nativeContact, abs_zero]
      exact nonnegativeB
  let box := complement_box N.data N.wellFormed n n' schedule p d centers (L ^ Cstar)
  have boxCompact : IsCompact box :=
    isCompact_univ_pi fun line =>
      (isCompact_closedBall _ _).prod (isCompact_closedBall (0 : Velocity d) (L ^ Cstar))
  have boxMeasurable : MeasurableSet box := boxCompact.measurableSet
  have boxFinite : (volume : Measure Rest) box < ⊤ := boxCompact.measure_lt_top
  have inBox (spectators : Rest) (native : Native) (nonzero : test (spectators, native) ≠ 0) :
      spectators ∈ box := by
    obtain ⟨original, qNonzero, _read, frontier⟩ := nonzeroFiber (spectators, native) nonzero
    have complement := congrArg Prod.snd (chart.apply_symm_apply (top native, spectators))
    change (fun line : {line : N.data.incidence.Line // line ∉ Set.range oldLine} =>
      assemble (top native) spectators line.val) = spectators at complement
    intro line _
    have clockRead := congrFun frontier line.val
    have phaseRead : spectators line = original.1
        (schedule.definition73ScheduledFrontierEdges N.wellFormed.linePathWellFormed p
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line.val) :=
      (congrFun complement line).symm.trans clockRead.symm
    change spectators line ∈ Metric.closedBall _ (L ^ Cstar) ×ˢ Metric.closedBall (0 : Velocity d) (L ^ Cstar)
    rw [phaseRead]
    have bounds := (support original qNonzero).1
      (schedule.definition73ScheduledFrontierEdges N.wellFormed.linePathWellFormed p
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) line.val)
    exact ⟨Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using bounds.1),
      Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm, sub_zero] using bounds.2)⟩
  obtain ⟨_head, _wf, _full, _regular, _noTwo, _epsilon, _clocks, _readers, _emptyAllocation,
    _nativeN, _nativeN', _oldFirst, _oldLast, _oldNativeFirst, _oldNativeLast, bond,
    _firstRead, _lastRead, _firstPortRead, _lastPortRead, _firstOwner, _lastOwner,
    _different, _nativePair, whole44, _nativeOwner, _nativeOwner', _nativeFree, _nativeFree',
    _nativeRegular, _nativeRegular', _nativeAfter, bondForm, _firstPhase, _lastPhase,
    _nearX, _nearV, _isolatedFirst, _isolatedLast⟩ :=
    q1217_actual_choice_one_head_carrier N.data N.wellFormed regular full noTwo
      (q1217PhysicalStateData D point) n n' R head (certificate.atState point pointMember)
      (physical point pointMember)
  let K := pairGainCoefficient d D.eps L tau Cstar (upsilon d) B *
    (spectatorBoxMass F d D.eps L Cstar nativeCenters bond).toReal
  have sectionEstimate (spectators : Rest) :
      Integrable (fun native : Native => test (spectators, native)) muNative ∧
      |definition73AssociatedEpsilonFactor d F.incidence D.eps *
        ∫ native : Native, test (spectators, native) ∂muNative| ≤ K := by
    have hSection : Measurable (fun native : Native => test (spectators, native)) :=
      testMeasurable.comp (measurable_const.prodMk measurable_id)
    have sectionSupport (native : Native) (nonzero : test (spectators, native) ≠ 0) :
        (∀ edge : F.incidence.Edge, ‖(native.1 edge).1 - nativeCenters edge‖ ≤ L ^ Cstar ∧
          ‖(native.1 edge).2‖ ≤ L ^ Cstar) ∧
        native.2 ∈ definition73RealAssociatedTimeDomain F.layers tau := by
      obtain ⟨original, qNonzero, read, _frontier⟩ := nonzeroFiber (spectators, native) nonzero
      change q1217ActualOutputState N.data N.wellFormed {n, n'} true d original = native at read
      rw [← read]
      constructor
      · intro edge
        rw [actual_original_edge_phase]
        exact (support original qNonzero).1 _
      · exact actual_output_time_domain N.data N.wellFormed {n, n'} tau original
          (support original qNonzero).2
    have sectionCell (native : Native) (nonzero : test (spectators, native) ≠ 0) :
        ∃ z ∈ cell, q1217ActualOutputState N.data N.wellFormed {n, n'} true d z = native := by
      obtain ⟨original, qNonzero, read, _frontier⟩ := nonzeroFiber (spectators, native) nonzero
      exact ⟨original, cellSupport original qNonzero, read⟩
    obtain ⟨otherBond, otherForm, l1, estimate⟩ := q1217_actual_choice_one_head_physical_gain
      dimension N.data N.wellFormed regular full noTwo D n n' R head cell point pointMember
      certificate physical small large tau Cstar B nativeCenters (fun native => test (spectators, native))
      hSection (fun native => testBound (spectators, native)) sectionSupport sectionCell
    have sameComponent := pair_bonds_same_component F wfF whole44 bond otherBond bondForm otherForm
    have sameMass : spectatorBoxMass F d D.eps L Cstar nativeCenters otherBond =
        spectatorBoxMass F d D.eps L Cstar nativeCenters bond := by
      let massByComponent (component : F.incidence.MoleculeComponent) : ℝ≥0∞ :=
        letI : Fintype {c : F.incidence.MoleculeComponent // c ≠ component} := Fintype.ofFinite _
        ∏ c : {c : F.incidence.MoleculeComponent // c ≠ component},
          ENNReal.ofReal ((D.eps ^ (d - 1))⁻¹) *
            (volume : Measure (Position d))
              (Metric.closedBall (nativeCenters (Quotient.out c.1)) (L ^ Cstar)) *
            (volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) (L ^ Cstar))
      change massByComponent (F.incidence.moleculeComponentOfEdge otherBond) =
        massByComponent (F.incidence.moleculeComponentOfEdge bond)
      exact congrArg massByComponent sameComponent
    rw [sameMass] at estimate
    exact ⟨l1, estimate⟩
  let majorant : Rest → ℝ := box.indicator (fun _ => K)
  have majorantL1 : Integrable majorant (volume : Measure Rest) :=
    (integrableOn_const (C := K) boxFinite.ne).integrable_indicator boxMeasurable
  have scaledSectionBound (spectators : Rest) :
      ‖definition73AssociatedEpsilonFactor d F.incidence D.eps *
        ∫ native : Native, test (spectators, native) ∂muNative‖ ≤ majorant spectators := by
    by_cases member : spectators ∈ box
    · change _ ≤ box.indicator (fun _ => K) spectators
      rw [Set.indicator_of_mem member, Real.norm_eq_abs]
      exact (sectionEstimate spectators).2
    · have zero : (fun native : Native => test (spectators, native)) = fun _ => 0 := by
        funext native
        by_contra nonzero
        exact member (inBox spectators native nonzero)
      have zeroIntegral : (∫ native : Native, (0 : ℝ) ∂muNative) = 0 := integral_zero Native ℝ
      change _ ≤ box.indicator (fun _ => K) spectators
      rw [zero, zeroIntegral, mul_zero, norm_zero, Set.indicator_of_notMem member]
  have nativeBound : |definition73AssociatedEpsilonFactor d F.incidence D.eps *
      ∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps| ≤
      K * (q1217ActualChoiceOneOriginalQBoxMass N.data N.wellFormed n n' schedule p d centers
        (L ^ Cstar)).toReal := by
    rw [signedFubini, ← integral_const_mul]
    calc
      _ ≤ ∫ spectators : Rest, majorant spectators := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le majorantL1 (ae_of_all _ scaledSectionBound)
      _ = _ := by
        change (∫ spectators : Rest, box.indicator (fun _ => K) spectators) =
          K * ((volume : Measure Rest) box).toReal
        rw [integral_indicator_const K boxMeasurable, Measure.real_def, smul_eq_mul, mul_comm]
  have originalFactorPositive : 0 < definition73AssociatedEpsilonFactor d N.data.incidence D.eps :=
    zpow_pos D.eps_pos _
  have nativeFactorPositive : 0 < definition73AssociatedEpsilonFactor d F.incidence D.eps :=
    zpow_pos D.eps_pos _
  have originalBound : |definition73AssociatedEpsilonFactor d N.data.incidence D.eps *
      ∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps| ≤
      (definition73AssociatedEpsilonFactor d N.data.incidence D.eps /
        definition73AssociatedEpsilonFactor d F.incidence D.eps) * K *
      (q1217ActualChoiceOneOriginalQBoxMass N.data N.wellFormed n n' schedule p d centers
        (L ^ Cstar)).toReal := by
    have ratioNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d N.data.incidence D.eps /
        definition73AssociatedEpsilonFactor d F.incidence D.eps :=
      div_nonneg originalFactorPositive.le nativeFactorPositive.le
    have paid := mul_le_mul_of_nonneg_left nativeBound ratioNonnegative
    have literal : |definition73AssociatedEpsilonFactor d N.data.incidence D.eps *
        ∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps| =
        (definition73AssociatedEpsilonFactor d N.data.incidence D.eps /
          definition73AssociatedEpsilonFactor d F.incidence D.eps) *
        |definition73AssociatedEpsilonFactor d F.incidence D.eps *
          ∫ original, Q original ∂actualSource N.data N.wellFormed d D.eps| := by
      rw [abs_mul, abs_of_pos originalFactorPositive, abs_mul, abs_of_pos nativeFactorPositive]
      field_simp [nativeFactorPositive.ne']
    rw [literal]
    simpa only [mul_assoc] using paid
  exact ⟨originalL1, schedule, sameHead, prefixOrder, testMeasurable, testL1,
    fun spectators => (sectionEstimate spectators).1, signedFubini, boxFinite, bond, bondForm, originalBound⟩

end

end Boltzmann.HardSphere
