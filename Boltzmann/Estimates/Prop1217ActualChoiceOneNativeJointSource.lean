module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneTopFrontier
public import Boltzmann.Molecule.Definition73SelectedLinePhaseCoordinates
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# The same original Choice1 source through its actual native head

The true head's old-line injection gives the existing complete selected-line
volume chart. Its selected carrier is EVERY native line, including all empty
head components; its complement contains precisely the other original lines.
The original descendant-prefix intermediate kernel is evaluated at this
chart's literal assembled tuple and retains the complete original state.

The every-input conditional head law and the genuine native backward joint
source produce the complete original/native observation identity. Both
source measures are identified with their canonical actualSource by the
proved schedule/presentation choice independence. The constructed rest is
finite with mass at most one at every input. On each true native contact
fiber it reads that SAME native head. No source identity, normalization,
independent head marginal or integrability of an original Q is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open TerminalFixedLine IntermediateRegularSource RegularJointBackwardAssembly
open ActualNativeFreeSpine
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal original past/full-future conditional source at the
actual head top and the complementary original line phases. All native
empty lines belong to the actual selected carrier, not to a discarded box. -/
def q1217ActualChoiceOneRestKernel
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments) (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) :
    Kernel
      (({line : data.incidence.Line //
          line ∉ Set.range (outputOldLine data wf {n, n'} true)} → PhasePoint d) ×
        Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf {n, n'} true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) := by
  let F := generalCutOutputData data wf {n, n'} true
  let wfF := generalCutOutputData_wellFormed data wf {n, n'} true
  let oldLine := outputOldLine data wf {n, n'} true
  let injective := q1217_actual_choice_one_outputOldLine_injective data wf noTwo n n' primitive
  let chart := definition73SelectedLinePhaseMeasurableEquiv (d := d) oldLine injective
  let top := fun state : Definition73AllEdgeRealAssociatedVariables d F.incidence =>
    fun line => state.1 (wfF.linePathWellFormed.lineEnds.topEndOf line).val
  have htop : Measurable top := by fun_prop
  exact (intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
    ((schedule.indexOf n).val + 1) (Nat.succ_le_of_lt (schedule.indexOf n).isLt)).comap
      (fun point => chart.symm (top point.2, point.1))
      (chart.symm.measurable.comp ((htop.comp measurable_snd).prodMk measurable_fst))

private theorem native_contact
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    let wholeP := generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic A p
    let nativeP := generalCutOutputBranchPresentationFamily data wf A true wholeP
    let read := generalCutOutputState data wf A true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
    ∀ atom, read ∈ (nativeP atom).definition73RegularContactStateSet epsilon := by
  intro wholeP nativeP read atom
  have wholeContact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic A d p epsilon state contact
  exact ((generalCutOutputRealization data wf A true).definition73RegularContactStateSet_pullback_iff
    (nativeP atom) (wholeP (generalCutOutputAtomEquiv data wf A true atom).val)
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
    epsilon).mpr (wholeContact _)

/-- The same original Run head has its own independently constructed
actual native source followed by a genuine finite original rest kernel.
The complete joint test and both canonical source measures are retained;
the original layer forests and deletion prefix produce the schedule. -/
theorem q1217_actual_choice_one_native_joint_source
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (n n' : N.data.incidence.Atom)
    (primitive : N.data.incidence.PrimitivePair N.data.layers n n')
    (R : N.data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (p : N.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    let A : Finset N.data.incidence.Atom := {n, n'}
    let F := generalCutOutputData N.data N.wellFormed A true
    let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let oldLine := outputOldLine N.data N.wellFormed A true
    let injective := q1217_actual_choice_one_outputOldLine_injective
      N.data N.wellFormed noTwo n n' primitive
    let chart := definition73SelectedLinePhaseMeasurableEquiv (d := d) oldLine injective
    let Rest := {line : N.data.incidence.Line // line ∉ Set.range oldLine} → PhasePoint d
    let State := Definition73AllEdgeRealAssociatedVariables d N.data.incidence
    let Native := Definition73AllEdgeRealAssociatedVariables d F.incidence
    let read := fun original : State => generalCutOutputState N.data N.wellFormed A true
      (generalCutOriginalState N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A original)
    let nativeP := generalCutOutputBranchPresentationFamily N.data N.wellFormed A true
      (generalCutOriginalBranchPresentationFamily N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A p)
    MeasurePreserving chart
      (volume : Measure (Definition73LinePhaseConfiguration d N.data.incidence))
      ((volume : Measure (Definition73LinePhaseConfiguration d F.incidence)).prod
        (volume : Measure Rest)) ∧
    ∃ schedule : N.data.incidence.Definition73AtomLinearization,
      R.steps.head? = some (Finset.univ, A) ∧
      (∀ atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
        atom ∈ N.data.incidence.descendantsIn Finset.univ n) ∧
      let rest := q1217ActualChoiceOneRestKernel N.data N.wellFormed noTwo n n'
        primitive schedule p epsilon
      IsFiniteKernel rest ∧
      (∀ point : Rest × Native, rest point Set.univ ≤ 1) ∧
      (∀ point : Rest × Native, rest point = 0 ∨ ∃ original : State,
        (∀ atom, original ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
        rest point = Measure.dirac original) ∧
      (∀ spectators : Rest, ∀ native : Native,
        (∀ atom, native ∈ (nativeP atom).definition73RegularContactStateSet epsilon) →
        ∀ᵐ original ∂rest (spectators, native),
          (∀ atom, original ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
          read original = native) ∧
      ∀ Q : State × Native → ℝ≥0∞, Measurable Q →
        (∫⁻ original, Q (original, read original)
          ∂actualSource N.data N.wellFormed d epsilon) =
          ∫⁻ spectators : Rest, ∫⁻ native : Native, ∫⁻ original : State,
            Q (original, native) ∂rest (spectators, native)
              ∂actualSource F wfF d epsilon := by
  intro A F wfF oldLine injective chart Rest State Native read nativeP
  have chartVolume : MeasurePreserving chart
      (volume : Measure (Definition73LinePhaseConfiguration d N.data.incidence))
      ((volume : Measure (Definition73LinePhaseConfiguration d F.incidence)).prod
        (volume : Measure Rest)) :=
    measurePreserving_definition73SelectedLinePhaseMeasurableEquiv oldLine injective
  obtain ⟨schedule, sameHead, prefixOrder, topRead⟩ :=
    q1217_actual_choice_one_top_frontier M N sourceForests trace n n' primitive R head p
  let index := schedule.indexOf n
  let source := intermediateRegularStateKernel (d := d) schedule N.wellFormed.linePathWellFormed p epsilon
    (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  let rest := q1217ActualChoiceOneRestKernel N.data N.wellFormed noTwo n n'
    primitive schedule p epsilon (d := d)
  let top := fun native : Native =>
    fun line => native.1 (wfF.linePathWellFormed.lineEnds.topEndOf line).val
  have htop : Measurable top := by
    change Measurable (fun native : Definition73AllEdgeRealAssociatedVariables d F.incidence =>
      fun line : F.incidence.Line => native.1 (wfF.linePathWellFormed.lineEnds.topEndOf line).val)
    fun_prop
  let assemble := fun (nativeTop : Definition73LinePhaseConfiguration d F.incidence)
      (spectators : Rest) => chart.symm (nativeTop, spectators)
  have hassemble (spectators : Rest) : Measurable (fun nativeTop => assemble nativeTop spectators) :=
    chart.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have restApply (point : Rest × Native) : rest point = source (assemble (top point.2) point.1) := rfl
  have sourceFinite : IsFiniteKernel source :=
    q1217_actual_intermediate_kernel_finite schedule N.wellFormed.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  letI : IsFiniteKernel source := sourceFinite
  have restFinite : IsFiniteKernel rest := by
    dsimp only [rest, q1217ActualChoiceOneRestKernel]
    infer_instance
  letI : IsFiniteKernel rest := restFinite
  have restMass (point : Rest × Native) : rest point Set.univ ≤ 1 := by
    rw [restApply]
    exact q1217_actual_intermediate_mass_le_one schedule N.wellFormed.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) _
  have restFibers (point : Rest × Native) : rest point = 0 ∨ ∃ original : State,
      (∀ atom, original ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
      rest point = Measure.dirac original := by
    rw [restApply]
    rcases q1217_actual_intermediate_zero_or_dirac schedule N.wellFormed.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) (assemble (top point.2) point.1) with
      zero | ⟨original, contact, _frontier, dirac⟩
    · exact Or.inl zero
    · exact Or.inr ⟨original, contact, dirac⟩
  let nativeSchedule := wfF.parentAcyclic.definition73AtomLinearization
  let backward := backwardRegularStateKernel (d := d) nativeSchedule wfF.linePathWellFormed nativeP epsilon
  have restSupport (spectators : Rest) (native : Native)
      (contact : ∀ atom, native ∈ (nativeP atom).definition73RegularContactStateSet epsilon) :
      ∀ᵐ original ∂rest (spectators, native),
        (∀ atom, original ∈ (p atom).definition73RegularContactStateSet epsilon) ∧ read original = native := by
    rw [restApply]
    rcases q1217_actual_intermediate_zero_or_dirac schedule N.wellFormed.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) (assemble (top native) spectators) with
      zero | ⟨original, originalContact, frontier, dirac⟩
    · rw [zero]
      simp
    · have originalTop := topRead d epsilon original originalContact
      change top (read original) =
        fun line => original.1 (schedule.definition73ScheduledFrontierEdges
          N.wellFormed.linePathWellFormed p (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (oldLine line)) at originalTop
      have topBoundary : top (read original) = top native := by
        have chartRead := congrArg Prod.fst (chart.apply_symm_apply (top native, spectators))
        change (fun line => assemble (top native) spectators (oldLine line)) = top native at chartRead
        have frontierSelected := congrArg
          (fun phases : Definition73LinePhaseConfiguration d N.data.incidence =>
            fun line => phases (oldLine line)) frontier
        exact originalTop.trans (frontierSelected.trans chartRead)
      have readContact := native_contact N.data N.wellFormed A p epsilon original originalContact
      have readDirac := q1217_actual_backward_state_fixed_point
        nativeSchedule wfF.linePathWellFormed nativeP he (read original) readContact
      have nativeDirac := q1217_actual_backward_state_fixed_point
        nativeSchedule wfF.linePathWellFormed nativeP he native contact
      change backward (top (read original)) = Measure.dirac (read original) at readDirac
      change backward (top native) = Measure.dirac native at nativeDirac
      rw [topBoundary] at readDirac
      have same : read original = native :=
        MeasureTheory.dirac_eq_dirac_iff.mp (readDirac.symm.trans nativeDirac)
      rw [dirac]
      simp only [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨originalContact, same⟩
  obtain ⟨_head, _ordered, _distinct, _full, _regular, _noTwo, _finite, _valid,
    _frontierVolume, boundary, _hboundary, boundaryRead, conditional, _joint⟩ :=
    q1217_actual_choice_one_pair_frontier N.data N.wellFormed regular full noTwo n n'
      primitive R head schedule p hd he
  have conditionalTop (live : Definition73LinePhaseConfiguration d N.data.incidence)
      (Q : State × Native → ℝ≥0∞) :
      (∫⁻ original, Q (original, read original) ∂source live) =
        ∫⁻ native, ∫⁻ original, Q (original, native) ∂source live
          ∂backward (fun line => live (oldLine line)) := by
    rcases q1217_actual_intermediate_zero_or_dirac schedule N.wellFormed.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live with
      zero | ⟨original, contact, frontier, _dirac⟩
    · change source live = 0 at zero
      rw [zero]
      simp
    · have boundaryPoint := boundaryRead original contact
      change boundary
        (fun line => original.1 (schedule.definition73ScheduledFrontierEdges
          N.wellFormed.linePathWellFormed p (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) line)) = top (read original) at boundaryPoint
      rw [frontier] at boundaryPoint
      have literal := topRead d epsilon original contact
      change top (read original) =
        fun line => original.1 (schedule.definition73ScheduledFrontierEdges
          N.wellFormed.linePathWellFormed p (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (oldLine line)) at literal
      have frontierSelected := congrArg
        (fun phases : Definition73LinePhaseConfiguration d N.data.incidence =>
          fun line => phases (oldLine line)) frontier
      have boundaryEqual : boundary live = fun line => live (oldLine line) :=
        boundaryPoint.trans (literal.trans frontierSelected)
      simpa only [boundaryEqual] using conditional live Q
  have sourceChoice : schedule.definition73ScheduledRegularJointMeasure (d := d) p epsilon =
      actualSource N.data N.wellFormed d epsilon :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices (canonicalSchedule N.wellFormed)
      N.wellFormed.linePathWellFormed p (canonicalFamily N.wellFormed) epsilon
  have nativeChoice : nativeSchedule.definition73ScheduledRegularJointMeasure (d := d) nativeP epsilon =
      actualSource F wfF d epsilon :=
    nativeSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices (canonicalSchedule wfF)
      wfF.linePathWellFormed nativeP (canonicalFamily wfF) epsilon
  refine ⟨chartVolume, schedule, sameHead, prefixOrder, restFinite, restMass, restFibers, restSupport, ?_⟩
  intro Q hQ
  have hread : Measurable read :=
    (GeneralCutOutputAtomKernel.measurable_generalCutOutputState N.data N.wellFormed A true).comp
      (measurable_generalCutOriginalState N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A d)
  have hOriginal : Measurable (fun original : State => Q (original, read original)) :=
    hQ.comp (measurable_id.prodMk hread)
  let I := fun live : Definition73LinePhaseConfiguration d N.data.incidence =>
    ∫⁻ original, Q (original, read original) ∂source live
  have hI : Measurable I :=
    (hOriginal.comp measurable_snd).lintegral_kernel_prod_right' (κ := source)
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d F.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure Rest) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hchart : Measurable (fun point : Definition73LinePhaseConfiguration d F.incidence × Rest =>
      I (chart.symm point)) := hI.comp chart.symm.measurable
  have originalSource : (∫⁻ original, Q (original, read original)
      ∂actualSource N.data N.wellFormed d epsilon) = ∫⁻ live, I live := by
    rw [← sourceChoice]
    exact lintegral_regularJointMeasure_eq_intermediateRegularStateKernel
      schedule N.wellFormed.linePathWellFormed p hd he (index.val + 1)
      (Nat.succ_le_of_lt index.isLt) (hOriginal.comp measurable_snd)
  have volumeSource : (∫⁻ live, I live) = ∫⁻ spectators : Rest,
      ∫⁻ nativeTop : Definition73LinePhaseConfiguration d F.incidence, I (assemble nativeTop spectators) := by
    calc
      _ = ∫⁻ point : Definition73LinePhaseConfiguration d F.incidence × Rest,
          I (chart.symm point)
          ∂(volume : Measure (Definition73LinePhaseConfiguration d F.incidence)).prod
            (volume : Measure Rest) :=
        MeasurePreserving.lintegral_map_equiv I chart.symm (chartVolume.symm chart)
      _ = _ := lintegral_prod_symm _ hchart.aemeasurable
  rw [originalSource, volumeSource]
  apply lintegral_congr
  intro spectators
  let L : Kernel (Definition73LinePhaseConfiguration d F.incidence × Native) State :=
    source.comap (fun point => assemble point.1 spectators)
      ((hassemble spectators).comp measurable_fst)
  letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
  let T := fun point : Definition73LinePhaseConfiguration d F.incidence × Native =>
    ∫⁻ original, Q (original, point.2) ∂source (assemble point.1 spectators)
  have hT : Measurable T := by
    have htest : Measurable (fun point : (Definition73LinePhaseConfiguration d F.incidence × Native) × State =>
        Q (point.2, point.1.2)) :=
      hQ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact htest.lintegral_kernel_prod_right' (κ := L)
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    nativeSchedule wfF.linePathWellFormed nativeP epsilon
  have hgraph : Measurable (fun native : Native => (top native, native)) :=
    htop.prodMk measurable_id
  have nativeSource := congrArg
    (fun mu : Measure (Definition73LinePhaseConfiguration d F.incidence × Native) => ∫⁻ point, T point ∂mu)
    (regularJointMeasure_top_joint_eq_backwardRegularStateKernel
      nativeSchedule wfF.linePathWellFormed nativeP hd he)
  rw [nativeChoice, lintegral_map hT hgraph, Measure.lintegral_compProd hT] at nativeSource
  calc
    (∫⁻ nativeTop, I (assemble nativeTop spectators)) =
        ∫⁻ nativeTop, ∫⁻ native, T (nativeTop, native) ∂backward nativeTop := by
      apply lintegral_congr
      intro nativeTop
      have selected := congrArg Prod.fst (chart.apply_symm_apply (nativeTop, spectators))
      change (fun line => assemble nativeTop spectators (oldLine line)) = nativeTop at selected
      simpa only [selected] using conditionalTop (assemble nativeTop spectators) Q
    _ = ∫⁻ native, T (top native, native) ∂actualSource F wfF d epsilon := nativeSource.symm
    _ = ∫⁻ native, ∫⁻ original, Q (original, native) ∂rest (spectators, native)
        ∂actualSource F wfF d epsilon := by
      apply lintegral_congr
      intro native
      rw [restApply]

end

end Boltzmann.HardSphere
