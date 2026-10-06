module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualFrontierSourceVolume
public import Boltzmann.Estimates.Prop1217ActualSingletonConditionalSource
public import Boltzmann.Molecule.Definition814GeneralCutOutputAtomKernel
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# The actual original frontier and conditional native Choice1 head

The literal original head is read through its actual general cut. At the
frontier just after the original parent atom, the original intermediate
kernel retains every past and future coordinate, including the normal tail
and all empty edges. Its validity set and restricted-volume marginal are
produced by the actual source theorem.

A measurable decoder of that source supplies the literal native head top
boundary. The independently constructed native backward kernel is unit
Dirac at the true head on every valid original fiber. This produces the
complete original/frontier/head joint law before choosing a test.

The two original owners are proved distinct. The native top boundary still
depends on the complete original frontier: this theorem does not identify
its third active head coordinate with a separate original line, replace
its marginal by native top volume, or remove the actual original rest.
Those additional source-chart obligations remain for the strong-pair
consumer. No Parent-convexity, embedding or source-law premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputRegular
open GeneralCutOutputAtomKernel
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open IntermediateRegularSource RegularJointBackwardAssembly BackwardPrefixSuccessor
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem actual_free_head_contact
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {d : ℕ}
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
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

/-- The same original Choice1 head has a genuine restricted-frontier
source and an every-input conditional native backward law. The complete
original rest is retained inside that law; the head top reader is not
asserted to have an independent native-volume marginal. -/
theorem q1217_actual_choice_one_pair_frontier
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (R : data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    let A : Finset data.incidence.Atom := {n, n'}
    let F := generalCutOutputData data wf A true
    let wfF := generalCutOutputData_wellFormed data wf A true
    let index := schedule.indexOf n
    let owners := actualBottomOwnerPair schedule p index
    let source := intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
      (index.val + 1) (Nat.succ_le_of_lt index.isLt)
    let valid := {live : Definition73LinePhaseConfiguration d data.incidence |
      source live Set.univ = 1}
    let frontier := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      fun line => state.1 (schedule.definition73ScheduledFrontierEdges
        wf.linePathWellFormed p (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      generalCutOutputState data wf A true
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
    let nativeP := generalCutOutputBranchPresentationFamily data wf A true
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic A p)
    let nativeSchedule := wfF.parentAcyclic.definition73AtomLinearization
    let native := backwardRegularStateKernel nativeSchedule wfF.linePathWellFormed nativeP epsilon
    R.steps.head? = some (Finset.univ, A) ∧
      schedule.indexOf n' < index ∧ owners.1 ≠ owners.2 ∧
      F.IsFull ∧ F.incidence.IsRegular ∧ F.incidence.NoTwoOvSegments ∧
      IsFiniteKernel source ∧ MeasurableSet valid ∧
      MeasurePreserving frontier
        (schedule.definition73ScheduledRegularJointMeasure p epsilon)
        ((volume : Measure (Definition73LinePhaseConfiguration d data.incidence)).restrict valid) ∧
      ∃ boundary : Definition73LinePhaseConfiguration d data.incidence →
          Definition73LinePhaseConfiguration d F.incidence,
        ∃ hboundary : Measurable boundary,
        (∀ state, (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
          boundary (frontier state) =
            fun line => (read state).1 (wfF.linePathWellFormed.lineEnds.topEndOf line).1) ∧
        (∀ live, ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
            Definition73AllEdgeRealAssociatedVariables d F.incidence → ℝ≥0∞,
          (∫⁻ original, Q (original, read original) ∂source live) =
            ∫⁻ output, ∫⁻ original, Q (original, output)
              ∂source live ∂native (boundary live)) ∧
        let joint := (native.comap boundary hboundary) ⊗ₖ
          (source.comap (fun point : Definition73LinePhaseConfiguration d data.incidence ×
            Definition73AllEdgeRealAssociatedVariables d F.incidence => point.1) measurable_fst)
        IsSFiniteKernel joint ∧
          MeasurePreserving (fun state => (frontier state, (read state, state)))
            (schedule.definition73ScheduledRegularJointMeasure p epsilon)
            ((volume : Measure (Definition73LinePhaseConfiguration d data.incidence)) ⊗ₘ joint) := by
  intro A F wfF index owners source valid frontier read nativeP nativeSchedule native
  have ordered : schedule.indexOf n' < index :=
    schedule.indexOf_lt_of_precedes
      (data.incidence.precedes_of_ovParent wf.linePathWellFormed primitive.2.1)
  have different : owners.1 ≠ owners.2 :=
    actualBottomOwnerPair_distinct schedule wf.linePathWellFormed p index
  have sourceFinite : IsFiniteKernel source :=
    q1217_actual_intermediate_kernel_finite schedule wf.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  letI : IsFiniteKernel source := sourceFinite
  have hfrontier : Measurable frontier := by fun_prop
  have hread : Measurable read :=
    (measurable_generalCutOutputState data wf A true).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A d)
  obtain ⟨hvalid, decode, hdecode, _image, marginal, recover, genuine⟩ :=
    q1217_actual_frontier_source_volume schedule wf.linePathWellFormed p hd he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  change MeasurableSet valid at hvalid
  have preserving : MeasurePreserving frontier
      (schedule.definition73ScheduledRegularJointMeasure p epsilon)
      ((volume : Measure (Definition73LinePhaseConfiguration d data.incidence)).restrict valid) :=
    ⟨hfrontier, marginal⟩
  let top := fun output : Definition73AllEdgeRealAssociatedVariables d F.incidence =>
    fun line => output.1 (wfF.linePathWellFormed.lineEnds.topEndOf line).1
  have htop : Measurable top := by fun_prop
  let boundary := top ∘ read ∘ decode
  have hboundary : Measurable boundary := htop.comp (hread.comp hdecode)
  have readback (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
      boundary (frontier state) = top (read state) := by
    change top (read (decode (frontier state))) = _
    rw [recover state contact]
  have conditional (live : Definition73LinePhaseConfiguration d data.incidence)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d F.incidence → ℝ≥0∞) :
      (∫⁻ original, Q (original, read original) ∂source live) =
        ∫⁻ output, ∫⁻ original, Q (original, output)
          ∂source live ∂native (boundary live) := by
    by_cases member : live ∈ valid
    · have facts := genuine live member
      have dirac := q1217_actual_intermediate_native_fixed_point
        schedule wf.linePathWellFormed p he (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (decode live) facts.1
      change source (frontier (decode live)) = Measure.dirac (decode live) at dirac
      have frontierRead : frontier (decode live) = live := facts.2
      rw [frontierRead] at dirac
      have nativeContact := actual_free_head_contact data wf A p epsilon (decode live) facts.1
      have nativeDirac := q1217_actual_backward_state_fixed_point
        nativeSchedule wfF.linePathWellFormed nativeP he (read (decode live)) nativeContact
      change native (boundary live) = Measure.dirac (read (decode live)) at nativeDirac
      rw [dirac, nativeDirac]
      simp only [lintegral_dirac]
    · have zero : source live = 0 := by
        rcases q1217_actual_intermediate_zero_or_dirac schedule wf.linePathWellFormed p he
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) live with
          zero | ⟨state, _contact, _frontier, dirac⟩
        · exact zero
        · exact False.elim (member (by change source live Set.univ = 1; rw [dirac]; simp))
      rw [zero]
      simp
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    nativeSchedule wfF.linePathWellFormed nativeP epsilon
  let outer : Kernel (Definition73LinePhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d F.incidence) :=
    native.comap boundary hboundary
  let inner : Kernel
      (Definition73LinePhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d F.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) := source.comap
    (fun point : Definition73LinePhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d F.incidence => point.1) measurable_fst
  letI : IsSFiniteKernel outer := by dsimp only [outer]; infer_instance
  letI : IsSFiniteKernel inner := by dsimp only [inner]; infer_instance
  let joint := outer ⊗ₖ inner
  letI : IsSFiniteKernel joint := by dsimp only [joint]; infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let graph := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    (frontier state, (read state, state))
  have hgraph : Measurable graph := hfrontier.prodMk (hread.prodMk measurable_id)
  have jointLaw :
      (schedule.definition73ScheduledRegularJointMeasure p epsilon).map graph =
        (volume : Measure (Definition73LinePhaseConfiguration d data.incidence)) ⊗ₘ joint := by
    apply Measure.ext_of_lintegral _
    intro Q hQ
    rw [lintegral_map hQ hgraph, Measure.lintegral_compProd hQ]
    have htest : Measurable
        (fun point : Definition73LinePhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            Q (point.1, (read point.2, point.2))) :=
      hQ.comp (measurable_fst.prodMk
        ((hread.comp measurable_snd).prodMk measurable_snd))
    have original := lintegral_regularJointMeasure_eq_intermediateRegularStateKernel
      schedule wf.linePathWellFormed p hd he (index.val + 1)
      (Nat.succ_le_of_lt index.isLt) htest
    change (∫⁻ state, Q (graph state)
        ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫⁻ live, ∫⁻ state, Q (live, (read state, state)) ∂source live at original
    refine original.trans (lintegral_congr fun live => ?_)
    have hsection : Measurable
        (fun point : Definition73AllEdgeRealAssociatedVariables d F.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence => Q (live, point)) :=
      hQ.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.lintegral_compProd outer inner live hsection]
    simpa only [outer, inner, Kernel.comap_apply] using
      conditional live (fun point => Q (live, (point.2, point.1)))
  refine ⟨head, ordered, different,
    ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full,
    generalCutOutputData_isRegular data wf A regular true,
    RawIncidence.p1218_actual_output_noTwoOvSegments data wf noTwo A true,
    sourceFinite, hvalid, preserving, boundary, hboundary, readback, conditional, ?_⟩
  exact ⟨inferInstance, hgraph, jointLaw⟩

end

end Boltzmann.HardSphere
