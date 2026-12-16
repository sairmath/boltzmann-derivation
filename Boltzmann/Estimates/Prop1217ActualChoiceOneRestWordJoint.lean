module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNativeJointSource
public import Boltzmann.Molecule.Definition814GeneralCutSourceComponentJoint

/-!
# The actual Choice1 rest through its true free and fixed contact words

The rest is the SAME original intermediate kernel constructed for the
Choice1 head. Its own all-atom contact permits the existing actual general
cut reconstruction. The two filtered forward contact words start from
restrictions of one transported bottom seed; their correlated outer bottom
law remains exactly the pushforward of that same rest fiber.

Complete cut-pair recovery proves the original rest law, and the actual
head source producer supplies free-head readback almost everywhere. The
whole original observable remains inside the joint integral. Empty edges,
copied boundary coordinates and signed clocks are retained.

This is the source bridge following the normal-tail tree construction.
It does not identify an independent native fixed source, remove the
transported-bottom correlations, or prove an epsilon-normalized budget.
Bounds on normal or 33A terminal kernels can be consumed only after their
true ancestor composition with this correlated law has been proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputKernelComposition GeneralCutRawStateRecovery
open GeneralCutSourceComponentJoint TerminalCutSchedule TerminalFixedLine
open IntermediateRegularSource ActualNativeFreeSpine
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Independently execute the actual free and fixed filtered contact words
at their SAME cut-bottom seed. The outer law is the original rest's literal
transported-bottom marginal, not a product or probability reference law. -/
def q1217ActualChoiceOneRestWordSource
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments) (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    (point : ({line : data.incidence.Line //
        line ∉ Set.range (outputOldLine data wf {n, n'} true)} → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} true).incidence) :
    Measure (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} false).incidence) :=
  generalCutSourceComponentBottomKernel data wf {n, n'}
      (originalRankWholeCutSchedule data wf {n, n'} schedule) p epsilon ∘ₘ
    ((q1217ActualChoiceOneRestKernel data wf noTwo n n' primitive schedule p epsilon point).map
      (generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic {n, n'} d))

/-- Every input of the actual rest gives the genuine component-word joint
law. Complete recovery identifies the SAME original rest measure, using
its produced contact and the proved general-cut reader left inverse. -/
theorem q1217_actual_choice_one_rest_word_source
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments) (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (point : ({line : data.incidence.Line //
        line ∉ Set.range (outputOldLine data wf {n, n'} true)} → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} true).incidence) :
    let reader := generalCutJointOutputState (d := d) data wf {n, n'} ∘
      generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {n, n'}
    let rest := q1217ActualChoiceOneRestKernel data wf noTwo n n' primitive schedule p epsilon
    let words := q1217ActualChoiceOneRestWordSource data wf noTwo n n' primitive schedule p epsilon point
    (rest point).map reader = words ∧
      words.map (recoverOriginalCutPair data wf {n, n'} d) = rest point := by
  intro reader rest words
  have contact : ∀ᵐ state ∂rest point,
      ∀ atom : data.incidence.Atom,
        state ∈ (p atom).definition73RegularContactStateSet epsilon := by
    dsimp only [rest, q1217ActualChoiceOneRestKernel, Kernel.comap_apply]
    exact q1217_actual_intermediate_native_contact schedule wf.linePathWellFormed p positive
      ((schedule.indexOf n).val + 1) (Nat.succ_le_of_lt (schedule.indexOf n).isLt) _
  have law : (rest point).map reader = words :=
    map_generalCutSourceJoint_eq_componentBottom_comp data wf {n, n'}
      (originalRankWholeCutSchedule data wf {n, n'} schedule) p epsilon (rest point) contact
  have hreader : Measurable reader :=
    (measurable_generalCutJointOutputState data wf {n, n'}).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {n, n'} d)
  have recover : Measurable (recoverOriginalCutPair data wf {n, n'} d) :=
    measurable_recoverOriginalCutPair data wf {n, n'} d
  refine ⟨law, ?_⟩
  rw [← law, Measure.map_map recover hreader]
  have identity : recoverOriginalCutPair data wf {n, n'} d ∘ reader = id := by
    funext state
    exact recoverOriginalCutPair_read data wf {n, n'} d state
  rw [identity, Measure.map_id]

/-- The real original Choice1 head produces one schedule for both the
actual rest words and the whole-source formula. On every true native head
fiber, the actual joint words read that SAME free head and have original
contact after recovery. The whole observable and the transported-bottom
law stay inside their genuine correlated source integration. -/
theorem q1217_actual_choice_one_original_rest_word_joint
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (n n' : N.data.incidence.Atom)
    (primitive : N.data.incidence.PrimitivePair N.data.layers n n')
    (R : N.data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (p : N.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    let A : Finset N.data.incidence.Atom := {n, n'}
    let free := generalCutOutputData N.data N.wellFormed A true
    let fixed := generalCutOutputData N.data N.wellFormed A false
    let freeWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let Rest := {line : N.data.incidence.Line //
      line ∉ Set.range (outputOldLine N.data N.wellFormed A true)} → PhasePoint d
    let State := Definition73AllEdgeRealAssociatedVariables d N.data.incidence
    let Native := Definition73AllEdgeRealAssociatedVariables d free.incidence
    let Pair := Native × Definition73AllEdgeRealAssociatedVariables d fixed.incidence
    let read := fun original : State => generalCutOutputState N.data N.wellFormed A true
      (generalCutOriginalState N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A original)
    let nativeP := generalCutOutputBranchPresentationFamily N.data N.wellFormed A true
      (generalCutOriginalBranchPresentationFamily N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A p)
    ∃ schedule : N.data.incidence.Definition73AtomLinearization,
      R.steps.head? = some (Finset.univ, A) ∧
      (∀ atom : N.data.incidence.Atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
        atom ∈ N.data.incidence.descendantsIn Finset.univ n) ∧
      let words := q1217ActualChoiceOneRestWordSource N.data N.wellFormed noTwo n n'
        primitive schedule p epsilon
      (∀ (spectators : Rest) (native : Native),
        (∀ atom : free.incidence.Atom,
          native ∈ (nativeP atom).definition73RegularContactStateSet epsilon) →
        ∀ᵐ pair : Pair ∂words (spectators, native),
          pair.1 = native ∧
          ∀ atom : N.data.incidence.Atom,
            recoverOriginalCutPair N.data N.wellFormed A d pair ∈
              (p atom).definition73RegularContactStateSet epsilon) ∧
      ∀ Q : State × Native → ℝ≥0∞, Measurable Q →
        (∫⁻ original : State, Q (original, read original)
          ∂actualSource N.data N.wellFormed d epsilon) =
          ∫⁻ spectators : Rest, ∫⁻ native : Native, ∫⁻ pair : Pair,
            Q (recoverOriginalCutPair N.data N.wellFormed A d pair, native)
              ∂words (spectators, native) ∂actualSource free freeWf d epsilon := by
  intro A free fixed freeWf Rest State Native Pair read nativeP
  have actual := q1217_actual_choice_one_native_joint_source M N sourceForests trace
    regular full noTwo n n' primitive R head p dimension positive
  dsimp only at actual
  obtain ⟨_chart, schedule, sameHead, prefixOrder, _finite, _mass, _fibers, readSupport, joint⟩ := actual
  let rest := q1217ActualChoiceOneRestKernel N.data N.wellFormed noTwo n n'
    primitive schedule p epsilon (d := d)
  let words := q1217ActualChoiceOneRestWordSource N.data N.wellFormed noTwo n n'
    primitive schedule p epsilon (d := d)
  let reader : State → Pair := generalCutJointOutputState (d := d) N.data N.wellFormed A ∘
    generalCutOriginalState N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A
  let recover : Pair → State := recoverOriginalCutPair N.data N.wellFormed A d
  have hreader : Measurable reader :=
    (measurable_generalCutJointOutputState N.data N.wellFormed A).comp
      (measurable_generalCutOriginalState N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A d)
  have hrecover : Measurable recover :=
    measurable_recoverOriginalCutPair N.data N.wellFormed A d
  have laws (point : Rest × Native) :
      (rest point).map reader = words point ∧ (words point).map recover = rest point :=
    q1217_actual_choice_one_rest_word_source N.data N.wellFormed noTwo n n'
      primitive schedule p positive point
  refine ⟨schedule, sameHead, prefixOrder, ?_, ?_⟩
  · intro spectators native nativeContact
    have measurableGood : MeasurableSet {pair : Pair | pair.1 = native ∧
        ∀ atom : N.data.incidence.Atom, recover pair ∈
          (p atom).definition73RegularContactStateSet epsilon} := by
      apply (measurableSet_eq_fun measurable_fst measurable_const).inter
      have allGood := MeasurableSet.iInter fun atom =>
        ((p atom).measurableSet_definition73RegularContactStateSet epsilon).preimage hrecover
      convert allGood using 1
      ext pair
      simp only [Set.mem_iInter, Set.mem_preimage]
      rfl
    change ∀ᵐ pair : Pair ∂words (spectators, native), pair.1 = native ∧
      ∀ atom : N.data.incidence.Atom,
        recover pair ∈ (p atom).definition73RegularContactStateSet epsilon
    rw [← (laws (spectators, native)).1]
    apply (ae_map_iff hreader.aemeasurable measurableGood).mpr
    filter_upwards [readSupport spectators native nativeContact] with original supported
    refine ⟨supported.2, ?_⟩
    have recovered : recover (reader original) = original :=
      recoverOriginalCutPair_read N.data N.wellFormed A d original
    rw [recovered]
    exact supported.1
  · intro Q measurableQ
    refine (joint Q measurableQ).trans (lintegral_congr fun spectators => ?_)
    apply lintegral_congr
    intro native
    rw [← (laws (spectators, native)).2]
    exact lintegral_map
      (measurableQ.comp (measurable_id.prodMk measurable_const)) hrecover

end

end Boltzmann.HardSphere
