module

public import Boltzmann.Estimates.Section14OriginalFixedChildCutWord
public import Boltzmann.Estimates.Prop1217ActualTallyNativeCutTree

/-!
# SAME original raw source through the complete actual tally

Iterate the existing Section8 raw-boundary source formula on exactly the
fixed-child selections of q1217ActualNativeCutSpine. Every transported
BOTTOM law remains the image of its own source fiber. The kernel is
constructed before any test. Empty leaves and complete signed clocks
remain; this is not an independent terminal fixed-boundary source law.
Consumer: the complete physical tally source needed by14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ActualTallyRawSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open GeneralCutSourceComponentJoint GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutRawStateRecovery TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance]
  RawIncidence.Definition73AtomLinearization.isSFiniteKernel_definition73RawBottomBoundaryKernel

private def cutBottomReader {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73BottomEndPhaseConfiguration d (generalCutData data wf selection).incidence :=
  generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic selection d state

private theorem measurable_cutBottomReader {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) : Measurable (cutBottomReader (d := d) data wf selection) := by
  change Measurable (generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic selection d)
  exact measurable_generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic selection d

private def rawNode {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Kernel
      (Definition73BottomEndPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf selection false).incidence)) :
    Kernel (Definition73BottomEndPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  let cs := originalRankWholeCutSchedule data wf selection schedule
  let cp := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p
  let free := (generalCutOutputSchedule data wf selection true cs).definition73RawBottomBoundaryKernel
    (generalCutOutputBranchPresentationFamily data wf selection true cp) epsilon
  let pair := (free ∥ₖ fixed).comap
    (fun bottom => (generalCutOutputBottomConfiguration data wf selection true bottom,
      generalCutOutputBottomConfiguration data wf selection false bottom))
    ((measurable_generalCutOutputBottomConfiguration data wf selection true).prodMk
      (measurable_generalCutOutputBottomConfiguration data wf selection false))
  pair.map (recoverOriginalCutPair data wf selection d) ∘ₖ
    ((schedule.definition73RawBottomBoundaryKernel p epsilon).map
      (cutBottomReader data wf selection))

private theorem rawNode_sfinite {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Kernel
      (Definition73BottomEndPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf selection false).incidence))
    [IsSFiniteKernel fixed] : IsSFiniteKernel (rawNode data wf selection schedule p epsilon fixed) := by
  unfold rawNode
  infer_instance

private theorem rawNode_eq {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    rawNode data wf selection schedule p epsilon
      ((generalCutOutputSchedule data wf selection false
        (originalRankWholeCutSchedule data wf selection schedule)).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p)) epsilon) =
      schedule.definition73RawBottomBoundaryKernel (d := d) p epsilon := by
  apply Kernel.ext
  intro bottom
  let cs := originalRankWholeCutSchedule data wf selection schedule
  let cp := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p
  let mu := schedule.definition73RawBottomBoundaryKernel (d := d) p epsilon bottom
  let transported := cutBottomReader (d := d) data wf selection
  let recovered := recoverOriginalCutPair data wf selection d
  let jointReader := generalCutJointOutputState data wf selection ∘
    generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection (d := d)
  have source := map_rawBottomBoundary_generalCutSourceJoint_eq_componentBottom_comp
    data wf selection schedule cs p epsilon bottom
  rw [generalCutSourceComponentBottomKernel_eq_rawOutputBottomJointKernel] at source
  change mu.map jointReader = generalCutRawOutputBottomJointKernel data wf selection cs cp epsilon ∘ₘ
    mu.map transported at source
  unfold rawNode
  rw [Kernel.comp_apply, Kernel.map_apply _
    (measurable_cutBottomReader data wf selection)]
  change ((generalCutRawOutputBottomJointKernel data wf selection cs cp epsilon).map recovered) ∘ₘ
    mu.map transported = mu
  have measurableRecovered : Measurable recovered := measurable_recoverOriginalCutPair data wf selection d
  have measurableJoint : Measurable jointReader :=
    (measurable_generalCutJointOutputState data wf selection).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection d)
  have readers : recovered ∘ jointReader = id := by
    funext state
    exact recoverOriginalCutPair_read data wf selection d state
  calc
    _ = (generalCutRawOutputBottomJointKernel data wf selection cs cp epsilon ∘ₘ
        mu.map transported).map recovered :=
      (Measure.map_comp (mu.map transported) _ measurableRecovered).symm
    _ = (mu.map jointReader).map recovered := congrArg (fun measure => measure.map recovered) source.symm
    _ = mu.map (recovered ∘ jointReader) := Measure.map_map measurableRecovered measurableJoint
    _ = mu := by rw [readers, Measure.map_id]

private def rawSpineFactory (data : MoleculeData) (wf : data.WellFormed)
    (cuts : List (Finset data.incidence.Atom))
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) (d : ℕ) :
    {kernel : Kernel (Definition73BottomEndPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) // IsSFiniteKernel kernel} :=
  match cuts with
  | [] => ⟨schedule.definition73RawBottomBoundaryKernel p epsilon, inferInstance⟩
  | A :: rest =>
      let cs := originalRankWholeCutSchedule data wf A schedule
      let cp := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic A p
      let child := rawSpineFactory (generalCutOutputData data wf A false)
        (generalCutOutputData_wellFormed data wf A false)
        (rest.map (fun B => Finset.univ.filter (fun a => (generalCutOutputAtomEquiv data wf A false a).val ∈ B)))
        (generalCutOutputSchedule data wf A false cs)
        (generalCutOutputBranchPresentationFamily data wf A false cp) epsilon d
      letI := child.property
      ⟨rawNode data wf A schedule p epsilon child.val,
        rawNode_sfinite data wf A schedule p epsilon child.val⟩
termination_by cuts.length
decreasing_by simp_wf

private theorem rawSpineFactory_eq (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed) (cuts : List (Finset data.incidence.Atom)),
      cuts.length = n → ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) (d : ℕ),
      (rawSpineFactory data wf cuts schedule p epsilon d).val =
        schedule.definition73RawBottomBoundaryKernel p epsilon := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro data wf cuts length schedule p epsilon d
      cases cuts with
      | nil => simp only [rawSpineFactory]
      | cons A rest =>
          let tail := rest.map (fun B => Finset.univ.filter (fun a =>
            (generalCutOutputAtomEquiv data wf A false a).val ∈ B))
          have smaller : rest.length < n := by simp only [List.length_cons] at length; omega
          have child := ih rest.length smaller (generalCutOutputData data wf A false)
            (generalCutOutputData_wellFormed data wf A false) tail (by simp only [tail, List.length_map])
            (generalCutOutputSchedule data wf A false (originalRankWholeCutSchedule data wf A schedule))
            (generalCutOutputBranchPresentationFamily data wf A false
              (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic A p)) epsilon d
          rw [rawSpineFactory]
          dsimp only
          rw [child]
          exact rawNode_eq data wf A schedule p epsilon

/-- The exact complete tally's source is constructed before Q. Each
transported BOTTOM fiber remains correlated with its own original source. -/
def actual_tally_raw_source {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  (rawSpineFactory data wf (T.steps.map Prod.snd) schedule p epsilon d).val

/-- SAME original raw kernel at EVERY original supplied BOTTOM boundary,
through all actual fixed-child heads, including non-singleton selections. -/
theorem actual_tally_raw_source_eq_original {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    actual_tally_raw_source (d := d) data wf T schedule p epsilon =
      schedule.definition73RawBottomBoundaryKernel p epsilon :=
  rawSpineFactory_eq (T.steps.map Prod.snd).length data wf (T.steps.map Prod.snd) rfl schedule p epsilon d

end
end Boltzmann.Molecule.Section14ActualTallyRawSource
