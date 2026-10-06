module

public import Boltzmann.Estimates.Section14OriginalMixedNativeCut
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# The literal original test through two actual fixed-child cuts

Use the existing raw boundary source, keeping each transported bottom law
as the image of its OWN source fiber. The second selected set is pulled
back to the first actual fixed output exactly as in q1217ActualNativeCutSpine.
Both complete recoveries retain the same original test and signed clocks.
Consumer: the physical source entry after Point4/1205 in14.28/P6.1.
These are correlated raw laws; no terminal native identification is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14OriginalFixedChildCutWord
open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration FixedTopGeneralCutBoundary
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open TerminalCutSchedule
open GeneralCutSourceComponentJoint GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory
noncomputable section

private theorem raw_cut_recover
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (cutSchedule : (generalCutData data wf selection).incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p
    (∫⁻ state, Q state ∂schedule.definition73RawBottomBoundaryKernel p epsilon bottom) =
      ∫⁻ transported, ∫⁻ free, ∫⁻ fixed,
        Q (recoverOriginalCutPair data wf selection d (free, fixed))
        ∂(generalCutOutputSchedule data wf selection false cutSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wf selection false wholeP) epsilon
          (generalCutOutputBottomConfiguration data wf selection false transported)
        ∂(generalCutOutputSchedule data wf selection true cutSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wf selection true wholeP) epsilon
          (generalCutOutputBottomConfiguration data wf selection true transported)
        ∂((schedule.definition73RawBottomBoundaryKernel p epsilon bottom).map
          (generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic selection d)) := by
  intro wholeP
  let test := fun pair => Q (recoverOriginalCutPair data wf selection d pair)
  have ht : Measurable test := hQ.comp (measurable_recoverOriginalCutPair data wf selection d)
  have law := lintegral_rawBottomBoundary_generalCutSourceJoint_eq_componentWords
    data wf selection schedule cutSchedule p epsilon bottom ht
  rw [← generalCutOutputSchedule_free_word, ← generalCutOutputSchedule_fixed_word] at law
  simp_rw [generalCutOutputWordKernel_bottomSeed_eq_rawBottomBoundary] at law
  refine (lintegral_congr (fun state =>
    (congrArg Q (recoverOriginalCutPair_read data wf selection d state)).symm)).trans law

/-- The actual fixed-child continuation after the first cut retains the
SAME original Q and both exact correlated bottom laws at EACH fixed input.
The pulled selection is the literal second step of the supplied cut list. -/
theorem original_fixed_top_two_fixed_child_cuts
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (first next : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (fixedTop : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let remainder := generalCutOutputData data wf first false
    let remainderWf := generalCutOutputData_wellFormed data wf first false
    let second := Finset.univ.filter (fun atom : remainder.incidence.Atom =>
      (generalCutOutputAtomEquiv data wf first false atom).val ∈ next)
    let firstSchedule := originalRankWholeCutSchedule data wf first schedule
    let remainderSchedule := generalCutOutputSchedule data wf first false firstSchedule
    let secondSchedule := originalRankWholeCutSchedule remainder remainderWf second remainderSchedule
    let firstP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic first p
    let remainderP := generalCutOutputBranchPresentationFamily data wf first false firstP
    let secondP := generalCutOriginalBranchPresentationFamily remainderWf.linePathWellFormed remainderWf.parentAcyclic second remainderP
    let original := retainedFixedTopKernel schedule wf.linePathWellFormed p epsilon fixedTop
    let recover := fun free secondFree secondFixed =>
      recoverOriginalCutPair data wf first d
        (free, recoverOriginalCutPair remainder remainderWf second d (secondFree, secondFixed))
    (∫⁻ state, Q state ∂original) =
      ∫⁻ firstBottom, ∫⁻ free, ∫⁻ secondBottom, ∫⁻ secondFree, ∫⁻ secondFixed,
        Q (recover free secondFree secondFixed)
        ∂(generalCutOutputSchedule remainder remainderWf second false secondSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily remainder remainderWf second false secondP) epsilon
          (generalCutOutputBottomConfiguration remainder remainderWf second false secondBottom)
        ∂(generalCutOutputSchedule remainder remainderWf second true secondSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily remainder remainderWf second true secondP) epsilon
          (generalCutOutputBottomConfiguration remainder remainderWf second true secondBottom)
        ∂((remainderSchedule.definition73RawBottomBoundaryKernel remainderP epsilon
          (generalCutOutputBottomConfiguration data wf first false firstBottom)).map
          (generalCutTransportedBottom remainderWf.linePathWellFormed remainderWf.parentAcyclic second d))
        ∂(generalCutOutputSchedule data wf first true firstSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily data wf first true firstP) epsilon
          (generalCutOutputBottomConfiguration data wf first true firstBottom)
        ∂(original.map (generalCutTransportedBottom wf.linePathWellFormed wf.parentAcyclic first d)) := by
  intro remainder remainderWf second firstSchedule remainderSchedule secondSchedule firstP remainderP secondP original recover
  let test := fun pair => Q (recoverOriginalCutPair data wf first d pair)
  have ht : Measurable test := hQ.comp (measurable_recoverOriginalCutPair data wf first d)
  have law := lintegral_retainedFixedTop_generalCutJoint_eq_nativeBoundaries
    data wf first schedule firstSchedule p positive fixedTop ht
  refine (lintegral_congr (fun state =>
    (congrArg Q (recoverOriginalCutPair_read data wf first d state)).symm)).trans (law.trans ?_)
  apply lintegral_congr
  intro firstBottom
  apply lintegral_congr
  intro free
  have hsection : Measurable (fun state => Q (recoverOriginalCutPair data wf first d (free, state))) :=
    ht.comp (measurable_prodMk_left (x := free))
  exact raw_cut_recover remainder remainderWf second remainderSchedule secondSchedule remainderP epsilon
    (generalCutOutputBottomConfiguration data wf first false firstBottom) hsection

end
end Boltzmann.Molecule.Section14OriginalFixedChildCutWord
