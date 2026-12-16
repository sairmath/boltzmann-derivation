module

public import Boltzmann.Molecule.ActualOperationSameObservable
public import Boltzmann.Molecule.Definition73Equation78PlusInput

/-!
# PLUS Proposition 8.18 on the actual joint source

The proof takes the original measurable Q, all deleted clocks, and its
original initial-link factor. A separate corrected gain is retained when
included in Q at the generic endpoint; the PLUS wrappers do not insert it.
The producers are the existing full source chart, clock restoration and
finite partitions. The final measure is the actual joint distribution.
The every-fixed-root mixed C/O composition remains a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock ActualODeletionContactReconstruction
open NonfullFixedCoordinateTransfer ActualDeletionPrefixCutConsumer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem sameQ_epsilonFactor_eq {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (d : ℕ)
    (hfull : source.IsFull) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source.incidence epsilon =
      definition73AssociatedEpsilonFactor d target.incidence epsilon := by
  induction trace with
  | done _ _ => rfl
  | step first _ ih =>
      exact (first.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon).trans
        (ih (first.target_isFull hfull))


private theorem sameQ_indicator_eq_sum_restored_terminal
    {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (splitting : RawIncidence.Splitting
      (Definition73RealAssociatedVariables d target.incidence))
    (measurableClassifier : Measurable splitting.subCase)
    (trees : Fin splitting.numCases → CutTree target trace.target_wellFormed) :
    let originalQ := event.indicator Q
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let targetQ := restoredObservable trace sourceSchedule sourcePresentations epsilon allEdgeQ
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon originalQ =
      ∑ j : Fin splitting.numCases, ∫⁻ joint,
        {input | splitting.Part j input.1}.indicator
          (fun input => targetQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
          joint
          ∂terminalDistributionMeasure (trees j) targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro originalQ allEdgeQ targetQ
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  let targetChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)
  let Joint := Definition73RealAssociatedVariables d target.incidence ×
    Definition73FixedPhaseConfiguration d target.incidence
  let R : Joint → ℝ≥0∞ := fun joint => targetQ (targetChart.symm joint)
  let cells : Fin splitting.numCases → Set Joint :=
    fun j => {joint | splitting.Part j joint.1}
  have originalMeasurable : Measurable originalQ := hQ.indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have targetMeasurable : Measurable targetQ :=
    measurable_restoredObservable trace sourceSchedule sourcePresentations epsilon
      allEdgeMeasurable
  have measurableR : Measurable R := targetMeasurable.comp targetChart.symm.measurable
  have measurableCells (j : Fin splitting.numCases) : MeasurableSet (cells j) :=
    (OriginalSplittingIntegralSemantics.measurableSet_part
      splitting measurableClassifier j).preimage measurable_fst
  have disjointCells : ((Finset.univ : Finset (Fin splitting.numCases)) :
      Set (Fin splitting.numCases)).PairwiseDisjoint cells := by
    intro i _ j _ different
    exact Set.disjoint_left.mpr fun joint hi hj =>
      different (splitting.part_unique joint.1 hi hj)
  have cover : Function.support R ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin splitting.numCases)), cells j := by
    intro joint _
    exact Set.mem_iUnion.mpr ⟨splitting.subCase joint.1,
      Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have partition : R = fun joint => ∑ j ∈ (Finset.univ : Finset (Fin splitting.numCases)),
      (cells j).indicator R joint :=
    (Set.indicator_eq_self.mpr cover).symm.trans
      (Finset.indicator_biUnion Finset.univ cells (f := R) disjointCells)
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂sourceSchedule.definition73FullRegularAssociatedMeasure hfull
          trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have targetPairing :
      (∫⁻ state, targetQ state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon) =
      ∫⁻ joint, R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon := by
    rw [nonfullFixedRegularJointMeasure, lintegral_map measurableR targetChart.measurable]
    apply lintegral_congr
    intro state
    exact congrArg targetQ (targetChart.symm_apply_apply state).symm
  have splitPairing :
      (∫⁻ joint, R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon) =
      ∑ j : Fin splitting.numCases, ∫⁻ joint, (cells j).indicator R joint
        ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon := by
    calc
      _ = ∫⁻ joint, ∑ j ∈ (Finset.univ : Finset (Fin splitting.numCases)),
          (cells j).indicator R joint
          ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon :=
        congrArg (fun F : Joint → ℝ≥0∞ => ∫⁻ joint, F joint
          ∂nonfullFixedRegularJointMeasure targetSchedule targetPresentations epsilon) partition
      _ = _ := lintegral_finsetSum Finset.univ fun j _ =>
        measurableR.indicator (measurableCells j)
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂sourceSchedule.definition73FullRegularAssociatedMeasure hfull
          trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon) =
    ∑ j : Fin splitting.numCases, ∫⁻ joint, (cells j).indicator R joint
      ∂terminalDistributionMeasure (trees j) targetSchedule targetPresentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass
  rw [sourcePairing,
    lintegral_actualRegular_eq_restoredObservable trace sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon allEdgeMeasurable,
    targetPairing, splitPairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [terminalDistributionMeasure_eq_original, lintegral_smul_measure,
    sameQ_epsilonFactor_eq trace d hfull epsilon]
  simp only [smul_eq_mul]


private theorem sameQ_indicator_eq_sum_branches
    {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (t : OperationTree target.incidence (Definition73RealAssociatedVariables d target.incidence))
    (hcert : SplitCertified t) :
    let originalQ := event.indicator Q
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let targetQ := restoredObservable trace sourceSchedule sourcePresentations epsilon allEdgeQ
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon originalQ =
      ∑ b : Branch t, ∫⁻ joint,
        {input | input.1 ∈ Branch.cells b}.indicator
          (fun input => targetQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
          joint
          ∂terminalDistributionMeasure (Branch.toCutTree trace.target_wellFormed b)
            targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro originalQ allEdgeQ targetQ
  have key := sameQ_indicator_eq_sum_restored_terminal trace hfull Q hQ sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass event hevent
    (leafSplitting t hcert) (measurable_leafSplitting_subCase t hcert)
    (fun j => Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
  refine key.trans ?_
  refine Fintype.sum_equiv (branchEquivFin t).symm _ _ ?_
  intro j
  exact congrArg
    (fun S : Set (Definition73RealAssociatedVariables d target.incidence ×
        Definition73FixedPhaseConfiguration d target.incidence) =>
      ∫⁻ joint, S.indicator
        (fun input => targetQ
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
        joint
        ∂terminalDistributionMeasure
          (Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass)
    (Set.ext fun input => leafSplitting_part_iff t hcert j input.1)


private theorem sameQ_indicator_eq_sum_word {source : MoleculeData} (w : LegalWord source d)
    (choices : ∀ β, BranchChoices (w.target β) d)
    (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let allEdgeQ := fun (β : Branch w.preSplit)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (Branch.cells β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
      ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β), ∫⁻ joint,
        {input | input.1 ∈ Branch.cells b}.indicator
          (fun input => restoredObservable (w.trace β) sourceSchedule sourcePresentations epsilon
            (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (w.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (w.cutTree β b) hd hepsilon := by
  intro allEdgeQ
  have split := sourceSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator hfull
    sourceWf.linePathWellFormed sourcePresentations epsilon
    (Finset.univ : Finset (Branch w.preSplit)) Branch.cells
    (fun β _ => Branch.measurableSet_cells w.preSplit_certified β)
    (fun β _ β' _ hne => cells_disjoint w.preSplit_certified hne)
    (hQ.indicator hevent)
    (by
      intro input _
      obtain ⟨β, hβ, -⟩ := cells_existsUnique w.preSplit w.preSplit_certified input
      exact Set.mem_iUnion₂.mpr ⟨β, Finset.mem_univ β, hβ⟩)
  refine split.trans (Finset.sum_congr rfl fun β _ => ?_)
  have hindicator : (Branch.cells β).indicator (event.indicator Q) =
      (Branch.cells β ∩ event).indicator Q :=
    Set.indicator_indicator _ _ _
  rw [hindicator]
  exact sameQ_indicator_eq_sum_branches (w.trace β) hfull Q hQ
    sourceSchedule (choices β).schedule sourcePresentations (choices β).presentations hd hepsilon
    (choices β).vectorProfiles (choices β).radialProfiles (choices β).vectorNonnegative
    (choices β).radialNonnegative (choices β).vectorCompact (choices β).radialCompact
    (choices β).vectorMass (choices β).radialMass (Branch.cells β ∩ event)
    ((Branch.measurableSet_cells w.preSplit_certified β).inter hevent)
    (w.tree β) (w.tree_certified β)


namespace Staged
private theorem sameQ_indicator_eq_sum_staged {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Branch s, BranchChoices (target β) d)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let allEdgeQ := fun (β : Branch s)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (cumulativeCell hfull (.done source wf) β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
      ∑ β : Branch s, ∑ b : OperationTree.Branch (tree β), ∫⁻ joint,
        {input | input.1 ∈ OperationTree.P818.Branch.cells b}.indicator
          (fun input => restoredObservable (trace wf β) sourceSchedule sourcePresentations epsilon
            (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (target β).incidence)).symm input))
          joint
          ∂(choices β).measure (Branch.toCutTree (trace wf β).target_wellFormed b) hd hepsilon := by
  intro allEdgeQ
  have key := sameQ_indicator_eq_sum_word (toWord wf hfull s)
    (fun b => choices (ofBranch hfull s (.done source wf) b)) hfull wf Q hQ sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans ?_
  refine Fintype.sum_equiv (branchEquiv hfull s (.done source wf)).symm _ _ ?_
  intro b
  have hcell := cells_ofBranch hfull s (.done source wf) b
  exact congrArg
    (fun cell : Set (Definition73RealAssociatedVariables d source.incidence) =>
      ∑ b' : OperationTree.Branch (tree (ofBranch hfull s (.done source wf) b)), ∫⁻ joint,
        {input | input.1 ∈ OperationTree.P818.Branch.cells b'}.indicator
          (fun input => restoredObservable (traceFrom (.done source wf)
              (ofBranch hfull s (.done source wf) b)) sourceSchedule sourcePresentations epsilon
            (fun state => (cell ∩ event).indicator Q
              ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (target (ofBranch hfull s (.done source wf) b)).incidence)).symm input))
          joint
          ∂(choices (ofBranch hfull s (.done source wf) b)).measure
            (Branch.toCutTree (traceFrom (.done source wf)
              (ofBranch hfull s (.done source wf) b)).target_wellFormed b') hd hepsilon)
    hcell

end Staged


private theorem sameQ_indicator_eq_sum_actual {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let allEdgeQ := fun (β : Staged.Branch s)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (Staged.cumulativeCell hfull (.done source wf) β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        {input | input.1 ∈ CutStaged.cumulativeCell γ}.indicator
          (fun input => restoredObservable (Staged.trace wf β) sourceSchedule sourcePresentations
            epsilon (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (Staged.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  intro allEdgeQ
  have key := Staged.sameQ_indicator_eq_sum_staged wf hfull s choices Q hQ sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans (Finset.sum_congr rfl fun β _ => ?_)
  refine Fintype.sum_equiv (CutStaged.branchEquiv (Staged.cutStaged β)).symm _ _ ?_
  intro b
  have hcell : OperationTree.P818.Branch.cells (t := Staged.tree β) b =
      CutStaged.cumulativeCell (CutStaged.ofBranch (Staged.cutStaged β) b) :=
    CutStaged.cells_ofBranch (Staged.cutStaged β) b
  have htree : Branch.toCutTree (Staged.trace wf β).target_wellFormed b =
      CutStaged.finalTree (CutStaged.ofBranch (Staged.cutStaged β) b) := by
    conv_lhs => rw [← CutStaged.toBranch_ofBranch (Staged.cutStaged β) b]
    exact CutStaged.toCutTree_toBranch _
  rw [hcell]
  exact congrArg₂ MeasureTheory.lintegral
    (congrArg (fun tree => (choices β).measure tree hd hepsilon) htree) rfl

/-! ## 2. Reading a last-stage splitting back on the target -/


/-- The SAME original measurable Q under actual contact reconstruction,
with its original branch restriction and actual terminal joint measure. -/
theorem indicator_le_sum_sameOriginal {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) ≤
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        (Staged.branchOriginalCell wf hfull β γ sourcePresentations epsilon event).indicator
          (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon Q) joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  have key := sameQ_indicator_eq_sum_actual wf hfull s choices Q hQ sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.le.trans ?_
  refine Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun γ _ => ?_
  apply lintegral_mono
  intro joint
  rw [Staged.branchOriginalInput_eq_cutIndicator,
    CutStaged.cumulativeCell_eq_terminalCell_finalCell γ]
  by_cases hcut : joint ∈ {input | input.1 ∈
      terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}
  · simp only [Set.indicator_of_mem hcut]
    exact restoredObservable_prefix_le (Staged.trace wf β) sourceSchedule sourcePresentations
      epsilon _
      ((hQ.indicator
        ((Staged.measurableSet_cumulativeCell hfull (.done source wf) β).inter hevent)).comp
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable)
      ((nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (Staged.target β).incidence)).symm joint)
  · simp only [Set.indicator_of_notMem hcut, le_refl]


/-- The SAME original measurable Q under actual contact reconstruction,
with its original branch restriction and actual terminal joint measure. -/
theorem cutting_sequence_le_sameOriginalQ {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source) (h : s.NoSplit)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) {epsilon : ℝ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon Q ≤
      ∫⁻ joint,
        Q (Staged.branchOriginalReader wf hfull (Staged.cuttingBranch s h)
          sourcePresentations epsilon joint)
        ∂(choices (Staged.cuttingBranch s h)).measure
          (CutStaged.finalTree
            (CutStaged.cuttingBranch (Staged.cutStaged (Staged.cuttingBranch s h))
              (Staged.cutStaged_cuttingBranch_noSplit s h))) hd hepsilon := by
  have key := indicator_le_sum_sameOriginal wf hfull s choices Q hQ sourceSchedule sourcePresentations hd hepsilon Set.univ MeasurableSet.univ
  rw [Staged.sum_branch_cutting s h, CutStaged.sum_branch_cutting _
    (Staged.cutStaged_cuttingBranch_noSplit s h)] at key
  simpa only [Staged.branchOriginalCell, Staged.cumulativeCell_cuttingBranch,
    CutStaged.finalCell_cuttingBranch, terminalCell, Set.univ_inter, Set.preimage_univ,
    Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Staged.branchOriginalQ,
    Function.comp_apply] using key


/-- The user-approved PLUS input retains its original whole Q, initial
links and gains, and all correlated clocks through the actual operation. -/
theorem plus_indicator_le_sum_sameOriginal {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let plusQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullProofPlusMagnitudeInput hfull lowest labels tau fA initialLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator plusQ) ≤
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        (Staged.branchOriginalCell wf hfull β γ sourcePresentations epsilon event).indicator
          (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon plusQ) joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  intro plusQ
  have measurablePlus : Measurable plusQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullProofPlusMagnitudeInput
          hfull lowest labels tau fA initialLinks))
  exact indicator_le_sum_sameOriginal wf hfull s choices plusQ measurablePlus
    sourceSchedule sourcePresentations hd hepsilon event hevent


/-- The user-approved PLUS input retains its original whole Q, initial
links and gains, and all correlated clocks through the actual operation. -/
theorem plus_cutting_sequence_le_sameOriginal {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source) (h : s.NoSplit)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    let plusQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullProofPlusMagnitudeInput hfull lowest labels tau fA initialLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon plusQ ≤
      ∫⁻ joint,
        plusQ (Staged.branchOriginalReader wf hfull (Staged.cuttingBranch s h)
          sourcePresentations epsilon joint)
        ∂(choices (Staged.cuttingBranch s h)).measure
          (CutStaged.finalTree
            (CutStaged.cuttingBranch (Staged.cutStaged (Staged.cuttingBranch s h))
              (Staged.cutStaged_cuttingBranch_noSplit s h))) hd hepsilon := by
  intro plusQ
  have measurablePlus : Measurable plusQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullProofPlusMagnitudeInput
          hfull lowest labels tau fA initialLinks))
  exact cutting_sequence_le_sameOriginalQ wf hfull s h choices plusQ measurablePlus
    sourceSchedule sourcePresentations hd hepsilon

end
end Boltzmann.Molecule.ActualProfileCutTree.P818
