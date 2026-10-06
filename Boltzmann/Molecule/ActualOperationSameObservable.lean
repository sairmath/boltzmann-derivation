module

public import Boltzmann.Molecule.ActualOperationCutSequence
public import Boltzmann.Molecule.ActualDeletionContactReconstruction

/-!
# Proposition 8.18 with the same original observable and branch restriction

The right-hand observable is the original Q, evaluated at the actual
incoming-contact reconstruction of every removed clock, times one indicator.
There is no clock integral or deleted kernel in this observable.  The
reconstruction uses the unique strict incoming contact time, as in (7.15),
and the original edge identifications of Definition 8.12.  It preserves an
arbitrary original event, including its dependence on removed clocks.

The exact restoration includes the actual contact indicators.  Dropping
only those indicators gives the upper bound below.  Contact time is
totalized by zero off contact, where the original clock fiber vanishes;
the resulting additional right-hand values are nonnegative.  This is the
existing regular-source and joint-distribution interpretation.  It does
not identify a physical grazing-null set, assert a classical fixed-fiber
operator law, or replace the original Q by the target's own literal input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock ActualODeletionContactReconstruction
open NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

variable {d : ℕ}

namespace Staged

/-- Measurability of the existing original-variable cumulative branch cell. -/
theorem measurableSet_cumulativeCell {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} {s : Staged d cur} (before : ODeletionPrefix source cur)
      (β : Branch s), MeasurableSet (cumulativeCell hfull before β)
  | _, .cutPhase _ _, _, .cutPhase => MeasurableSet.univ
  | _, .delete first _, before, .delete β =>
      measurableSet_cumulativeCell hfull
        (ODeletionPrefixAppend.append before (.step first (.done _ first.targetWellFormed))) β
  | _, .split _ _ _ hmeas _, before, .split j β =>
      (measurableSet_pullbackCell before hfull (hmeas j)).inter
        (measurableSet_cumulativeCell hfull before β)

/-- Read the SAME original complete input from a branch's target joint
coordinates, restoring deleted times by their actual incoming contacts. -/
def branchOriginalReader {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (Definition73RealAssociatedVariables d (target β).incidence ×
      Definition73FixedPhaseConfiguration d (target β).incidence) →
        Definition73RealAssociatedVariables d source.incidence :=
  fun joint => (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
    (prefixContactExpansion (trace wf β) presentations epsilon
      ((nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (target β).incidence)).symm joint))

theorem measurable_branchOriginalReader {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (branchOriginalReader wf hfull β presentations epsilon) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable.comp
    ((measurable_prefixContactExpansion (trace wf β) presentations epsilon).comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (target β).incidence)).symm.measurable)

/-- On an actual original regular-contact state, the reader recovers the
entire SAME original state, including every removed clock. -/
theorem branchOriginalReader_on_regular {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    branchOriginalReader wf hfull β presentations epsilon
        (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := (target β).incidence)
          ((trace wf β).stateTransport state)) =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state := by
  unfold branchOriginalReader
  rw [MeasurableEquiv.symm_apply_apply,
    prefixContactExpansion_stateTransport_of_regular (trace wf β) presentations epsilon
      state hregular]

/-- The original Q under its actual coordinate reconstruction; no restored
observable or clock kernel is incorporated into Q. -/
def branchOriginalQ {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) :
    (Definition73RealAssociatedVariables d (target β).incidence ×
      Definition73FixedPhaseConfiguration d (target β).incidence) → ℝ≥0∞ :=
  Q ∘ branchOriginalReader wf hfull β presentations epsilon

theorem measurable_branchOriginalQ {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (branchOriginalQ wf hfull β presentations epsilon Q) :=
  hQ.comp (measurable_branchOriginalReader wf hfull β presentations epsilon)

/-- Exactly the original event and deletion-phase branch cell read through
the same reconstruction, intersected with the cutting-phase final cell. -/
def branchOriginalCell {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (γ : CutStaged.Branch (cutStaged β))
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d source.incidence)) :
    Set (Definition73RealAssociatedVariables d (target β).incidence ×
      Definition73FixedPhaseConfiguration d (target β).incidence) :=
  branchOriginalReader wf hfull β presentations epsilon ⁻¹'
      (cumulativeCell hfull (.done source wf) β ∩ event) ∩
    {joint | joint.1 ∈ terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}

theorem measurableSet_branchOriginalCell {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (γ : CutStaged.Branch (cutStaged β))
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    MeasurableSet (branchOriginalCell wf hfull β γ presentations epsilon event) :=
  (((measurableSet_cumulativeCell hfull (.done source wf) β).inter hevent).preimage
    (measurable_branchOriginalReader wf hfull β presentations epsilon)).inter
      ((measurableSet_terminalCell d (CutStaged.finalTree γ)
        (CutStaged.measurableSet_finalCell γ)).preimage measurable_fst)

/-- Explicit Q' = Q times one branch indicator, with Q and the indicator
read through the SAME actual source-coordinate reconstruction. -/
theorem branchOriginalInput_eq_mul_indicator {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (γ : CutStaged.Branch (cutStaged β))
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (joint : Definition73RealAssociatedVariables d (target β).incidence ×
      Definition73FixedPhaseConfiguration d (target β).incidence) :
    (branchOriginalCell wf hfull β γ presentations epsilon event).indicator
        (branchOriginalQ wf hfull β presentations epsilon Q) joint =
      Q (branchOriginalReader wf hfull β presentations epsilon joint) *
        (branchOriginalCell wf hfull β γ presentations epsilon event).indicator
          (fun _ => 1) joint := by
  by_cases hmem : joint ∈ branchOriginalCell wf hfull β γ presentations epsilon event
  · simp only [Set.indicator_of_mem hmem, branchOriginalQ, Function.comp_apply, mul_one]
  · simp only [Set.indicator_of_notMem hmem, mul_zero]

/-- The single branch indicator is the original restricted observable
inside the cutting-phase final restriction. -/
theorem branchOriginalInput_eq_cutIndicator {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) {s : Staged d source} (β : Branch s)
    (γ : CutStaged.Branch (cutStaged β))
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (joint : Definition73RealAssociatedVariables d (target β).incidence ×
      Definition73FixedPhaseConfiguration d (target β).incidence) :
    (branchOriginalCell wf hfull β γ presentations epsilon event).indicator
        (branchOriginalQ wf hfull β presentations epsilon Q) joint =
      {input | input.1 ∈ terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}.indicator
        (fun input => (cumulativeCell hfull (.done source wf) β ∩ event).indicator Q
          (branchOriginalReader wf hfull β presentations epsilon input)) joint := by
  by_cases hsource : branchOriginalReader wf hfull β presentations epsilon joint ∈
      cumulativeCell hfull (.done source wf) β ∩ event
  · by_cases hcut : joint ∈ {input | input.1 ∈
        terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}
    · have hbranch : joint ∈ branchOriginalCell wf hfull β γ presentations epsilon event :=
        ⟨hsource, hcut⟩
      rw [Set.indicator_of_mem hbranch, Set.indicator_of_mem hcut,
        Set.indicator_of_mem hsource]
      rfl
    · have hbranch : joint ∉ branchOriginalCell wf hfull β γ presentations epsilon event :=
        fun h => hcut h.2
      rw [Set.indicator_of_notMem hbranch, Set.indicator_of_notMem hcut]
  · have hbranch : joint ∉ branchOriginalCell wf hfull β γ presentations epsilon event :=
      fun h => hsource h.1
    rw [Set.indicator_of_notMem hbranch]
    by_cases hcut : joint ∈ {input | input.1 ∈
        terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}
    · rw [Set.indicator_of_mem hcut, Set.indicator_of_notMem hsource]
    · rw [Set.indicator_of_notMem hcut]

end Staged

/-- Proposition 8.18 (8.9) for arbitrary staged splittings, including before
and between deletions. Each summand is the SAME original literal Q composed
with the proved contact reconstruction, multiplied by exactly one branch
restriction. The restored clock kernels are eliminated by the proved
one-step contact law and prefix inequality, not by renaming the observable. -/
theorem literal_indicator_le_sum_sameOriginal {source : MoleculeData} (wf : source.WellFormed)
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
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) ≤
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        (Staged.branchOriginalCell wf hfull β γ sourcePresentations epsilon event).indicator
          (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon literalQ) joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  intro literalQ
  have measurableLiteral : Measurable literalQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))
  have key := literal_indicator_eq_sum_actual wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent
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
      ((measurableLiteral.indicator
        ((Staged.measurableSet_cumulativeCell hfull (.done source wf) β).inter hevent)).comp
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable)
      ((nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (Staged.target β).incidence)).symm joint)
  · simp only [Set.indicator_of_notMem hcut, le_refl]

/-- Proposition 8.18 (8.8): a cutting sequence, including its deletion
prefix, has one actual final tree and retains the SAME original literal Q
under the proved contact-coordinate reconstruction. No branch restriction
or restored clock integral remains on the right-hand side. -/
theorem cutting_sequence_le_sameOriginal {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source) (h : s.NoSplit)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon literalQ ≤
      ∫⁻ joint,
        literalQ (Staged.branchOriginalReader wf hfull (Staged.cuttingBranch s h)
          sourcePresentations epsilon joint)
        ∂(choices (Staged.cuttingBranch s h)).measure
          (CutStaged.finalTree
            (CutStaged.cuttingBranch (Staged.cutStaged (Staged.cuttingBranch s h))
              (Staged.cutStaged_cuttingBranch_noSplit s h))) hd hepsilon := by
  intro literalQ
  have key := literal_indicator_le_sum_sameOriginal wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon Set.univ MeasurableSet.univ
  dsimp only at key
  rw [Staged.sum_branch_cutting s h, CutStaged.sum_branch_cutting _
    (Staged.cutStaged_cuttingBranch_noSplit s h)] at key
  simpa only [Staged.branchOriginalCell, Staged.cumulativeCell_cuttingBranch,
    CutStaged.finalCell_cuttingBranch, terminalCell, Set.univ_inter, Set.preimage_univ,
    Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Staged.branchOriginalQ,
    Function.comp_apply] using key

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
