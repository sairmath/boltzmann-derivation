module

public import Boltzmann.Molecule.ActualOperationFinal

/-!
# Exact restored observables and current cutting-stage restrictions

Locked source: arXiv:2408.07818v3, Definitions 8.9 and 8.10,
Proposition 8.18, printed pages 70 and 74.

The deletion-stage observable here retains the actual deleted clock kernels.
The recursive indicator/restoration identity does not by itself identify
that function with the paper's unchanged original Q times one indicator.
The same-original-Q comparison is a separate contact-reconstruction endpoint.

Cutting-stage cells are read on the complete actual final terminal chart.
The full-state chart preserves signed clocks, copied fixed parameters and
empty-edge phases. Refining an atom-free leaf leaves the source-side joint
measure unchanged; no phase measure is replaced by unit mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization ActualTerminalCoordinateChart
open ActualCutTreeFinalComponentOrder MoleculeData.GeneralCutComponents
open ActualODeletionPrefixClockBlock ActualODeletionZeroExpansion
open ActualSingletonClockReadback HistoricalClockProduct NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open ODeletionPrefixAppend
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## 1. Schedules along a concatenation -/

theorem traceSchedule_append :
    ∀ {a b c : MoleculeData} (p : ODeletionPrefix a b) (q : ODeletionPrefix b c)
      (schedule : a.incidence.Definition73AtomLinearization),
      traceSchedule (append p q) schedule = traceSchedule q (traceSchedule p schedule)
  | _, _, _, .done _ _, _, _ => rfl
  | _, _, _, .step _ rest, q, _ => traceSchedule_append rest q _

theorem tracePresentations_append :
    ∀ {a b c : MoleculeData} (p : ODeletionPrefix a b) (q : ODeletionPrefix b c)
      (presentations : a.incidence.Definition73AtomBranchPresentationFamily),
      tracePresentations (append p q) presentations =
        tracePresentations q (tracePresentations p presentations)
  | _, _, _, .done _ _, _, _ => rfl
  | _, _, _, .step _ rest, q, _ => tracePresentations_append rest q _

/-! ## 2. Monotonicity of restoration (a tool for legal upper bounds) -/

theorem restoredObservable_step_done_mono {source target : MoleculeData}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q₁ Q₂ : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (h₁ : Measurable Q₁) (h₂ : Measurable Q₂) (hle : Q₁ ≤ Q₂) :
    restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon Q₁ ≤
      restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon Q₂ := by
  intro state
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  show clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl
      (fun history => Q₁ (chart.symm history)) (chart (zeroExpansion deletion state)) ≤
    clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl
      (fun history => Q₂ (chart.symm history)) (chart (zeroExpansion deletion state))
  rw [clockBlockObservable_singleton_state schedule deletion.sourceWellFormed.linePathWellFormed
      presentations deletion.site.atom epsilon (zeroExpansion deletion state) Q₁ h₁,
    clockBlockObservable_singleton_state schedule deletion.sourceWellFormed.linePathWellFormed
      presentations deletion.site.atom epsilon (zeroExpansion deletion state) Q₂ h₂]
  exact lintegral_mono fun time => hle _

/-- Restoration through any actual prefix is monotone. -/
theorem restoredObservable_mono :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (schedule : source.incidence.Definition73AtomLinearization)
      (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      {Q₁ Q₂ : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
      (_ : Measurable Q₁) (_ : Measurable Q₂) (_ : Q₁ ≤ Q₂),
      restoredObservable trace schedule presentations epsilon Q₁ ≤
        restoredObservable trace schedule presentations epsilon Q₂
  | _, _, .done _ _, _, _, _, _, _, _, _, hle => hle
  | _, _, .step first rest, schedule, presentations, epsilon, _, _, h₁, h₂, hle =>
      restoredObservable_mono rest _ _ epsilon
        (measurable_restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
          presentations epsilon h₁)
        (measurable_restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
          presentations epsilon h₂)
        (restoredObservable_step_done_mono first schedule presentations epsilon h₁ h₂ hle)

/-! ## 3. The restored observable along a staged branch -/

namespace Staged

/-- The exact restored observable after the deletion phase of a branch.
Starting from `Q` on the current all-edge variables: a deletion restores its
clock block; a splitting multiplies the current observable by the indicator
of its cell read on the current variables (Definition 8.9 at that stage). -/
def stagedRestoredObservable : {cur : MoleculeData} → {s : Staged d cur} → cur.IsFull → (β : Branch s) →
    cur.incidence.Definition73AtomLinearization →
    cur.incidence.Definition73AtomBranchPresentationFamily → ℝ →
    (Definition73AllEdgeRealAssociatedVariables d cur.incidence → ℝ≥0∞) →
    Definition73AllEdgeRealAssociatedVariables d (target β).incidence → ℝ≥0∞
  | _, .cutPhase _ _, _, .cutPhase => fun _ _ _ Q => Q
  | _, .delete first _, hfull, .delete β => fun schedule presentations epsilon Q =>
      stagedRestoredObservable (first.target_isFull hfull) β
        first.targetWellFormed.parentAcyclic.definition73AtomLinearization
        first.targetWellFormed.definition73AtomBranchPresentationFamily epsilon
        (restoredObservable (.step first (.done _ first.targetWellFormed))
          schedule presentations epsilon Q)
  | _, .split _ cells _ _ _, hfull, .split j β => fun schedule presentations epsilon Q =>
      stagedRestoredObservable hfull β schedule presentations epsilon
        (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm ⁻¹'
          cells j).indicator Q)

theorem measurable_stagedRestoredObservable :
    ∀ {cur : MoleculeData} {s : Staged d cur} (hfull : cur.IsFull) (β : Branch s)
      (schedule : cur.incidence.Definition73AtomLinearization)
      (presentations : cur.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      {Q : Definition73AllEdgeRealAssociatedVariables d cur.incidence → ℝ≥0∞},
      Measurable Q → Measurable (stagedRestoredObservable hfull β schedule presentations epsilon Q)
  | _, .cutPhase _ _, _, .cutPhase, _, _, _, _, hQ => hQ
  | _, .delete first _, hfull, .delete β, schedule, presentations, epsilon, _, hQ =>
      measurable_stagedRestoredObservable (first.target_isFull hfull) β _ _ epsilon
        (measurable_restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
          presentations epsilon hQ)
  | _, .split _ _ _ hmeas _, hfull, .split j β, schedule, presentations, epsilon, _, hQ =>
      measurable_stagedRestoredObservable hfull β schedule presentations epsilon
        (hQ.indicator ((hmeas j).preimage
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable))

/-- **Precise identification.**  The restored observable of `Q 1_{P ∩ cell β}`
(every cell of `β` pulled back to the original variables) is the recursive
observable `stagedRestoredObservable` of `Q 1_P`: each splitting is read at its own
stage, on its own variables, and every later deletion restores it further. -/
theorem restored_eq_stagedRestoredObservable {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} {s : Staged d cur} (before : ODeletionPrefix source cur) (β : Branch s)
      (schedule : source.incidence.Definition73AtomLinearization)
      (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (event : Set (Definition73RealAssociatedVariables d source.incidence))
      (_ : MeasurableSet event)
      (f : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) (_ : Measurable f),
      restoredObservable (traceFrom before β) schedule presentations epsilon
          (fun state => (cumulativeCell hfull before β ∩ event).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
        stagedRestoredObservable (before.target_isFull hfull) β (traceSchedule before schedule)
          (tracePresentations before presentations) epsilon
          (restoredObservable before schedule presentations epsilon
            (fun state => event.indicator f
              ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)))
  | _, .cutPhase _ _, before, .cutPhase, schedule, presentations, epsilon, event, _, f, _ => by
      show restoredObservable before schedule presentations epsilon
          (fun state => (Set.univ ∩ event).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
        restoredObservable before schedule presentations epsilon
          (fun state => event.indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))
      simp only [Set.univ_inter]
  | _, .delete first _, before, .delete β, schedule, presentations, epsilon, event, hevent,
      f, hf => by
      show restoredObservable (traceFrom (append before (.step first (.done _ first.targetWellFormed))) β)
          schedule presentations epsilon
          (fun state => (cumulativeCell hfull (append before (.step first (.done _ first.targetWellFormed))) β
            ∩ event).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) = _
      rw [restored_eq_stagedRestoredObservable hfull (append before (.step first (.done _ first.targetWellFormed)))
        β schedule presentations epsilon event hevent f hf, traceSchedule_append,
        tracePresentations_append, restoredObservable_append]
      rfl
  | _, .split _ cells _ hmeas _, before, .split j β, schedule, presentations, epsilon, event, hevent,
      f, hf => by
      have hset : (pullbackCell before hfull (cells j) ∩ cumulativeCell hfull before β) ∩ event =
          cumulativeCell hfull before β ∩ (pullbackCell before hfull (cells j) ∩ event) := by
        rw [Set.inter_assoc, Set.inter_left_comm]
      have hfun : (fun state => ((pullbackCell before hfull (cells j) ∩ cumulativeCell hfull before β)
            ∩ event).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
          (fun state => (cumulativeCell hfull before β ∩
            (pullbackCell before hfull (cells j) ∩ event)).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) := by
        funext state
        rw [hset]
      show restoredObservable (traceFrom before β) schedule presentations epsilon
          (fun state => ((pullbackCell before hfull (cells j) ∩ cumulativeCell hfull before β)
            ∩ event).indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
        stagedRestoredObservable (before.target_isFull hfull) β (traceSchedule before schedule)
          (tracePresentations before presentations) epsilon
          (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            (before.target_isFull hfull)).symm ⁻¹' cells j).indicator
            (restoredObservable before schedule presentations epsilon
              (fun state => event.indicator f
                ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))))
      rw [hfun, restored_eq_stagedRestoredObservable hfull before β schedule presentations epsilon _
        ((measurableSet_pullbackCell before hfull (hmeas j)).inter hevent) f hf,
        restoredObservable_indicator_pullbackCell before hfull schedule presentations epsilon
          (cells j) (hmeas j) event hevent f hf]

end Staged

/-! ## 4. The cutting-phase restriction on the final terminal coordinates -/

namespace CutStaged

variable {data : MoleculeData} {wf : data.WellFormed}

/-- Read the terminal coordinates of the tree current at a node from the
terminal coordinates of the final tree of a branch: the composite of the
coarse readers of every later cut. -/
def coarsenTo : {tree : CutTree data wf} → {cs : CutStaged d tree} → (γ : Branch cs) →
    ((terminal : TerminalComponent (finalTree γ)) →
      Definition73RealAssociatedVariables d (terminalData (finalTree γ) terminal).incidence) →
    (terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence
  | _, .leaf, .leaf => fun input => input
  | tree, .cut k hk A _ _, .cut b => fun input =>
      coarsen d tree (blockLeaf tree k hk) A (coarsenTo b input)
  | _, .split _ _ _ _ _, .split _ b => fun input => coarsenTo b input

/-- The composite coarse reader is the composite of the actual charts. -/
theorem coarsenTo_eq :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (γ : Branch cs)
      (input : (terminal : TerminalComponent (finalTree γ)) →
        Definition73RealAssociatedVariables d (terminalData (finalTree γ) terminal).incidence),
      coarsenTo γ input =
        terminalMeasurableEquiv tree d ((terminalMeasurableEquiv (finalTree γ) d).symm input)
  | _, .leaf, .leaf, input => (MeasurableEquiv.apply_symm_apply _ input).symm
  | tree, .cut k hk A _ _, .cut b, input => by
      show coarsen d tree (blockLeaf tree k hk) A (coarsenTo b input) = _
      rw [coarsenTo_eq b input, coarsen_eq, MeasurableEquiv.symm_apply_apply]
      rfl
  | _, .split _ _ _ _ _, .split _ b, input => coarsenTo_eq b input

/-- A cell decided on the tree current at a node, read on the final tree. -/
theorem terminalCell_coarsenTo {tree : CutTree data wf} {cs : CutStaged d tree} (γ : Branch cs)
    (cell : Set ((terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)) :
    terminalCell d tree cell = terminalCell d (finalTree γ) (coarsenTo γ ⁻¹' cell) := by
  ext input
  simp only [terminalCell, Set.mem_preimage, coarsenTo_eq, MeasurableEquiv.symm_apply_apply]

/-- **The cutting-phase restriction of a branch on the terminal coordinates
of its final actual tree**: every splitting decided along the branch, read
through the coarse readers of the later cuts. -/
def finalCell : {tree : CutTree data wf} → {cs : CutStaged d tree} → (γ : Branch cs) →
    Set ((terminal : TerminalComponent (finalTree γ)) →
      Definition73RealAssociatedVariables d (terminalData (finalTree γ) terminal).incidence)
  | _, .leaf, .leaf => Set.univ
  | _, .cut _ _ _ _ _, .cut b => finalCell b
  | _, .split _ cells _ _ _, .split j b => coarsenTo b ⁻¹' cells j ∩ finalCell b

theorem measurableSet_finalCell :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (γ : Branch cs),
      MeasurableSet (finalCell γ)
  | _, .leaf, .leaf => MeasurableSet.univ
  | _, .cut _ _ _ _ _, .cut b => measurableSet_finalCell b
  | _, .split _ _ _ hmeas _, .split j b =>
      ((hmeas j).preimage (measurable_coarsenTo b)).inter (measurableSet_finalCell b)
where
  measurable_coarsenTo {tree : CutTree data wf} {cs : CutStaged d tree} (γ : Branch cs) :
      Measurable (coarsenTo γ) := by
    have : coarsenTo γ = fun input =>
        terminalMeasurableEquiv tree d ((terminalMeasurableEquiv (finalTree γ) d).symm input) :=
      funext (coarsenTo_eq γ)
    rw [this]
    exact (terminalMeasurableEquiv tree d).measurable.comp
      (terminalMeasurableEquiv (finalTree γ) d).symm.measurable

/-- **The branch cell is the final cell read through the final chart.** -/
theorem cumulativeCell_eq_terminalCell_finalCell :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (γ : Branch cs),
      cumulativeCell γ = terminalCell d (finalTree γ) (finalCell γ)
  | _, .leaf, .leaf => by
      show Set.univ = terminalMeasurableEquiv _ d ⁻¹' Set.univ
      rw [Set.preimage_univ]
  | _, .cut _ _ _ _ _, .cut b => cumulativeCell_eq_terminalCell_finalCell b
  | tree, .split _ cells _ _ _, .split j b => by
      show terminalCell d tree (cells j) ∩ cumulativeCell b = _
      rw [cumulativeCell_eq_terminalCell_finalCell b, terminalCell_coarsenTo b (cells j)]
      rfl

end CutStaged

/-! ## 5. The exact restored sum -/

/-- **Exact restored branch sum.**  The original integral of `Q_M 1_P` is the sum
over all actual branches `(β, γ)` of the integral, against the actual
terminal joint measure of the final tree of `γ`, of the restored observable
`Q'_β = stagedRestoredObservable … (Q_M 1_P)` of the deletion phase restricted by the
cutting-phase cell of `γ` read on the final terminal coordinates. -/
theorem literal_indicator_eq_sum_restoredForm {source : MoleculeData} (wf : source.WellFormed)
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
    let originalQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      event.indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) =
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        {input | input.1 ∈ terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}.indicator
          (fun input => Staged.stagedRestoredObservable hfull β sourceSchedule sourcePresentations epsilon
            originalQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (Staged.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  intro literalQ originalQ
  have measurableLiteral : Measurable literalQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))
  have key := literal_indicator_eq_sum_actual wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_)
  have hobs : restoredObservable (Staged.trace wf β) sourceSchedule sourcePresentations epsilon
      (fun state => (Staged.cumulativeCell hfull (.done source wf) β ∩ event).indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
      Staged.stagedRestoredObservable hfull β sourceSchedule sourcePresentations epsilon originalQ :=
    Staged.restored_eq_stagedRestoredObservable hfull (.done source wf) β sourceSchedule sourcePresentations
      epsilon event hevent literalQ measurableLiteral
  have hcell := CutStaged.cumulativeCell_eq_terminalCell_finalCell γ
  refine congrArg₂ MeasureTheory.lintegral rfl (funext fun joint => ?_)
  show {input | input.1 ∈ CutStaged.cumulativeCell γ}.indicator
      (fun input => restoredObservable (Staged.trace wf β) sourceSchedule sourcePresentations epsilon
        (fun state => (Staged.cumulativeCell hfull (.done source wf) β ∩ event).indicator literalQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))
        ((nonfullFixedCoordinateMeasurableEquiv (d := d)
          (M := (Staged.target β).incidence)).symm input)) joint = _
  rw [hcell, hobs]

/-- Inequality form of the exact restored sum; the same-Q endpoint is separate. -/
theorem literal_indicator_le_sum_restoredForm {source : MoleculeData} (wf : source.WellFormed)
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
    let originalQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      event.indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) ≤
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        {input | input.1 ∈ terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)}.indicator
          (fun input => Staged.stagedRestoredObservable hfull β sourceSchedule sourcePresentations epsilon
            originalQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (Staged.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon :=
  le_of_eq (literal_indicator_eq_sum_restoredForm wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent)

/-! ## 6. Redundant cuts of atom-free leaves -/

/-- Every block of the schedule is atom-nonempty. -/
theorem ne_empty_of_mem_blocks {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {S : Finset data.incidence.Atom} (h : S ∈ blocks tree) : S ≠ ∅ := by
  rw [blocks_eq_filter_leafAtoms, List.mem_filter] at h
  simpa using h.2

/-- The schedule never addresses an atom-free leaf. -/
theorem leafAtoms_blockLeaf_ne_empty {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (k : ℕ) (hk : k < (blocks tree).length) :
    leafAtoms tree (blockLeaf tree k hk) ≠ ∅ := by
  have hmem : leafAtoms tree (blockLeaf tree k hk) ∈ blocks tree :=
    List.mem_of_getElem? (blocks_getElem?_blockLeaf tree k hk)
  exact ne_empty_of_mem_blocks tree hmem

/-- The outputs of a cut of an atom-free molecule are atom-free. -/
theorem univ_output_eq_empty {data : MoleculeData} (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (hne : (Finset.univ : Finset data.incidence.Atom) = ∅) :
    (Finset.univ : Finset (generalCutOutputData data wf selection side).incidence.Atom) = ∅ := by
  haveI : IsEmpty data.incidence.Atom := Finset.univ_eq_empty_iff.mp hne
  haveI : IsEmpty (generalCutOutputData data wf selection side).incidence.Atom :=
    Function.isEmpty (outputAtomEmbedding data wf selection side)
  exact Finset.univ_eq_empty

/-- **A cut of an atom-free leaf leaves the blocks unchanged.** -/
theorem blocks_graftLeaf_of_atomFree {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom),
      leafAtoms tree leaf = ∅ → blocks (graftLeaf tree leaf A) = blocks tree
  | .leaf data wf, _, A, h => by
      have hne : (Finset.univ : Finset data.incidence.Atom) = ∅ := by
        rw [leafAtoms_leaf] at h
        exact h
      show ((blocks (.leaf (generalCutOutputData data wf (Finset.univ.filter (· ∈ A)) true) _)).map
          (Finset.map (outputAtomEmbedding _ _ _ true)) ++
        (blocks (.leaf (generalCutOutputData data wf (Finset.univ.filter (· ∈ A)) false) _)).map
          (Finset.map (outputAtomEmbedding _ _ _ false))) = optionalAtoms Finset.univ
      show ((optionalAtoms Finset.univ).map (Finset.map (outputAtomEmbedding _ _ _ true)) ++
        (optionalAtoms Finset.univ).map (Finset.map (outputAtomEmbedding _ _ _ false))) =
        optionalAtoms Finset.univ
      rw [optionalAtoms_of_eq (univ_output_eq_empty wf _ true hne),
        optionalAtoms_of_eq (univ_output_eq_empty wf _ false hne), optionalAtoms_of_eq hne]
      rfl
  | .cut selection free fixed, ℓ, A, h => by
      rcases ℓ with ℓ | ℓ
      · have hfree : leafAtoms free ℓ = ∅ := by
          rw [leafAtoms_inl] at h
          exact Finset.map_eq_empty.mp h
        show ((blocks (graftLeaf free ℓ (childSelection _ _ selection true A))).map
            (Finset.map (outputAtomEmbedding _ _ selection true)) ++
          (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))) =
          ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))
        rw [blocks_graftLeaf_of_atomFree free ℓ _ hfree]
      · have hfixed : leafAtoms fixed ℓ = ∅ := by
          rw [leafAtoms_inr] at h
          exact Finset.map_eq_empty.mp h
        show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
          (blocks (graftLeaf fixed ℓ (childSelection _ _ selection false A))).map
            (Finset.map (outputAtomEmbedding _ _ selection false))) =
          ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))
        rw [blocks_graftLeaf_of_atomFree fixed ℓ _ hfixed]

/-- **A cut of any leaf leaves the actual terminal joint measure unchanged**;
in particular a redundant cut of an atom-free leaf retains every empty-edge
phase volume. -/
theorem terminalDistributionMeasure_graftLeaf {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    terminalDistributionMeasure (graftLeaf tree leaf A) schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass =
      terminalDistributionMeasure tree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass := by
  rw [terminalDistributionMeasure_eq_original, terminalDistributionMeasure_eq_original]

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
