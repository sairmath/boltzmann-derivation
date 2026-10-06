module

public import Boltzmann.Molecule.ActualEmptyCutCollapse
public import Boltzmann.Molecule.RetainedTopIsoSource
public import Boltzmann.Molecule.ActualEmptyFixedReadback
public import Boltzmann.Molecule.ActualEmptyFixedAlignment
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Actual empty-cut fixed source at every current boundary

Literal finite geometry discharges BOTH backward transport alignments.
The existing independent target retained-top kernel is identified with
the image of the existing source kernel under the ACTUAL cut reader.
The original current boundary is preserved pointwise, and the complete
original Q is recovered without a source-matching or event-descent premise.
No original empty component is discarded: noEmpty is explicit here and is
already derived for the actual co-singleton fixed child used downstream.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyFixedSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualEmptyFixedOutputEquiv ActualEmptyFixedReadback ActualEmptyFixedAlignment
open ActualEmptyCutCollapse RetainedTopIsoSource TerminalCutTopCoordinates
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem freeRaw_subsingleton
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (d : ℕ) :
    Subsingleton (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) := by
  letI : IsEmpty (generalCutOutputData data wf ∅ true).incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at impossible
  have zero : (generalCutOutputData data wf ∅ true).incidence.atomCount = 0 := by
    simpa only [Identity.card] using
      (Fintype.card_eq_zero (α := (generalCutOutputData data wf ∅ true).incidence.Atom))
  letI := isEmpty_edges_of_zero_atoms_noEmpty
    (generalCutOutputData data wf ∅ true) (generalCutOutputData_wellFormed data wf ∅ true)
    zero (generalCutOutput_noEmpty data wf noEmpty ∅ true)
  infer_instance

private theorem recover_empty_read
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {d : ℕ} (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    recoverOriginalCutPair data wf ∅ d
        (free, generalCutOutputState data wf ∅ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) = state := by
  letI := freeRaw_subsingleton data wf noEmpty d
  have same : free = generalCutOutputState data wf ∅ true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state) :=
    Subsingleton.elim _ _
  rw [same]
  exact recoverOriginalCutPair_read data wf ∅ d state

/-- The ACTUAL cut reader sends the original retained law to the target's
independently constructed retained law, at the SAME supplied current boundary.
All schedule, ordered-port, chart and volume matching are proved internally. -/
theorem map_retained_empty_fixed
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    (retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed).map
        (fun state => generalCutOutputState data wf ∅ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) =
      retainedFixedTopKernel (emptyFixedSchedule data wf schedule)
        (generalCutOutputData_wellFormed data wf ∅ false).linePathWellFormed
        (emptyFixedPresentations data wf presentations) epsilon
        (outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed free) := by
  have reader : (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) =
      (emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d :=
    funext (emptyFixed_actualState data wf noEmpty)
  rw [reader, emptyFixed_currentBoundary data wf noEmpty fixedAreTop fixed free]
  exact map_retainedFixedTopKernel_iso (emptyFixedIso data wf noEmpty).symm
    schedule wf.linePathWellFormed presentations (emptyFixedSchedule data wf schedule)
    (generalCutOutputData_wellFormed data wf ∅ false).linePathWellFormed
    (emptyFixedPresentations data wf presentations)
    (emptyFixed_rankAlign data wf noEmpty schedule)
    (emptyFixed_presentationAlign data wf noEmpty presentations) epsilon fixed

/-- Every original complete measurable Q is retained under actual recovery.
The empty free state is genuinely unique by port arity and noEmpty, never by
normalizing a zero-atom molecule with possible empty-end volume. -/
theorem lintegral_retained_eq_empty_fixed
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ next, Q (recoverOriginalCutPair data wf ∅ d (free, next))
        ∂retainedFixedTopKernel (emptyFixedSchedule data wf schedule)
          (generalCutOutputData_wellFormed data wf ∅ false).linePathWellFormed
          (emptyFixedPresentations data wf presentations) epsilon
          (outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed free) := by
  have reader : (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) =
      (emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d :=
    funext (emptyFixed_actualState data wf noEmpty)
  have hreader : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) := by
    rw [reader]
    exact ((emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d).measurable
  have htest : Measurable (fun next => Q (recoverOriginalCutPair data wf ∅ d (free, next))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wf ∅ d).comp
      (measurable_const.prodMk measurable_id))
  rw [← map_retained_empty_fixed data wf noEmpty fixedAreTop schedule presentations
    epsilon fixed free, lintegral_map htest hreader]
  apply lintegral_congr
  intro state
  rw [recover_empty_read data wf noEmpty free state]

end

end Boltzmann.Molecule.ActualEmptyFixedSource
