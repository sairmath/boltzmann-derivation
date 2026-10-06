module

public import Boltzmann.Molecule.ActualEmptyBottomBoundary
public import Boltzmann.Molecule.EmptyRetainedBottomSource
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Actual empty-cut retained-bottom source and native composition

The original retained-BOTTOM law maps through the literal actual fixed
output reader to that output's independently defined retained-bottom law.
Its current parameter is the literal bottom subtuple of the actual anchored
ALL-fixed boundary, at the SAME supplied original fixed tuple and actual
free STAR/time tuple. The complete original Q is retained by actual recovery.

The FREE law is also independently defined. Empty selected atoms, inherited
noEmpty and true port arity make its entire raw index block empty; only then
does the genuine bottom zero-block theorem give unit Dirac. This yields the
literal FREE-before-FIXED integral, without a top-law substitution, source
matching premise, alignment premise, finite-mass cancellation or new kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomStarFiber

open Classical MeasureTheory RetainedFixedBottomDisintegration

noncomputable section

/-- The literal fixed-bottom subtuple of an ALL-fixed tuple. This projection
alone makes no claim about a source with mixed fixed-end orientations. -/
def allFixedToFixedBottom (d : ℕ) (M : RawIncidence)
    (fixed : Definition73FixedPhaseConfiguration d M) : FixedBottomPhase d M :=
  fun edge => fixed ⟨edge.val.val, edge.property⟩

theorem measurable_allFixedToFixedBottom (d : ℕ) (M : RawIncidence) :
    Measurable (allFixedToFixedBottom d M) :=
  measurable_pi_lambda _ fun edge =>
    measurable_pi_apply (⟨edge.val.val, edge.property⟩ : Definition73FixedEdge M)

/-- Projecting the proved bottom-only expansion returns the SAME supplied
fixed-bottom tuple, including an empty fixed carrier. -/
theorem allFixedToFixedBottom_fixedBottomToAllFixed
    (data : MoleculeData)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (d : ℕ) (fixed : FixedBottomPhase d data.incidence) :
    allFixedToFixedBottom d data.incidence
      (fixedBottomToAllFixed data fixedAreBottom fixed) = fixed := by
  funext edge
  change fixed (fixedEdgeAsBottom data fixedAreBottom ⟨edge.val.val, edge.property⟩) = fixed edge
  apply congrArg fixed
  apply Subtype.ext
  apply Subtype.ext
  rfl

end

end Boltzmann.Molecule.RetainedBottomStarFiber

namespace Boltzmann.Molecule.ActualEmptyBottomSource

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualEmptyFixedOutputEquiv ActualEmptyFixedReadback ActualEmptyCutCollapse
open ActualEmptyBottomBoundary RetainedBottomIsoSource RetainedBottomStarFiber
open TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal

noncomputable section

private theorem emptyFree_zero (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf ∅ true).incidence.atomCount = 0 := by
  letI : IsEmpty (generalCutOutputData data wf ∅ true).incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at impossible
  simpa only [Identity.card] using
    (Fintype.card_eq_zero (α := (generalCutOutputData data wf ∅ true).incidence.Atom))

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
  letI := isEmpty_edges_of_zero_atoms_noEmpty
    (generalCutOutputData data wf ∅ true) (generalCutOutputData_wellFormed data wf ∅ true)
    (emptyFree_zero data wf) (generalCutOutput_noEmpty data wf noEmpty ∅ true)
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

private theorem emptyFixed_currentBottomBoundary
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    allFixedToFixedBottom d (generalCutOutputData data wf ∅ false).incidence
        (generalCutOutputFixedParameters data wf ∅ d false
          (generalCutAnchoredParameters data wf ∅ d
            (fixedBottomToAllFixed data fixedAreBottom fixed)
            (definition73RestrictStarPhase d
              (generalCutOutputData data wf ∅ true).incidence free.1, free.2))) =
      fixedPhaseEquiv (emptyFixedIso data wf noEmpty).symm d fixed := by
  rw [emptyFixed_currentAllFixedBoundary data wf noEmpty fixedAreBottom,
    allFixedToFixedBottom_fixedBottomToAllFixed]

/-- The ACTUAL fixed-output reader maps the original retained-bottom law
to the independent output law at the literal CURRENT bottom subtuple.
The full output fixed boundary is proved bottom-only, not assumed matched. -/
theorem map_retainedBottom_empty_fixed
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    (retainedFixedBottomKernel schedule presentations epsilon fixed).map
        (fun state => generalCutOutputState data wf ∅ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) =
      retainedFixedBottomKernel (emptyFixedSchedule data wf schedule)
        (emptyFixedPresentations data wf presentations) epsilon
        (allFixedToFixedBottom d (generalCutOutputData data wf ∅ false).incidence
          (generalCutOutputFixedParameters data wf ∅ d false
            (generalCutAnchoredParameters data wf ∅ d
              (fixedBottomToAllFixed data fixedAreBottom fixed)
              (definition73RestrictStarPhase d
                (generalCutOutputData data wf ∅ true).incidence free.1, free.2)))) := by
  have reader : (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) =
      (emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d :=
    funext (emptyFixed_actualState data wf noEmpty)
  rw [reader, emptyFixed_currentBottomBoundary data wf noEmpty fixedAreBottom fixed free]
  exact map_retainedFixedBottomKernel_iso (emptyFixedIso data wf noEmpty).symm
    wf.linePathWellFormed schedule (emptyFixedSchedule data wf schedule)
    presentations (emptyFixedPresentations data wf presentations) epsilon fixed

/-- The SAME complete original measurable Q is recovered pointwise from
the two actual outputs at every supplied fixed and free tuple. -/
theorem lintegral_retainedBottom_eq_empty_fixed
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ next, Q (recoverOriginalCutPair data wf ∅ d (free, next))
        ∂retainedFixedBottomKernel (emptyFixedSchedule data wf schedule)
          (emptyFixedPresentations data wf presentations) epsilon
          (allFixedToFixedBottom d (generalCutOutputData data wf ∅ false).incidence
            (generalCutOutputFixedParameters data wf ∅ d false
              (generalCutAnchoredParameters data wf ∅ d
                (fixedBottomToAllFixed data fixedAreBottom fixed)
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wf ∅ true).incidence free.1, free.2)))) := by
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
  rw [← map_retainedBottom_empty_fixed data wf noEmpty fixedAreBottom schedule presentations
    epsilon fixed free, lintegral_map htest hreader]
  apply lintegral_congr
  intro state
  rw [recover_empty_read data wf noEmpty free state]

/-- BOTH output laws are independently defined retained-bottom kernels.
The actual empty FREE block is integrated first, and the surviving FIXED
law reads the literal same-current-free anchored boundary inside the integral. -/
theorem lintegral_retainedBottom_eq_empty_native_composition
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ next, Q (recoverOriginalCutPair data wf ∅ d (free, next))
        ∂retainedFixedBottomKernel (emptyFixedSchedule data wf schedule)
          (emptyFixedPresentations data wf presentations) epsilon
          (allFixedToFixedBottom d (generalCutOutputData data wf ∅ false).incidence
            (generalCutOutputFixedParameters data wf ∅ d false
              (generalCutAnchoredParameters data wf ∅ d
                (fixedBottomToAllFixed data fixedAreBottom fixed)
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wf ∅ true).incidence free.1, free.2))))
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule data wf ∅ true
            (originalRankWholeCutSchedule data wf ∅ schedule))
          (generalCutOutputBranchPresentationFamily data wf ∅ true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic ∅ presentations)) epsilon
          (allFixedToFixedBottom d (generalCutOutputData data wf ∅ true).incidence
            (generalCutOutputFixedParameters data wf ∅ d true
              (generalCutAnchoredParameters data wf ∅ d
                (fixedBottomToAllFixed data fixedAreBottom fixed) 0))) := by
  rw [EmptyRetainedBottomSource.retainedFixedBottomKernel_eq_dirac_of_zero_atoms_noEmpty
    (generalCutOutputData data wf ∅ true) (generalCutOutputData_wellFormed data wf ∅ true)
    (emptyFree_zero data wf) (generalCutOutput_noEmpty data wf noEmpty ∅ true)
    d _ _ epsilon _ (0 : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence), lintegral_dirac]
  exact lintegral_retainedBottom_eq_empty_fixed data wf noEmpty fixedAreBottom
    schedule presentations epsilon fixed 0 hQ

end

end Boltzmann.Molecule.ActualEmptyBottomSource
