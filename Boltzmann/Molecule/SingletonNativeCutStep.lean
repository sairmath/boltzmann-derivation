module

public import Boltzmann.Molecule.ActualEmptyNativeComposition
public import Boltzmann.Molecule.TerminalFreeCurrentBoundary
public import Boltzmann.Molecule.ActualTerminalNativeRecoveredSource

/-!
# Every actual selection on a singleton-or-zero retained source

This is the common integral step for the existing actual CutTree. Empty
selection uses the independently proved empty source and genuine empty
FREE law; nonempty selection is derived to be the actual terminal singleton.
Both sides use the SAME canonical output ranks, ordered ports and literal
current copied top tuple. No step-law record or source premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SingletonNativeCutStep

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualEmptyNativeComposition ActualTerminalNativeRecoveredSource
open TerminalCutTopCoordinates TerminalCutSchedule GeneralCutOutputScheduleAlignment
open TerminalNativeCutKernel TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalFreeCurrentBoundary
open scoped ENNReal

noncomputable section

/-- No source identity is assumed for either output. The two actual retained
laws reproduce the complete original source at every current fixed tuple. -/
theorem lintegral_retained_eq_native_cut
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (small : data.incidence.atomCount ≤ 1) (selection : Finset data.incidence.Atom)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ next, Q (recoverOriginalCutPair data wf selection d (free, next))
        ∂retainedFixedTopKernel
          (generalCutOutputSchedule data wf selection false
            (originalRankWholeCutSchedule data wf selection schedule))
          (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
          (generalCutOutputBranchPresentationFamily data wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection presentations)) epsilon
          (outputFixedTopFromFreeState data wf selection false fixedAreTop fixed free)
        ∂retainedFixedTopKernel
          (generalCutOutputSchedule data wf selection true
            (originalRankWholeCutSchedule data wf selection schedule))
          (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
          (generalCutOutputBranchPresentationFamily data wf selection true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection presentations)) epsilon
          (outputFixedTopFromFreeState data wf selection true fixedAreTop fixed 0) := by
  by_cases empty : selection = ∅
  · subst selection
    exact lintegral_retained_eq_empty_native_composition data wf noEmpty fixedAreTop
      schedule presentations epsilon fixed hQ
  · obtain ⟨atom, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let last := schedule.indexOf atom
    have bound := last.isLt
    have terminal : last.val + 1 = data.incidence.atomCount := by omega
    have same : selection = {schedule.atomAt last} := by
      have unique : ∀ other : data.incidence.Atom, other = schedule.atomAt last := by
        intro other
        apply schedule.indexOf_injective
        apply Fin.ext
        have otherBound := (schedule.indexOf other).isLt
        rw [schedule.indexOf_atomAt]
        omega
      ext other
      simp only [Finset.mem_singleton]
      constructor
      · intro _
        exact unique other
      · intro _
        rw [(unique other).trans (unique atom).symm]
        exact member
    subst selection
    refine (lintegral_recovered_terminalNativeCut data wf schedule last terminal
      fixedAreTop presentations allC epsilon fixed hQ).trans ?_
    refine (lintegral_terminalNativeCutKernel data wf schedule last terminal
      fixedAreTop presentations epsilon fixed
      (Q := fun pair => Q (recoverOriginalCutPair data wf {schedule.atomAt last} d pair))
      (hQ.comp (measurable_recoverOriginalCutPair data wf {schedule.atomAt last} d))).trans ?_
    rw [terminalFree_currentBoundary data wf schedule last terminal fixedAreTop fixed]
    rfl

end

end Boltzmann.Molecule.SingletonNativeCutStep
