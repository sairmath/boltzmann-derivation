module

public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Molecule.ActualOperationAssembly
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents
public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
# The actual fixed remainder of the SAME lower half band

The original full source and its produced thin parent order give the UP
entry guard on the literal complement of the lowest-to-upper band. Select
one original UP execution there, before any physical state or restriction.
Its complete tally is executed with the SAME recorded cuts. Every branch
is legal on the actual fixed remainder, preserves its restriction, and has
exactly the recorded components. The original full-component Four budget
is retained. No forest, successful execution, or final count is assumed.

This supplies the fixed continuation needed after the half free program.
The final free-plus-fixed graft and terminal charge count remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual fixed half is completed once on its original carrier. The
tally is chosen before every physical chart restriction, and no second
execution is used to establish the Four or all-leaf readbacks. -/
theorem actual_half_fixed_continuation
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer data.layers.bounds) :
    let A := R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) upper
    ∃ (steps : List (UpState data.incidence × Finset data.incidence.Atom))
        (fin : UpState data.incidence) (T : data.incidence.proposition1217Tally),
      data.incidence.ToyUpRun (⟨Aᶜ, ∅, ∅⟩ : UpState data.incidence) steps fin ∧
      fin.remaining = ∅ ∧ T.start = Aᶜ ∧
      T.steps = data.incidence.proposition1218UpCutSteps steps ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter
        (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
        data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (restriction : Set (Definition73RealAssociatedVariables d data.incidence)),
        let tree := OperationTree.ofCuts data.incidence
          (Definition73RealAssociatedVariables d data.incidence) (T.steps.map Prod.snd) 0
        let state : OperationTree.State data.incidence
            (Definition73RealAssociatedVariables d data.incidence) :=
          ⟨CutMolecule.optional (CutComponent.remainderOf data.incidence Aᶜ), restriction⟩
        tree.IsCuttingSequence ∧ SplitCertified tree ∧ tree.subCases = 1 ∧
          ∀ branch : tree.Branch,
            Branch.cells branch = Set.univ ∧ branch.Legal state ∧
              branch.run state = ⟨q1217TallyComponents T, restriction⟩ := by
  intro A
  have sameUpper : Aᶜ = R.atomsThinIoi upper := by
    ext atom
    have least := layerSelectionLowestThin_le data.layers.bounds (R.thinLayer atom)
    simp only [A, Finset.mem_compl, R.mem_atomsThinIcc, R.mem_atomsThinIoi,
      empty, Finset.notMem_empty, not_false_eq_true, true_and,
      ThinLayer.Le, ThinLayer.Lt] at least ⊢
    omega
  have guards := data.incidence.q1215_actual_thin_band_no_fixed_sides R
    wf.linePathWellFormed full empty ordered
    (layerSelectionLowestThin data.layers.bounds) upper
    (layerSelectionLowestThin_le data.layers.bounds upper)
  have noTop : data.incidence.NoCTopFixedEndIn Aᶜ Aᶜ := by
    have guard : data.incidence.NoCTopFixedEndIn Aᶜ (R.atomsThinIoi upper) := guards.1
    simpa only [← sameUpper] using guard
  have regular := data.incidence.isRegular_of_isFull full
  obtain ⟨steps, fin, T, trace, terminal, start, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo Aᶜ noTop
  have invariant : data.incidence.UpInvariant (⟨Aᶜ, ∅, ∅⟩ : UpState data.incidence) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : data.incidence.MonoProperty (⟨Aᶜ, ∅, ∅⟩ : UpState data.incidence) := by
    constructor
    · intro port member
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have excluded := proposition1218_upRun_tally_noExceptional wf.linePathWellFormed
    wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    noTwo trace invariant mono recorded
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts noTwo trace invariant mono recorded
  have fourBound := data.incidence.toyUpTrace_count_le_full_components
    wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts trace.upTrace invariant mono
  refine ⟨steps, fin, T, trace, terminal, start, recorded, noB, no44, ?_, ?_, ?_⟩
  · rw [four]
    exact fourBound
  · intro sa member
    rcases T.elementary sa member with two | three | four | pair | exceptional
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · by_cases pairA : data.incidence.PieceIsThirtyThreeA sa.1 sa.2
      · exact Or.inr (Or.inr (Or.inr pairA))
      · exact ((excluded sa member).1 ⟨pair, pairA⟩).elim
    · exact ((excluded sa member).2 exceptional).elim
  · intro d restriction tree state
    obtain ⟨cutting, count, legal, run⟩ := q1217_actual_tally_operation
      (Definition73RealAssociatedVariables d data.incidence) T restriction
    have certificate := splitCertified_of_isCuttingSequence tree cutting
    refine ⟨cutting, certificate, count, ?_⟩
    intro branch
    let canonical := OperationTree.branchOfCuts data.incidence
      (Definition73RealAssociatedVariables d data.incidence) (T.steps.map Prod.snd) 0
    have same : branch = canonical :=
      (eq_cuttingBranch tree cutting branch).trans
        (eq_cuttingBranch tree cutting canonical).symm
    rw [same]
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_cuttingBranch tree cutting canonical]
      exact cells_cuttingBranch tree cutting
    · simpa only [state, start] using legal
    · simpa only [state, start] using run

end
end Boltzmann.HardSphere.Proposition97Qualified
