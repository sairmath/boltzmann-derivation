module

public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentTrace
public import Boltzmann.Estimates.Prop1215OptionTwoFirstPartition
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# The actual inner component chronology and its final UP

Start on the printed first free output with the literal original V and
upper/middle partition. Execute a terminating chain of genuine current
component cuts, each followed by its native original DOWN. Finally run
original UP on the same last upper-only molecule. The changing one-bond
decisions and their Four sum are recorded; equality of that free-decision
count to unchanged original G remains a separate transport obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Original first-cut data construct a complete chronological sequence
of actual component DOWN blocks followed by UP on its same terminal
upper molecule. No native geometry or execution is assumed. -/
theorem q1215_option2_actual_inner_chronology
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    ∃ (U : core.incidence.proposition1217UD)
        (last : MoleculeData) (_wfLast : last.WellFormed) (W : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ)
        (upSteps : List (UpState last.incidence × Finset last.incidence.Atom))
        (upFin : UpState last.incidence) (upT : last.incidence.proposition1217Tally),
      U.state = Finset.univ ∧
      U.lower = Finset.univ.filter (fun a => (atoms a).val ∈ V) ∧
      U.upper = Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      q1215OptionTwoActualComponentTrace core U tallies last W n ∧
      W.state = Finset.univ ∧ W.lower = ∅ ∧ W.upper = Finset.univ ∧
      last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧
        (∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum = n ∧
      last.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = last.incidence.proposition1218UpCutSteps upSteps ∧
      upT.fourCount = last.incidence.toyUpCount last.incidence.PieceIsFour upSteps ∧
      upT.thirtyThreeBCount = 0 ∧ upT.fortyFourCount = 0 ∧
      upT.fourCount ≤ (Finset.univ.filter (fun c : last.incidence.BondComponent Finset.univ =>
        ∀ a ∈ last.incidence.toyBondComponentAtoms Finset.univ c, last.incidence.degreeIn Finset.univ a = 4)).card ∧
      (∀ (d : ℕ) (D : last.incidence.SplittingData d),
        upT.goodCount D = last.incidence.toyUpCount (fun S A => last.incidence.IsGoodPiece S A D) upSteps) := by
  classical
  intro hbond V first core atoms
  let wfCore := generalCutOutputData_wellFormed data wf first true
  let F := core.incidence
  obtain ⟨U, uWhole, uUpper, uLower, fullCore, direction, forestCore⟩ :=
    q1215_option2_actual_first_partition data wf full R empty ordered lower upper loHi Y forest
  have lowerFull : F.r106IsFullIn U.state U.lower := by
    intro a _
    rw [uWhole, F.degreeIn_univ_eq_degree wfCore.linePathWellFormed wfCore.parentAcyclic]
    exact (F.forall_degree_eq_four_iff_isFull wfCore.linePathWellFormed wfCore.parentAcyclic
      wfCore.atomsHaveTwoTopPorts wfCore.atomsHaveTwoBottomPorts).mpr fullCore a
  have noTop : F.NoCTopFixedEndIn U.state U.upper := by
    intro p _ _ _ fixedPort
    rw [uWhole, F.portForm_univ] at fixedPort
    exact F.isFull_iff_no_fixedEnd.mp fullCore _ fixedPort
  obtain ⟨last, wfLast, W, tallies, n, trace, wWhole, lowerEmpty, upperWhole,
      regularLast, noTwoLast, noTopLast, valid, fourSum⟩ :=
    q1215_option2_actual_component_iteration core wfCore
      (generalCutOutputData_isRegular data wf first regular true)
      (p1218_actual_output_noTwoOvSegments data wf noTwo first true)
      U uWhole direction lowerFull forestCore noTop
  have finalGuard : last.incidence.NoCTopFixedEndIn Finset.univ Finset.univ := by
    simpa only [wWhole, upperWhole] using noTopLast
  obtain ⟨upSteps, upFin, upT, upRun, upFinish, upStart, upRecorded, upFour, upGood⟩ :=
    proposition1218_up_exists_complete_tally wfLast.linePathWellFormed wfLast.parentAcyclic
      regularLast wfLast.atomsHaveTwoTopPorts wfLast.atomsHaveTwoBottomPorts noTwoLast Finset.univ finalGuard
  have invariant : last.incidence.UpInvariant (⟨Finset.univ, ∅, ∅⟩ : UpState last.incidence) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun a equal => False.elim ((Finset.singleton_ne_empty a) equal.symm)⟩
  have mono : last.incidence.MonoProperty (⟨Finset.univ, ∅, ∅⟩ : UpState last.incidence) := by
    constructor
    · intro p member
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using finalGuard
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    wfLast.linePathWellFormed wfLast.parentAcyclic regularLast wfLast.atomsHaveTwoTopPorts
    wfLast.atomsHaveTwoBottomPorts noTwoLast upRun invariant mono upRecorded
  have budget := last.incidence.toyUpTrace_count_le_full_components
    wfLast.linePathWellFormed wfLast.parentAcyclic regularLast wfLast.atomsHaveTwoTopPorts
    wfLast.atomsHaveTwoBottomPorts upRun.upTrace invariant mono
  refine ⟨U, last, wfLast, W, tallies, n, upSteps, upFin, upT,
    uWhole, uLower, uUpper, trace, wWhole, lowerEmpty, upperWhole, regularLast, noTwoLast, valid, fourSum,
    upRun, upFinish, upStart, upRecorded, upFour, noB, no44, ?_, upGood⟩
  rw [upFour]
  simpa only [Finset.subset_univ, and_true] using budget

end Boltzmann.HardSphere
