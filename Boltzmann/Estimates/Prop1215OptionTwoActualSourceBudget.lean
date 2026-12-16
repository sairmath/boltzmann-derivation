module

public import Boltzmann.Estimates.Prop1215OptionTwoTraceUpperBudget
public import Boltzmann.Estimates.Prop1215OptionTwoFirstOriginalDecisionCount
public import Boltzmann.Estimates.Prop1215OptionTwoFirstPartition
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# The actual Option 2 inner chronology with original G

Execute the genuine changing-carrier component sequence from the printed
first free output, then original UP on that same terminal molecule.
The component DOWN Four sum is exactly unchanged original G, by the
proved per-step decrement and the literal first-output component reader.
The same terminal UP Four count is charged back to components of the
original upper-plus-middle region through the upper full-component budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Original source data construct the genuine chronological component
DOWN sequence with exactly original G Four pieces, followed by original
UP on its same terminal upper molecule, with the latter budget expressed
on the original upper-plus-middle region. -/
theorem q1215_option2_actual_inner_chronology_source_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    ∃ (U : core.incidence.proposition1217UD)
        (last : MoleculeData) (_wfLast : last.WellFormed) (W : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally))
        (upSteps : List (UpState last.incidence × Finset last.incidence.Atom))
        (upFin : UpState last.incidence) (upT : last.incidence.proposition1217Tally),
      U.state = Finset.univ ∧
      U.lower = Finset.univ.filter (fun a => (atoms a).val ∈ V) ∧
      U.upper = Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      q1215OptionTwoActualComponentTrace core U tallies last W
        (data.incidence.definition1214LayerG hbond R lower upper Y) ∧
      W.state = Finset.univ ∧ W.lower = ∅ ∧ W.upper = Finset.univ ∧
      last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧
        (∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum =
        data.incidence.definition1214LayerG hbond R lower upper Y ∧
      last.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = last.incidence.proposition1218UpCutSteps upSteps ∧
      upT.fourCount = last.incidence.toyUpCount last.incidence.PieceIsFour upSteps ∧
      upT.thirtyThreeBCount = 0 ∧ upT.fortyFourCount = 0 ∧
      upT.fourCount ≤ data.incidence.bondComponentNumber
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum + upT.fourCount ≤
        data.incidence.definition1214LayerG hbond R lower upper Y +
          data.incidence.bondComponentNumber (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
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
  have initialCount : q1215OptionTwoFreeComponentNumber core.incidence
      wfCore.linePathWellFormed.bondOrientation U.lower U.upper =
        data.incidence.definition1214LayerG hbond R lower upper Y := by
    rw [uLower, uUpper]
    exact q1215_option2_actual_first_free_count_eq_original_G data wf R empty ordered lower upper loHi Y yMiddle
  have nEq := (q1215_option2_actual_trace_exhausted_count wfCore
    (generalCutOutputData_isRegular data wf first regular true) uWhole direction lowerFull forestCore noTop
      trace lowerEmpty).trans initialCount
  rw [nEq] at trace fourSum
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
  have terminalBudget := proposition1218_upTrace_count_le_fullComponentNumber wfLast.linePathWellFormed
    wfLast.parentAcyclic regularLast wfLast.atomsHaveTwoTopPorts wfLast.atomsHaveTwoBottomPorts
    (U := W) upRun.upTrace invariant mono (by change Finset.univ ⊆ W.upper; rw [upperWhole])
  have tracedBudget := q1215_option2_actual_trace_upper_budget wfCore
    (generalCutOutputData_isRegular data wf first regular true) uWhole direction lowerFull forestCore noTop trace
  have initialBudget : core.incidence.proposition1217FullComponentNumber U ≤
      data.incidence.bondComponentNumber (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    have allComponents : core.incidence.proposition1217FullComponentNumber U ≤
        core.incidence.bondComponentNumber U.upper := by
      unfold proposition1217FullComponentNumber
      have inject := Nat.card_le_card_of_injective
        (fun c : {c : core.incidence.BondComponent U.upper //
          ∀ a ∈ core.incidence.componentOfClass U.upper c, core.incidence.degreeIn U.state a = 4} => c.val)
        Subtype.val_injective
      simpa only [Nat.card_eq_fintype_card, core.incidence.def128_card_bondComponent] using inject
    have region := q1215_actual_free_region_component_count_le data wf first
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) Finset.subset_union_left
    rw [uUpper] at allComponents
    exact allComponents.trans region
  have budget : upT.fourCount ≤ data.incidence.bondComponentNumber
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    rw [upFour]
    exact terminalBudget.trans (tracedBudget.trans initialBudget)
  refine ⟨U, last, wfLast, W, tallies, upSteps, upFin, upT,
    uWhole, uLower, uUpper, trace, wWhole, lowerEmpty, upperWhole, regularLast, noTwoLast, valid, fourSum,
    upRun, upFinish, upStart, upRecorded, upFour, noB, no44, budget, ?_, upGood⟩
  rw [fourSum]
  exact Nat.add_le_add_left budget _

end Boltzmann.HardSphere
