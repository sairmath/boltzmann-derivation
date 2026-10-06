module

public import Boltzmann.Molecule.Cutting.Proposition1211ActualMarkedCutBounds
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstRun
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# SAME marked UP execution as a current complete tally

The actual marked-cut theorem selects one numbered legal UP run. Record its
literal indexed states/pieces, then use the existing current replay once.
No reachability-to-new-run selection is made. Distinct raw 33A sets inject
into the real replay's step inventory; the Four count is charged to the
whole marked molecule by the existing general regular UP trace theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal consecutive indexed entries of an already selected UP run. -/
def q97ActualP1210RecordedEntries {M : RawIncidence} (R : M.p1210Run)
    (first count : ℕ) : List (UpState M × Finset M.Atom) :=
  (List.range count).map (fun offset => (R.state (first + offset), R.piece (first + offset)))

private theorem same_indexed_up_recording {M : RawIncidence} (R : M.p1210Run)
    (count first : ℕ) (inside : first + count ≤ R.length) :
    M.ToyUpRun (R.state first) (q97ActualP1210RecordedEntries R first count)
      (R.state (first + count)) := by
  induction count generalizing first with
  | zero =>
      simpa only [q97ActualP1210RecordedEntries, List.range_zero, List.map_nil, Nat.add_zero]
        using (ToyUpRun.nil (M := M) (R.state first))
  | succ count ih =>
      have step := R.isStep first (by omega)
      have tail := ih (first + 1) (by omega)
      have final : first + 1 + count = first + (count + 1) := by omega
      rw [final] at tail
      have next : M.ToyUpRun (R.state (first + 1))
          ((List.range count).map
            (fun offset => (R.state (first + (offset + 1)), R.piece (first + (offset + 1)))))
          (R.state (first + (count + 1))) := by
        simpa only [q97ActualP1210RecordedEntries, Nat.add_assoc, Nat.add_comm 1] using tail
      simpa only [q97ActualP1210RecordedEntries, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, Nat.add_zero, Nat.succ_eq_add_one]
        using (ToyUpRun.cons step next)

private theorem same_indexed_thirtyThreeA_card_le {M : RawIncidence} (R : M.p1210Run) :
    (M.p1210ActualThirtyThreeAPieces R).card ≤
      M.toyUpCount M.PieceIsThirtyThreeA (q97ActualP1210RecordedEntries R 0 R.length) := by
  let entries := q97ActualP1210RecordedEntries R 0 R.length
  let accepted := entries.filter
    (fun entry => decide (M.PieceIsThirtyThreeA entry.1.remaining entry.2))
  have included : M.p1210ActualThirtyThreeAPieces R ⊆ (accepted.map Prod.snd).toFinset := by
    intro piece member
    obtain ⟨i, shape, same⟩ :=
      (M.mem_p1210ShapedPieces (p1210StepState R.length R.state)
        (p1210StepPiece R.length R.piece) M.PieceIsThirtyThreeA piece).mp member
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨(R.state i.val, R.piece i.val), ?_, same⟩
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      exact ⟨i.val, List.mem_range.mpr i.isLt, by simp only [Nat.zero_add]⟩
    · exact decide_eq_true shape
  calc
    _ ≤ (accepted.map Prod.snd).toFinset.card := Finset.card_le_card included
    _ ≤ (accepted.map Prod.snd).length := (accepted.map Prod.snd).toFinset_card_le
    _ = accepted.length := List.length_map Prod.snd
    _ = _ := rfl

/-- Replay this SAME supplied numbered UP execution once. The input is its
actual run and termination, not a desired count or gain. The complete tally
retains the literal indexed cut list, all point counters and real raw credit. -/
theorem q97_actual_same_indexed_up_complete_tally (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (full : M.IsFull) (R : M.p1210Run) (terminal : R.finalState.remaining = ∅) :
    let entries := q97ActualP1210RecordedEntries R 0 R.length
    ∃ T : M.proposition1217Tally,
      M.ToyUpRun M.initialUpState entries R.finalState ∧
      T.start = Finset.univ ∧ T.steps = M.proposition1218UpCutSteps entries ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount = M.toyUpCount M.PieceIsFour entries ∧
      T.fourCount ≤ M.bondComponentNumber Finset.univ ∧
      (M.p1210ActualThirtyThreeAPieces R).card ≤ T.toproposition1217Run.thirtyThreeACount ∧
      ∀ (d : ℕ) (D : M.SplittingData d),
        T.goodCount D = M.toyUpCount (fun S A => M.IsGoodPiece S A D) entries := by
  intro entries
  have recorded : M.ToyUpRun M.initialUpState entries R.finalState := by
    have recorded := same_indexed_up_recording R R.length 0 (by omega)
    simpa only [Nat.zero_add, R.start, p1210Run.finalState] using recorded
  have inv := M.p1210_upInvariant_initialUpState
  have mono := M.monoProperty_initialUpState (M.p1210_noCTopFixedEnd_of_isFull full)
  obtain ⟨T, start, cuts, four, good⟩ :=
    proposition1218_upRun_exists_tally path acyclic regular top bottom noTwo
      recorded inv mono terminal
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    path acyclic regular top bottom noTwo recorded inv mono cuts
  have fullComponents := M.toyUpTrace_count_le_full_components path acyclic regular top bottom
    recorded.upTrace inv mono
  have whole : M.toyUpCount M.PieceIsFour entries ≤ M.bondComponentNumber Finset.univ :=
    fullComponents.trans (by
      have included :
          (Finset.univ.filter (fun component : M.BondComponent Finset.univ =>
            (∀ a ∈ M.toyBondComponentAtoms Finset.univ component,
              M.degreeIn Finset.univ a = 4) ∧
            M.toyBondComponentAtoms Finset.univ component ⊆ M.initialUpState.remaining)) ⊆
            (Finset.univ : Finset (M.BondComponent Finset.univ)) :=
        Finset.filter_subset _ _
      simpa only [Finset.card_univ, M.def128_card_bondComponent] using
        Finset.card_le_card included)
  have credit : (M.p1210ActualThirtyThreeAPieces R).card ≤
      T.toproposition1217Run.thirtyThreeACount := by
    have count : T.toproposition1217Run.thirtyThreeACount =
        M.toyUpCount M.PieceIsThirtyThreeA entries := by
      unfold proposition1217Run.thirtyThreeACount
      rw [cuts]
      apply proposition1218_upCutSteps_count_eq
      intro S shape
      exact Finset.not_nonempty_empty
        (M.proposition1217_pieceIsElementary_nonempty (M.pieceIsElementary_of_pieceIsThirtyThreeA shape))
    rw [count]
    exact same_indexed_thirtyThreeA_card_le R
  refine ⟨T, recorded, ?_, cuts, noB, no44, four, four.le.trans whole, credit, good⟩
  simpa only [initialUpState] using start

/-- Genuine marked (12.21) in the CURRENT tally carrier. One actual marked
UP is selected and the exact same run is recorded/replayed once. The count
is the actual marked component number, not the number of seed indices. -/
theorem q97_actual_marked_cut_current_tally_of_upper_forest
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (Rf : data.layers.Refinement) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (cyclic : ∀ j : J, data.incidence.IsCyclic wf.bondOrientation (X j))
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds)
    (upperForest : data.incidence.IsForestIn wf.bondOrientation (Rf.atomsAtThin zetaPlus))
    (order : ∀ a ∈ Rf.survivors, ∀ b ∈ Rf.survivors,
      data.incidence.Parent a b → (Rf.thinLayer b).Le (Rf.thinLayer a))
    (split : A = Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta)
    (separated : zeta.Lt zetaPlus) :
    let B := Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    ∃ (R : F.p1210Run) (T : F.proposition1217Tally),
      R.finalState.remaining = ∅ ∧
      T.start = Finset.univ ∧
      T.steps = F.proposition1218UpCutSteps (q97ActualP1210RecordedEntries R 0 R.length) ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ (data.incidence.p1211ComponentNumber A X : ℝ) ∧
      (data.incidence.p1211ComponentNumber B X : ℝ) / 4 ≤
        (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
      ∀ (d : ℕ) (D : F.SplittingData d),
        T.goodCount D = F.toyUpCount (fun S C => F.IsGoodPiece S C D)
          (q97ActualP1210RecordedEntries R 0 R.length) := by
  intro B F
  obtain ⟨R, terminal, _four, credit⟩ :=
    data.p1211_actualMarkedCut_1221_of_upperForest wf full noTwo Rf A X cyclic
      zetaBot zeta zetaPlus upperForest order split separated
  have freeWf := data.p1211MarkedFreeOutput_wellFormed wf A X
  have freeFull : F.IsFull := data.p1211MarkedFreeOutput_full wf full A X
  obtain ⟨T, _recorded, start, cuts, noB, no44, _fourReadback, whole, injection, good⟩ :=
    q97_actual_same_indexed_up_complete_tally F freeWf.linePathWellFormed freeWf.parentAcyclic
      (F.isRegular_of_isFull freeFull) freeWf.atomsHaveTwoTopPorts freeWf.atomsHaveTwoBottomPorts
      (data.p1211MarkedFreeOutput_noTwoOvSegments wf noTwo A X) freeFull R terminal
  have component : F.bondComponentNumber Finset.univ ≤ data.incidence.p1211ComponentNumber A X := by
    have same := data.p1211MarkedFreeOutput_componentNumber wf A X
    simpa only [RawIncidence.atomFinset] using
      same.le.trans (data.incidence.p1211_comp_le A X)
  refine ⟨R, T, terminal, start, cuts, noB, no44, Nat.cast_le.mpr (whole.trans component),
    credit.trans (Nat.cast_le.mpr injection), good⟩

end
end Boltzmann.HardSphere
