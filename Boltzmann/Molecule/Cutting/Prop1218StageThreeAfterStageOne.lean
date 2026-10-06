module

public import Boltzmann.Molecule.Cutting.Prop1218SelectFamilyStandaloneCleanupLoss
public import Boltzmann.Molecule.Cutting.Prop1218WeakSeedGoodness

/-!
# Actual SELECT and cleanup after the supplied same Stage 1 execution

The existing original/native SELECT producer and its budget proof depend
only on the supplied Stage 1 run and retained-source facts. Exposing this
core lets both Stage 2 branches share exactly one original R/V. No new
Stage 1 execution or alternate retained molecule is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Continue the given Stage 1 run with the actual SELECT and upper cleanup,
retaining exact native execution lists, source budgets and weak-seed goodness. -/
theorem p1218_stageThree_actual_source_after_stageOne
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD) (R : data.incidence.proposition1217Run)
    (V : data.incidence.proposition1217UD)
    (rStart : R.start = U.state) (rEnd : R.remaining = V.state)
    (vInside : V.state ⊆ U.state) (vLower : V.lower = U.lower ∩ V.state)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond V)
    (none : data.incidence.proposition1218SourceUpperTwoConnections V = ∅)
    {rho3 cTwo cFive : ℝ} (rFour : (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3)
    (full : (data.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (good : rho3 / 5 ≤ ((data.incidence.proposition1218GoodUDConnections V).card : ℝ))
    (singletons : ∀ sa ∈ R.steps, ∃ a : data.incidence.Atom, sa.2 = {a})
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let M := data.incidence
    let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
    let F := generalCutOutputData data wf V.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf V.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf V.stateᶜ false
    let selected := fun A : Finset M.Atom =>
      Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := fun A => generalCutOutputData F wfF (selected A) true
    let decode := fun (A : Finset M.Atom) (a : (G A).incidence.Atom) =>
      (atomsF ((generalCutOutputAtomEquiv F wfF (selected A) true) a).val).val
    ∃ (family : Finset (Finset M.Atom)) (n : ℕ) (cuts : List M.Atom)
        (Q K P : M.proposition1217Run) (f : Finset M.Atom → ℕ)
        (parts : Finset M.Atom → M.proposition1217Run),
      M.proposition1218StageThreeSelectOutput V Y family n ∧
      let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
      P.start = U.state ∧ P.remaining = W.state ∧
      P.steps = R.steps ++ (Q.steps ++ K.steps) ∧
      P.fourCount = R.fourCount + family.sum f ∧ P.fourCount ≤ R.fourCount + Y.card ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      W.state ⊆ V.state ∧ W.upper = V.upper ∩ W.state ∧ W.lower = V.lower ∩ W.state ∧
      W.lower ⊆ V.lower \ Y ∧
      M.proposition1217IsUDMolecule hbond W ∧
      M.NoCTopFixedEndIn W.state W.upper ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1218SourceUpperTwoConnections W = ∅ ∧
      (M.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      Nat.card {c : M.BondComponent W.lower // M.r106IsFullIn W.state (M.componentOfClass W.lower c)} ≤
        M.bondComponentNumber U.lower ∧
      (∀ S ⊆ W.state, ∀ B ⊆ W.lower, M.PieceIsThirtyThreeB S B → M.IsGoodPiece S B D) ∧
      ((M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3 →
        (M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
          (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
        proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30 →
        (P.fourCount : ℝ) ≤ 3 * cTwo⁻¹ * rho3 ∧
          rho3 / 6 ≤ ((M.proposition1218GoodUDConnections W).card : ℝ)) ∧
    ∀ A ∈ family,
      (parts A).start = V.state ∧ (parts A).remaining = V.state \ A ∧
      (parts A).fourCount = f A ∧
      (∀ sa ∈ (parts A).steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, M.degreeIn V.state a = 4) ∧
      ∃ (fin : DownState (G A).incidence) (t p : ℕ)
        (tally : (G A).incidence.proposition1217Tally),
        (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t (f A) p ∧ fin.remaining = ∅ ∧
        tally.start = Finset.univ ∧ tally.fourCount = f A ∧
        tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
        (parts A).steps = tally.steps.map
          (fun sa => (V.state \ (A \ sa.1.image (decode A)), sa.2.image (decode A))) := by
  intro M
  let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
  have yInside : Y ⊆ V.lower := p1218_stageThree_weakSeeds_subset V.state D V.lower
  obtain ⟨family, n, output⟩ := p1218_select_selected_exists wf.linePathWellFormed
    wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts canonical yInside
  obtain ⟨cuts, Q, K, R3, f, parts, cleanup, qFour, loss, natives⟩ :=
    p1218_selectFamily_standalone_cleanup_loss data wf regular noTwo canonical output
  let V3 := V.afterFreeCut (family.biUnion id)
  let W := V3.afterFreeCut cuts.toFinset
  obtain ⟨cleanupFacts, _qStart, _qEnd, r3Start, r3End, r3Steps, r3Four, r3Bound,
    r3Shapes, ud, proper, _, _, _⟩ := cleanup
  have compatible : R3.start = R.remaining := r3Start.trans rEnd.symm
  let P := R.appendRun R3 compatible
  have pStart : P.start = U.state := rStart
  have pEnd : P.remaining = W.state := (R.appendRun_remaining R3 compatible).trans r3End
  have pCost : P.fourCount = R.fourCount + Q.fourCount := by
    change (R.appendRun R3 compatible).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, r3Four]
  have pBound : P.fourCount ≤ R.fourCount + Y.card := by
    rw [pCost]
    exact Nat.add_le_add_left (r3Four ▸ r3Bound) _
  have wInside : W.state ⊆ V.state := Finset.sdiff_subset.trans Finset.sdiff_subset
  have wUpper : W.upper = V.upper ∩ W.state := by
    ext a
    change a ∈ (V.upper ∩ (V.state \ family.biUnion id)) ∩
      ((V.state \ family.biUnion id) \ cuts.toFinset) ↔
      a ∈ V.upper ∩ ((V.state \ family.biUnion id) \ cuts.toFinset)
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have wLower : W.lower = V.lower ∩ W.state := by
    ext a
    change a ∈ (V.lower ∩ (V.state \ family.biUnion id)) ∩
      ((V.state \ family.biUnion id) \ cuts.toFinset) ↔
      a ∈ V.lower ∩ ((V.state \ family.biUnion id) \ cuts.toFinset)
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have yCut : Y ⊆ family.biUnion id := by
    obtain ⟨_, _, same, _, _, _, _, covers, _⟩ := output
    rw [same] at covers
    exact Finset.subset_union_right.trans covers
  have outside : W.lower ⊆ V.lower \ Y := by
    intro a member
    rw [wLower] at member
    obtain ⟨lower, survives⟩ := Finset.mem_inter.mp member
    have notCut := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp survives).1).2
    exact Finset.mem_sdiff.mpr ⟨lower, fun seed => notCut (yCut seed)⟩
  have wNone : M.proposition1218SourceUpperTwoConnections W = ∅ := by
    have monotone := p1218_upperTwoConnections_subset_of_cut wInside wUpper wLower
    rw [← proposition1218_sourceUpperTwoConnections_eq wf.linePathWellFormed noTwo W ud.2.2.2.2,
      ← proposition1218_sourceUpperTwoConnections_eq wf.linePathWellFormed noTwo V
        (proposition1218StageOneInvariant_of_canonical canonical).noReverse, none] at monotone
    exact Finset.subset_empty.mp monotone
  have wFull : (M.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr (proposition1217FullComponentNumber_mono_cut wf.linePathWellFormed
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts V W wInside wUpper)).trans full
  have wOriginalLower : W.lower = U.lower ∩ W.state := by
    rw [wLower, vLower]
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, wInside h.2⟩, h.2⟩⟩
  have lowerBudget : Nat.card {c : M.BondComponent W.lower //
      M.r106IsFullIn W.state (M.componentOfClass W.lower c)} ≤ M.bondComponentNumber U.lower := by
    apply (p1218_full_layer_component_count_le wf.linePathWellFormed regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (wInside.trans vInside) wOriginalLower).trans
    rw [bondComponentNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective
  refine ⟨family, n, cuts, Q, K, P, f, parts, output, pStart, pEnd, ?_, ?_, pBound,
    ?_, wInside, wUpper, wLower, outside, ud, cleanupFacts.2.2.2.2.1, proper, wNone,
    wFull, lowerBudget, ?_, ?_, natives⟩
  · change R.steps ++ R3.steps = _
    rw [r3Steps]
  · rw [pCost, qFour]
  · intro sa member
    change sa ∈ R.steps ++ R3.steps at member
    rcases List.mem_append.mp member with first | last
    · obtain ⟨a, singleton⟩ := singletons sa first
      rcases R.elementary sa first with two | three | four | pair | bad
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · have card := M.card_eq_two_of_pieceIsThirtyThree pair
        rw [singleton, Finset.card_singleton] at card
        omega
      · have card := M.card_eq_two_of_pieceIsFortyFour bad
        rw [singleton, Finset.card_singleton] at card
        omega
    · exact r3Shapes sa last
  · intro S later B inside shape
    exact p1218_after_weakSeeds_thirtyThreeB_good wf.linePathWellFormed wf.parentAcyclic
      regular noTwo wf.atomsHaveTwoTopPorts D V.state V.lower
      (later.trans wInside) (inside.trans outside) shape
  · intro weakSmall restrictedSmall stageThreeConstants
    have card : (Y.card : ℝ) ≤ 2 * (M.definition1216WeakDegeneracyCount D U.lower : ℝ) := by
      exact_mod_cast p1218_stageThree_weakSeeds_card_le_source D vLower
    have positive : 0 < cTwo⁻¹ * rho3 := lt_of_le_of_lt (Nat.cast_nonneg _) weakSmall
    have twoBound : (Y.card : ℝ) ≤ 2 * cTwo⁻¹ * rho3 := by linarith
    have tenBound : (Y.card : ℝ) ≤ 10 * cTwo⁻¹ * rho3 := by linarith
    have pBoundReal : (P.fourCount : ℝ) ≤ (R.fourCount : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast pBound
    have statistics := proposition1218_stageTwo_seedStatistics wf.linePathWellFormed
      wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts canonical yInside
    let z := M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ V.state V.lower Y)
    have charged : ((10 * (z + Y.card) : ℕ) : ℝ) ≤
        proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 :=
      proposition1218_stageThree_select_bound statistics.ovIncrement restrictedSmall tenBound (by
        change 10 * (z + Y.card) ≤ 10 * (3 * z + Y.card)
        omega)
    have cost : 10 * ((z : ℝ) + (Y.card : ℝ)) ≤
        proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 := by exact_mod_cast charged
    constructor <;> linarith

end Boltzmann.Molecule.RawIncidence
