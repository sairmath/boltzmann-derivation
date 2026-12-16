module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeComplete

/-!
# Original chronological Run of the same physical free MD tally

Map the produced native tally's exact list through the literal atom
reader. Original states retain every upper atom and delete exactly the
already removed lower atoms. Differences commute with the map, later
shapes remain elementary, and Four status is exact. The result is a real
original Run ending at U.upper, with no new lower execution or D chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem lower_tally_original_run
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let M := data.incidence
    let G := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : G.incidence.Atom => (atoms a).val
    ∀ tally : G.incidence.proposition1217Tally,
      tally.start = Finset.univ →
      (∀ sa ∈ tally.steps, G.incidence.PieceIsThree sa.1 sa.2 ∨
        G.incidence.PieceIsFour sa.1 sa.2 ∨ G.incidence.PieceIsThirtyThree sa.1 sa.2) →
      ∃ R : M.proposition1217Run,
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = tally.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = tally.fourCount ∧
        (∀ sa ∈ R.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) := by
  classical
  intro M G atoms decode tally start shapes
  let state := fun V : Finset G.incidence.Atom => Finset.univ \ (A \ V.image decode)
  let entry := fun sa : Finset G.incidence.Atom × Finset G.incidence.Atom =>
    (state sa.1, sa.2.image decode)
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : G.incidence.Atom) : decode a ∈ A := of_decide_eq_true (atoms a).property
  have imageMember (V : Finset G.incidence.Atom) (a : G.incidence.Atom) :
      decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · rintro member
      obtain ⟨b, inV, equal⟩ := Finset.mem_image.mp member
      exact injective equal ▸ inV
    · intro member
      exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have whole : (Finset.univ.image decode : Finset M.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact selected b
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply ⟨a, decide_eq_true member⟩)⟩
  have nativeState (V : Finset G.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ A \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have difference (V B : Finset G.incidence.Atom) :
      state (V \ B) = state V \ B.image decode := by
    change Finset.univ \ (A \ (V \ B).image decode) = (Finset.univ \ (A \ V.image decode)) \ B.image decode
    rw [Finset.image_sdiff V B injective]
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨inS, keep⟩
      refine ⟨⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 live.1⟩⟩, ?_⟩
      intro inB
      obtain ⟨b, _, equal⟩ := Finset.mem_image.mp inB
      exact keep ⟨equal ▸ selected b, fun live => live.2 inB⟩
    · rintro ⟨⟨inS, keep⟩, outside⟩
      exact ⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 ⟨live, outside⟩⟩⟩
  have facts (sa : Finset G.incidence.Atom × Finset G.incidence.Atom)
      (member : sa ∈ tally.steps) :
      (G.incidence.PieceIsFour sa.1 sa.2 ↔ M.PieceIsFour (entry sa).1 (entry sa).2) ∧
      (M.PieceIsThree (entry sa).1 (entry sa).2 ∨ M.PieceIsFour (entry sa).1 (entry sa).2 ∨
        M.PieceIsThirtyThree (entry sa).1 (entry sa).2) := by
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset sa member
    have comparison := p1218_lower_actual_free_piece_shapes data wf regular A
      (A \ sa.1.image decode) Finset.sdiff_subset sa.2 contained
    change (G.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (entry sa).1 (entry sa).2) ∧ _ at comparison
    rw [nativeState] at comparison
    exact ⟨comparison.1, comparison.2 (shapes sa member)⟩
  let R : M.proposition1217Run :=
    { start := state tally.start
      steps := tally.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a cut
        obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp cut
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun removed =>
          (Finset.mem_sdiff.mp removed).2
            (Finset.mem_image.mpr ⟨b, tally.piece_subset old oldMember bCut, rfl⟩)⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rcases (facts old oldMember).2 with three | four | pair
        · exact M.pieceIsElementary_of_pieceIsThree three
        · exact M.pieceIsElementary_of_pieceIsFour four
        · exact M.pieceIsElementary_of_pieceIsThirtyThree pair
      chain := by
        apply List.isChain_map_of_isChain entry _ tally.chain
        intro sa sb link
        change state sb.1 = state sa.1 \ sa.2.image decode
        rw [link, difference]
      head := by
        intro sa member
        have mapped : (tally.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        change state old.1 = state tally.start
        rw [tally.head old oldHead] }
  have remaining (V : Finset G.incidence.Atom)
      (steps : List (Finset G.incidence.Atom × Finset G.incidence.Atom)) :
      M.proposition1217Remaining (state V) (steps.map entry) =
        state (G.incidence.proposition1217Remaining V steps) := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining (state V \ sa.2.image decode) (rest.map entry) =
          state (G.incidence.proposition1217Remaining (V \ sa.2) rest)
        rw [← difference]
        exact ih (V \ sa.2)
  refine ⟨R, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change state tally.start = Finset.univ
    rw [start]
    change Finset.univ \ (A \ Finset.univ.image decode) = Finset.univ
    rw [whole, Finset.sdiff_self, Finset.sdiff_empty]
  · change M.proposition1217Remaining (state tally.start) (tally.steps.map entry) = Finset.univ \ A
    rw [remaining, tally.complete]
    simp only [state, Finset.image_empty, Finset.sdiff_empty]
  · change (tally.steps.map entry).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      tally.steps.countP (fun sa => decide (G.incidence.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).1.symm
  · intro sa member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact (facts old oldMember).2

  · intro sa member a alive
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp alive
    exact selected b

/-- The existing actual free MD algorithm and literal chronological replay
use only source geometry. The same original full-component budget pays its
Four outputs; physical goodness can be established after further replay. -/
theorem p1218_lower_actual_free_raw_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower) :
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∃ (T : free.incidence.proposition1217Tally) (P : data.incidence.proposition1217Run),
      T.start = Finset.univ ∧ free.incidence.proposition1218LowerFinishTrace native Finset.univ T.steps ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} ∧
      P.start = U.state ∧ P.remaining = U.upper ∧
      P.steps = T.steps.map (fun sa => (Finset.univ \ (U.lower \ sa.1.image decode), sa.2.image decode)) ∧
      P.fourCount = T.fourCount ∧
      P.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} ∧
      (∀ sa ∈ P.steps, data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      (∀ sa ∈ P.steps, sa.2 ⊆ U.lower) := by
  intro free native atoms decode
  let wfFree := generalCutOutputData_wellFormed data wf U.lower true
  obtain ⟨T, start, trace, shapes, nativeBudget, _degrees⟩ :=
    p1218_lower_finish_original_budget wfFree.linePathWellFormed wfFree.parentAcyclic
      (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf U.lower regular true)
      (p1218_actual_output_noTwoOvSegments data wf noTwo U.lower true)
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts native
      (p1218_lower_actual_free_proper data wf hbond U whole noReverse proper)
  have originalBudget := nativeBudget.trans (p1218_lower_actual_free_full_budget data wf hbond U whole noReverse)
  obtain ⟨P, pStart, pEnd, pSteps, pFour, pShapes, pInside⟩ :=
    lower_tally_original_run data wf regular U.lower T start shapes
  refine ⟨T, P, start, trace, shapes, originalBudget, pStart.trans whole.symm, ?_,
    pSteps, pFour, pFour.le.trans originalBudget, pShapes, pInside⟩
  rw [pEnd, ← whole]
  exact p1218_state_sdiff_lower U

/-- Stage 5's actual free lower output is completely cut by the original
algorithm with its actual physical D, trace, Four budget and good 33B.
The source UD properness and weak count generate all native prerequisites,
and the actual native component injection charges Four to original MD. -/
theorem p1218_lower_actual_free_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let freeD := p1218_actual_output_splittingData data wf U.lower true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      free.incidence.proposition1218LowerFinishTrace native Finset.univ T.steps ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ (free.incidence.p1218_fullLowerComponents Finset.univ Finset.univ).card ∧
      T.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
        data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} ∧
      T.fourCount ≤ Nat.card {c : free.incidence.BondComponent Finset.univ //
        free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass Finset.univ c)} ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, free.incidence.degreeIn sa.1 q = 3 ∨ free.incidence.degreeIn sa.1 q = 4) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → free.incidence.IsGoodPiece sa.1 sa.2 freeD) ∧
      T.thirtyThreeBCount ≤ T.goodCount freeD ∧ T.fortyFourCount = 0 ∧
      ∃ P : data.incidence.proposition1217Run,
        P.start = U.state ∧ P.remaining = U.upper ∧
        P.steps = T.steps.map (fun sa => (Finset.univ \ (U.lower \ sa.1.image decode), sa.2.image decode)) ∧
        P.fourCount = T.fourCount ∧
        P.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
          data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} ∧
        (∀ sa ∈ P.steps, data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ P.steps, sa.2 ⊆ U.lower) ∧
        (∀ sa ∈ P.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → data.incidence.IsGoodPiece sa.1 sa.2 D) := by
  intro free native atoms decode freeD
  obtain ⟨T, start, trace, shapes, actualBudget, originalBudget, nativeBudget, degrees, good, count, no44⟩ :=
    p1218_lower_actual_free_finish_original_budget data wf regular noTwo hbond U whole noReverse proper D noWeak
  obtain ⟨P, pStart, pEnd, pSteps, pFour, pShapes, pInside⟩ :=
    lower_tally_original_run data wf regular U.lower T start shapes
  refine ⟨T, start, trace, shapes, actualBudget, originalBudget, nativeBudget, degrees, good, count, no44,
    P, pStart.trans whole.symm, ?_, pSteps, pFour, pFour.le.trans originalBudget, pShapes, pInside, ?_⟩
  · rw [pEnd, ← whole]
    exact p1218_state_sdiff_lower U
  · intro sa entry shape
    exact p1218_lower_thirtyThreeB_isGoodPiece wf.linePathWellFormed wf.parentAcyclic regular noTwo
      wf.atomsHaveTwoTopPorts D noWeak (pInside sa entry) shape

end Boltzmann.Molecule.RawIncidence
