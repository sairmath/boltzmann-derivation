module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeShapes
public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneFour

/-!
# Original Run from the same actual standalone SELECT tally

Map every recorded state and piece of the produced native tally through
the literal double atom decoder. The original state keeps all atoms
outside the selected part. State differences commute with this mapping,
and the proved later shape/Four correspondence preserves every step and
the exact Four count. No original execution is assumed or reselected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

private theorem standalone_tally_original_run
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    ∀ tally : G.incidence.proposition1217Tally,
      tally.start = Finset.univ → tally.thirtyThreeBCount = 0 → tally.fortyFourCount = 0 →
      ∃ R : M.proposition1217Run,
        R.start = S ∧ R.remaining = S \ A ∧
        R.steps = tally.steps.map (fun sa => (S \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = tally.fourCount ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  intro M F wfF atomsF T G atomsG decode tally start no33B no44
  let state := fun V : Finset G.incidence.Atom => S \ (A \ V.image decode)
  let entry := fun sa : Finset G.incidence.Atom × Finset G.incidence.Atom =>
    (state sa.1, sa.2.image decode)
  obtain ⟨atoms, _, identity, _, _, _, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  have injective : Function.Injective decode := by
    intro a b equal
    exact atomsG.injective (Subtype.ext (atomsF.injective (Subtype.ext equal)))
  have selected (a : G.incidence.Atom) : decode a ∈ A := by
    have same : (atoms a).val = decode a := identity a
    rw [← same]
    exact (atoms a).property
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
      let b := atoms.symm ⟨a, member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        (identity b).symm.trans (congrArg Subtype.val (atoms.apply_symm_apply ⟨a, member⟩))⟩
  have nativeState (V : Finset G.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ A \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have difference (V B : Finset G.incidence.Atom) :
      state (V \ B) = state V \ B.image decode := by
    change S \ (A \ (V \ B).image decode) = (S \ (A \ V.image decode)) \ B.image decode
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
      (M.PieceIsTwo (entry sa).1 (entry sa).2 ∨ M.PieceIsThree (entry sa).1 (entry sa).2 ∨
        M.PieceIsFour (entry sa).1 (entry sa).2 ∨ M.PieceIsThirtyThreeA (entry sa).1 (entry sa).2) := by
    have excludes33B : ¬ G.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
      have zero := no33B
      change tally.steps.countP (fun sb => decide (G.incidence.PieceIsThirtyThreeB sb.1 sb.2)) = 0 at zero
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
    have excludes44 : ¬ G.incidence.PieceIsFortyFour sa.1 sa.2 := by
      have zero := no44
      change tally.steps.countP (fun sb => decide (G.incidence.PieceIsFortyFour sb.1 sb.2)) = 0 at zero
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset sa member
    have comparison := p1218_stageFour_second_free_piece_shapes data wf regular S A
      (A \ sa.1.image decode) inside Finset.sdiff_subset sa.2 contained
    change (G.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (entry sa).1 (entry sa).2) ∧ _ at comparison
    rw [nativeState] at comparison
    exact ⟨comparison.1, comparison.2 (tally.elementary sa member) excludes33B excludes44⟩
  let R : M.proposition1217Run :=
    { start := state tally.start
      steps := tally.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a cut
        obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp cut
        exact Finset.mem_sdiff.mpr ⟨inside (selected b), fun removed =>
          (Finset.mem_sdiff.mp removed).2
            (Finset.mem_image.mpr ⟨b, tally.piece_subset old oldMember bCut, rfl⟩)⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rcases (facts old oldMember).2 with two | three | four | pair
        · exact M.pieceIsElementary_of_pieceIsTwo two
        · exact M.pieceIsElementary_of_pieceIsThree three
        · exact M.pieceIsElementary_of_pieceIsFour four
        · exact M.pieceIsElementary_of_pieceIsThirtyThreeA pair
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
  refine ⟨R, ?_, ?_, rfl, ?_, ?_⟩
  · change state tally.start = S
    rw [start]
    change S \ (A \ Finset.univ.image decode) = S
    rw [whole, Finset.sdiff_self, Finset.sdiff_empty]
  · change M.proposition1217Remaining (state tally.start) (tally.steps.map entry) = S \ A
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

/-- Produce an original partial Run by mapping the same actual standalone
SELECT tally's entire ordered step list. Its native execution, exact Four
counter and unit/full-part bounds are retained. -/
theorem p1218_selectPart_standalone_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n)
    {A : Finset data.incidence.Atom} (part : A ∈ family) :
    let M := data.incidence
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    ∃ (fin : DownState G.incidence) (t f p : ℕ)
      (tally : G.incidence.proposition1217Tally) (R : M.proposition1217Run),
      G.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      R.start = U.state ∧ R.remaining = U.state \ A ∧
      R.steps = tally.steps.map (fun sa => (U.state \ (A \ sa.1.image decode), sa.2.image decode)) ∧
      R.fourCount = f ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      f ≤ 1 ∧ (0 < f → ∀ a ∈ A, M.degreeIn U.state a = 4) := by
  classical
  intro M F wfF atomsF T G atomsG decode
  obtain ⟨fin, t, f, p, tally, run, finished, start, four, no33B, no44, unit, positive⟩ :=
    p1218_selectPart_standalone_tally_four_bound data wf regular noTwo canonical output part
  have inside : A ⊆ U.state := by
    obtain ⟨_, _, _, _, _, _, _, _, contained, _⟩ := output
    have unionLower : family.biUnion id ⊆ U.lower :=
      contained.trans (p1218_componentHull_subset U.state U.lower
        (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
    intro a member
    exact proposition1217_lower_subset_state U
      (unionLower (Finset.mem_biUnion.mpr ⟨A, part, member⟩))
  obtain ⟨R, rStart, rRemaining, rSteps, rFour, shapes⟩ :=
    standalone_tally_original_run data wf regular U.state A inside tally start no33B no44
  exact ⟨fin, t, f, p, tally, R, run, finished, start, four, no33B, no44,
    rStart, rRemaining, rSteps, rFour.trans four, shapes, unit, positive⟩

end Boltzmann.Molecule.RawIncidence
