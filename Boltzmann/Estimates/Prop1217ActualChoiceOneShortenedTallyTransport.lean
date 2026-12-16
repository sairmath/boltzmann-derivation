module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalRestCurrentTransport
public import Boltzmann.Estimates.Prop1217ActualFreePairShapes
public import Boltzmann.Molecule.Section14RunPrefix
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes

/-!
# The actual shortened Choice1 tally after its final Three

Take the literal prefix of the given complete original tally. Its endpoint
is the final singleton, so every earlier state still contains that atom
and every earlier piece avoids it. Finite preimages through the actual
free-output atom decoder therefore transport the SAME chronological list
to a complete tally on the genuine co-singleton free output. The original
degree, fixed-side and bond readers produce its elementary pieces; Four
counts and normal Two/Three/Four/33A shapes retain their literal meaning.

The second producer keeps the SAME original head atoms and reuses the
actual current-head reader, including every empty edge and signed clock.
Fullness, regularity and NoTwo of the current source are produced from
the original structural hypotheses. No native tally, readback law, source
estimate, all-good hypothesis or successful numerical bound is assumed.

This is the structural dependency for iterating the existing final-Three
budget. The reader here factors through the whole current free output;
its further factorization through that output's nested head is separate.
It does not supply the analytic elimination law for a last Two or a last
33A, or assert a whole-tail normalized estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Literal finite preimage on the actual free output after the final
singleton. This uses its actual atom equivalence, not a cut schedule. -/
def q1217ActualChoiceOneShortenedAtoms
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (A : Finset data.incidence.Atom) :
    Finset (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom :=
  Finset.univ.filter (fun a =>
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true a).val ∈ A)

private theorem remaining_subset (M : RawIncidence) (start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    M.proposition1217Remaining start steps ⊆ start := by
  induction steps generalizing start with
  | nil => exact Finset.Subset.refl _
  | cons entry rest ih => exact (ih (start \ entry.2)).trans Finset.sdiff_subset

private theorem remaining_below_step (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    ∀ (start : Finset M.Atom),
      steps.IsChain (fun a b => b.1 = a.1 \ a.2) →
      (∀ entry ∈ steps.head?, entry.1 = start) →
      ∀ entry ∈ steps,
        M.proposition1217Remaining start steps ⊆ entry.1 \ entry.2 := by
  induction steps with
  | nil => intro start _chain _head entry member; simp only [List.not_mem_nil] at member
  | cons first rest ih =>
      intro start chain head entry member
      have firstState : first.1 = start := head first (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ item ∈ rest.head?, item.1 = start \ first.2 := by
        intro item atHead
        rw [← firstState]
        exact link item atHead
      rcases List.mem_cons.mp member with same | later
      · subst entry
        change M.proposition1217Remaining (start \ first.2) rest ⊆ first.1 \ first.2
        rw [firstState]
        exact remaining_subset M _ _
      · exact ih (start \ first.2) tail tailHead entry later

private theorem last_singleton_state
    (M : RawIncidence) (T : M.proposition1217Tally)
    (S : Finset M.Atom) (site : M.Atom) (last : (S, {site}) ∈ T.steps.getLast?) :
    S = {site} := by
  have remaining := T.toproposition1217Run.remaining_of_getLast last
  have exhausted : T.toproposition1217Run.remaining = ∅ := T.complete
  have included : ({site} : Finset M.Atom) ⊆ S :=
    T.piece_subset (S, {site}) (List.mem_of_mem_getLast? last)
  apply Finset.Subset.antisymm
  · intro atom member
    by_contra outside
    have survives : atom ∈ S \ {site} := Finset.mem_sdiff.mpr ⟨member, outside⟩
    rw [← remaining, exhausted] at survives
    exact Finset.notMem_empty atom survives
  · exact included

private theorem lifted_image
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (B : Finset data.incidence.Atom) (inside : B ⊆ Finset.univ.erase site) :
    (q1217ActualChoiceOneShortenedAtoms data wf site B).image
      (fun a => (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true a).val) = B := by
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
  ext atom
  constructor
  · intro member
    obtain ⟨native, belongs, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.mem_filter.mp belongs).2
  · intro member
    let native := atoms.symm ⟨atom, decide_eq_true (inside member)⟩
    have decoded : (atoms native).val = atom :=
      congrArg Subtype.val (atoms.apply_symm_apply _)
    exact Finset.mem_image.mpr ⟨native,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (atoms native).val ∈ B; rwa [decoded]⟩,
      decoded⟩

private theorem shortened_piece_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site : data.incidence.Atom) (S B : Finset data.incidence.Atom)
    (inside : B ⊆ S) (siteState : site ∈ S) (siteOutside : site ∉ B)
    (elementary : data.incidence.PieceIsElementary S B) :
    let F := generalCutOutputData data wf (Finset.univ.erase site) true
    let lift := q1217ActualChoiceOneShortenedAtoms data wf site
    F.incidence.PieceIsElementary (lift S) (lift B) ∧
      (F.incidence.PieceIsFour (lift S) (lift B) ↔ data.incidence.PieceIsFour S B) ∧
      ((data.incidence.PieceIsTwo S B ∨ data.incidence.PieceIsThree S B ∨
          data.incidence.PieceIsFour S B ∨ data.incidence.PieceIsThirtyThreeA S B) →
        F.incidence.PieceIsTwo (lift S) (lift B) ∨ F.incidence.PieceIsThree (lift S) (lift B) ∨
          F.incidence.PieceIsFour (lift S) (lift B) ∨ F.incidence.PieceIsThirtyThreeA (lift S) (lift B)) ∧
      (data.incidence.PieceIsFortyFour S B → F.incidence.PieceIsFortyFour (lift S) (lift B)) := by
  intro F lift
  let U := (Finset.univ.erase site : Finset data.incidence.Atom)
  let atoms := generalCutOutputAtomEquiv data wf U true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let deleted := Finset.univ \ S
  let V := Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ deleted)
  have deletedInside : deleted ⊆ U := by
    intro atom member
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro same
    exact (Finset.mem_sdiff.mp member).2 (by rw [same]; exact siteState)
  have originalState : Finset.univ \ deleted = S := by
    ext atom
    simp [deleted]
  have nativeState : V = lift S := by
    ext atom
    simp only [V, deleted, decode, lift, q1217ActualChoiceOneShortenedAtoms,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not, U, atoms]
  have nativeInside : lift B ⊆ V := by
    rw [nativeState]
    intro atom member
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, inside (Finset.mem_filter.mp member).2⟩
  have pieceInside : B ⊆ U := by
    intro atom member
    apply Finset.mem_erase.mpr
    exact ⟨fun same => siteOutside (same ▸ member), Finset.mem_univ _⟩
  have image : (lift B).image decode = B := lifted_image data wf site B pieceInside
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have singletons := q1217_actual_free_singleton_shapes data wf regular U deleted
    deletedInside (lift B) nativeInside
  change (data.incidence.PieceIsTwo (Finset.univ \ deleted) ((lift B).image decode) →
      F.incidence.PieceIsTwo V (lift B)) ∧
    (data.incidence.PieceIsThree (Finset.univ \ deleted) ((lift B).image decode) →
      F.incidence.PieceIsThree V (lift B)) ∧
    (data.incidence.PieceIsFour (Finset.univ \ deleted) ((lift B).image decode) →
      F.incidence.PieceIsFour V (lift B)) at singletons
  rw [originalState, image, nativeState] at singletons
  have comparison := p1218_lower_actual_free_piece_shapes data wf regular U deleted
    deletedInside (lift B) nativeInside
  change (F.incidence.PieceIsFour V (lift B) ↔
    data.incidence.PieceIsFour (Finset.univ \ deleted) ((lift B).image decode)) ∧ _ at comparison
  rw [originalState, image, nativeState] at comparison
  have thirtyA := q1217_actual_free_thirtyThreeA_iff data wf regular U deleted
    deletedInside (lift B) nativeInside
  change F.incidence.PieceIsThirtyThreeA V (lift B) ↔
    data.incidence.PieceIsThirtyThreeA (Finset.univ \ deleted) ((lift B).image decode) at thirtyA
  rw [originalState, image, nativeState] at thirtyA
  have paired (k : ℕ)
      (shape : ∃ x y : data.incidence.Atom, x ≠ y ∧ B = {x, y} ∧
        data.incidence.PieceBondBetween S B x y ∧
        data.incidence.pieceDegree S B x = k ∧ data.incidence.pieceDegree S B y = k) :
      ∃ m n : F.incidence.Atom, m ≠ n ∧ lift B = {m, n} ∧
        F.incidence.PieceBondBetween (lift S) (lift B) m n ∧
        F.incidence.pieceDegree (lift S) (lift B) m = k ∧
        F.incidence.pieceDegree (lift S) (lift B) n = k := by
    obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape
    have xMember : x ∈ (lift B).image decode := by rw [image, pair]; simp
    have yMember : y ∈ (lift B).image decode := by rw [image, pair]; simp
    obtain ⟨m, mMember, mDecoded⟩ := Finset.mem_image.mp xMember
    obtain ⟨n, nMember, nDecoded⟩ := Finset.mem_image.mp yMember
    have nativeDifferent : m ≠ n := by
      intro same
      exact different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
    have nativePair : lift B = {m, n} := by
      apply Finset.image_injective injective
      rw [image, pair, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
    have nativeBond := (q1217_actual_free_piece_bond_iff data wf U deleted deletedInside
      (lift B) m n mMember nMember nativeDifferent).mpr
        (by
          change data.incidence.PieceBondBetween (Finset.univ \ deleted)
            ((lift B).image decode) (decode m) (decode n)
          rwa [originalState, image, mDecoded, nDecoded])
    change F.incidence.PieceBondBetween V (lift B) m n at nativeBond
    rw [nativeState] at nativeBond
    have mDegree := q1217_actual_free_piece_degree data wf regular U deleted
      deletedInside (lift B) nativeInside m mMember
    have nDegree := q1217_actual_free_piece_degree data wf regular U deleted
      deletedInside (lift B) nativeInside n nMember
    change F.incidence.pieceDegree V (lift B) m =
      data.incidence.pieceDegree (Finset.univ \ deleted) ((lift B).image decode) (decode m) at mDegree
    change F.incidence.pieceDegree V (lift B) n =
      data.incidence.pieceDegree (Finset.univ \ deleted) ((lift B).image decode) (decode n) at nDegree
    rw [nativeState, originalState, image, mDecoded] at mDegree
    rw [nativeState, originalState, image, nDecoded] at nDegree
    exact ⟨m, n, nativeDifferent, nativePair, nativeBond,
      mDegree.trans xDegree, nDegree.trans yDegree⟩
  have native44 : data.incidence.PieceIsFortyFour S B →
      F.incidence.PieceIsFortyFour (lift S) (lift B) := paired 4
  refine ⟨?_, comparison.1, ?_, native44⟩
  · rcases elementary with two | three | four | pair | fortyFour
    · exact F.incidence.pieceIsElementary_of_pieceIsTwo (singletons.1 two)
    · exact F.incidence.pieceIsElementary_of_pieceIsThree (singletons.2.1 three)
    · exact F.incidence.pieceIsElementary_of_pieceIsFour (singletons.2.2 four)
    · exact F.incidence.pieceIsElementary_of_pieceIsThirtyThree (paired 3 pair)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (native44 fortyFour))))
  · intro normal
    rcases normal with two | three | four | pair
    · exact Or.inl (singletons.1 two)
    · exact Or.inr (Or.inl (singletons.2.1 three))
    · exact Or.inr (Or.inr (Or.inl (singletons.2.2 four)))
    · exact Or.inr (Or.inr (Or.inr (thirtyA.mpr pair)))

/-- A genuine final Three gives a complete tally on the actual current
free output, by mapping exactly the original prefix. Four count is
unchanged and every normal prefix shape retains its original meaning. -/
theorem q1217_actual_choice_one_final_three_shortened_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (three : data.incidence.PieceIsThree S {site}) :
    let F := generalCutOutputData data wf (Finset.univ.erase site) true
    let lift := q1217ActualChoiceOneShortenedAtoms data wf site
    ∃ short : F.incidence.proposition1217Tally,
      short.start = Finset.univ ∧
      short.steps = T.steps.dropLast.map (fun sa => (lift sa.1, lift sa.2)) ∧
      short.fourCount = T.fourCount ∧
      ∀ sa ∈ T.steps.dropLast,
        ((F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ↔
            data.incidence.PieceIsFour sa.1 sa.2) ∧
          ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
              data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
            F.incidence.PieceIsTwo (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsThree (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsThirtyThreeA (lift sa.1) (lift sa.2)) ∧
          (data.incidence.PieceIsFortyFour sa.1 sa.2 →
            F.incidence.PieceIsFortyFour (lift sa.1) (lift sa.2))) := by
  intro F lift
  have same : S = {site} := last_singleton_state data.incidence T S site last
  have record : T.steps = T.steps.dropLast ++ (S, {site}) :: [] :=
    (List.dropLast_append_getLast? (S, {site}) last).symm
  obtain ⟨prefixRun, prefixStart, prefixSteps, prefixRemaining⟩ :=
    section14_run_prefix data.incidence T.toproposition1217Run T.steps.dropLast
      (S, {site}) [] record
  have prefixWhole : prefixRun.start = Finset.univ := prefixStart.trans start
  have prefixSite : prefixRun.remaining = {site} := prefixRemaining.trans same
  let entry := fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
    (lift sa.1, lift sa.2)
  have difference (V B : Finset data.incidence.Atom) : lift (V \ B) = lift V \ lift B := by
    ext atom
    simp only [lift, q1217ActualChoiceOneShortenedAtoms, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
  have whole : lift Finset.univ = Finset.univ := by
    ext atom
    simp [lift, q1217ActualChoiceOneShortenedAtoms]
  have singleton : lift ({site} : Finset data.incidence.Atom) = ∅ := by
    ext atom
    have outside : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val ≠ site :=
      (Finset.mem_erase.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property)).1
    simp only [lift, q1217ActualChoiceOneShortenedAtoms, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, outside, Finset.notMem_empty]
  have facts (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ prefixRun.steps) :
      F.incidence.PieceIsElementary (lift sa.1) (lift sa.2) ∧
        (F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ↔
          data.incidence.PieceIsFour sa.1 sa.2) ∧
        ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
            data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
          F.incidence.PieceIsTwo (lift sa.1) (lift sa.2) ∨
            F.incidence.PieceIsThree (lift sa.1) (lift sa.2) ∨
            F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ∨
            F.incidence.PieceIsThirtyThreeA (lift sa.1) (lift sa.2)) ∧
        (data.incidence.PieceIsFortyFour sa.1 sa.2 →
          F.incidence.PieceIsFortyFour (lift sa.1) (lift sa.2)) := by
    have survives := remaining_below_step data.incidence prefixRun.steps
      prefixRun.start prefixRun.chain prefixRun.head sa member
    change prefixRun.remaining ⊆ sa.1 \ sa.2 at survives
    have alive : site ∈ sa.1 \ sa.2 := survives (by rw [prefixSite]; simp)
    exact shortened_piece_shapes data wf regular site sa.1 sa.2
      (prefixRun.piece_subset sa member) (Finset.mem_sdiff.mp alive).1
      (Finset.mem_sdiff.mp alive).2 (prefixRun.elementary sa member)
  let R : F.incidence.proposition1217Run :=
    { start := lift prefixRun.start
      steps := prefixRun.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro atom inPiece
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, prefixRun.piece_subset old oldMember
          (Finset.mem_filter.mp inPiece).2⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        exact (facts old oldMember).1
      chain := by
        apply List.isChain_map_of_isChain entry _ prefixRun.chain
        intro sa sb link
        change lift sb.1 = lift sa.1 \ lift sa.2
        rw [link, difference]
      head := by
        intro sa member
        have mapped : (prefixRun.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        change lift old.1 = lift prefixRun.start
        rw [prefixRun.head old oldHead] }
  have remaining (V : Finset data.incidence.Atom)
      (steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)) :
      F.incidence.proposition1217Remaining (lift V) (steps.map entry) =
        lift (data.incidence.proposition1217Remaining V steps) := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change F.incidence.proposition1217Remaining (lift V \ lift sa.2) (rest.map entry) =
          lift (data.incidence.proposition1217Remaining (V \ sa.2) rest)
        rw [← difference]
        exact ih (V \ sa.2)
  let short : F.incidence.proposition1217Tally :=
    { R with
      complete := by
        change F.incidence.proposition1217Remaining (lift prefixRun.start)
          (prefixRun.steps.map entry) = ∅
        rw [remaining]
        change lift prefixRun.remaining = ∅
        rw [prefixSite, singleton] }
  have noLastFour : ¬ data.incidence.PieceIsFour S {site} := by
    rintro ⟨atom, one, degree⟩
    obtain ⟨other, another, third⟩ := three
    have equal : other = atom := Finset.singleton_injective (another.symm.trans one)
    subst atom
    omega
  have fourMap : short.fourCount =
      prefixRun.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) := by
    change (prefixRun.steps.map entry).countP
      (fun sa => decide (F.incidence.PieceIsFour sa.1 sa.2)) = _
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).2.1
  refine ⟨short, ?_, ?_, ?_, ?_⟩
  · change lift prefixRun.start = Finset.univ
    rw [prefixWhole, whole]
  · change prefixRun.steps.map entry = T.steps.dropLast.map _
    rw [prefixSteps]
  · rw [fourMap, prefixSteps]
    change T.steps.dropLast.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) =
      T.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2))
    conv_rhs => rw [record]
    simp only [List.countP_append, List.countP_singleton, noLastFour, decide_false,
      Bool.false_eq_true, ite_false, Nat.add_zero]
  · intro sa member
    exact (facts sa (prefixSteps.symm ▸ member)).2

/-- The shortened tally keeps the original two-atom head, its complete
actual source structure and the SAME all-edge head reader. Empty carriers
and signed clocks remain present in the source/readback statement. -/
theorem q1217_actual_choice_one_final_three_shortened_head
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (tailMember : (S, {site}) ∈ T.steps.tail)
    (three : data.incidence.PieceIsThree S {site}) (d : ℕ) :
    let F := generalCutOutputData data wf (Finset.univ.erase site) true
    let headData := generalCutOutputData data wf {n, n'} true
    let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
    let lift := q1217ActualChoiceOneShortenedAtoms data wf site
    F.WellFormed ∧ F.incidence.IsRegular ∧ F.IsFull ∧ F.incidence.NoTwoOvSegments ∧
      ∃ short : F.incidence.proposition1217Tally,
        short.start = Finset.univ ∧
        short.steps = T.steps.dropLast.map (fun sa => (lift sa.1, lift sa.2)) ∧
        short.fourCount = T.fourCount ∧
        (∀ sa ∈ T.steps.dropLast,
          ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
              data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
            F.incidence.PieceIsTwo (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsThree (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ∨
              F.incidence.PieceIsThirtyThreeA (lift sa.1) (lift sa.2))) ∧
        ∃ m m' : F.incidence.Atom,
          (atoms m).val = n ∧ (atoms m').val = n' ∧
          short.steps.head? = some (Finset.univ, {m, m'}) ∧
          (data.incidence.PieceIsFortyFour Finset.univ {n, n'} →
            F.incidence.PieceIsFortyFour Finset.univ {m, m'}) ∧
          (∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
            (a : F.incidence.Atom),
            (freeReader data wf (Finset.univ.erase site) d state).2 a = state.2 (atoms a).val) ∧
          ∃ read : Definition73AllEdgeRealAssociatedVariables d F.incidence →
              Definition73AllEdgeRealAssociatedVariables d headData.incidence,
            Measurable read ∧ ∀ epsilon : ℝ,
              ∀ᵐ state ∂actualSource data wf d epsilon,
                read (freeReader data wf (Finset.univ.erase site) d state) =
                  freeReader data wf {n, n'} d state := by
  intro F headData atoms lift
  have start : T.start = Finset.univ := (T.head _ head).symm
  have split : T.steps = (Finset.univ, {n, n'}) :: T.steps.tail := by
    cases recorded : T.steps with
    | nil => simp only [recorded, List.head?_nil, reduceCtorEq] at head
    | cons sa rest =>
        have same : sa = (Finset.univ, {n, n'}) := by
          simpa only [recorded, List.head?_cons, Option.some.injEq] using head
        simp only [List.tail_cons, same]
  have apart := q1217_run_pairwise_disjoint T.toproposition1217Run
  rw [split] at apart
  have disjoint : Disjoint ({n, n'} : Finset data.incidence.Atom) {site} :=
    (List.pairwise_cons.mp apart).1 _ tailMember
  have inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site := by
    intro atom member
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro same
    exact (Finset.disjoint_left.mp disjoint member) (by rw [same]; simp)
  let m := atoms.symm ⟨n, decide_eq_true (inside (by simp))⟩
  let m' := atoms.symm ⟨n', decide_eq_true (inside (by simp))⟩
  have mDecoded : (atoms m).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have m'Decoded : (atoms m').val = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  have injective : Function.Injective (fun a : F.incidence.Atom => (atoms a).val) :=
    fun _ _ h => atoms.injective (Subtype.ext h)
  have headPair : lift ({n, n'} : Finset data.incidence.Atom) = {m, m'} := by
    apply Finset.image_injective injective
    rw [lifted_image data wf site _ inside, Finset.image_insert, Finset.image_singleton,
      mDecoded, m'Decoded]
  have whole : lift Finset.univ = Finset.univ := by
    ext atom
    simp [lift, q1217ActualChoiceOneShortenedAtoms]
  have tailNotNil : T.steps.tail ≠ [] := by
    intro empty
    rw [empty] at tailMember
    exact List.not_mem_nil tailMember
  have prefixHead : T.steps.dropLast.head? = some (Finset.univ, {n, n'}) := by
    rw [split, List.dropLast_cons_of_ne_nil tailNotNil, List.head?_cons]
  obtain ⟨short, shortStart, shortSteps, four, shapes⟩ :=
    q1217_actual_choice_one_final_three_shortened_tally data wf regular T start S site last three
  refine ⟨generalCutOutputData_wellFormed data wf _ true,
    generalCutOutputData_isRegular data wf _ regular true,
    generalCutOutput_free_isFull data wf _ full,
    p1218_actual_output_noTwoOvSegments data wf noTwo _ true,
    short, shortStart, shortSteps, four, ?_, m, m', mDecoded, m'Decoded, ?_, ?_, ?_, ?_⟩
  · intro sa member
    exact (shapes sa member).2.1
  · rw [shortSteps, List.head?_map, prefixHead]
    change some (lift Finset.univ, lift {n, n'}) = some (Finset.univ, {m, m'})
    rw [whole, headPair]
  · intro raw44
    have firstMember : (Finset.univ, {n, n'}) ∈ T.steps.dropLast :=
      List.mem_of_mem_head? prefixHead
    have native44 := (shapes _ firstMember).2.2 raw44
    change F.incidence.PieceIsFortyFour (lift Finset.univ) (lift {n, n'}) at native44
    rwa [whole, headPair] at native44
  · intro state a
    rfl
  · exact q1217_actual_choice_one_current_head_reader data wf n n'
      (Finset.univ.erase site) inside d

end

end Boltzmann.HardSphere
