module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadReaders
public import Boltzmann.Estimates.Prop1217ActualFixedSingletonShapes

/-!
# Actual last-Two shortening and a literal final-33A expansion

A real final Two of the given complete original tally produces its actual
co-singleton fixed Two and the exact shortened complete tally on the SAME
free output. The original full/regular/NoTwo source supplies those current
structural properties. The list, normal pieces and Four count are retained.

A real final 33A is expanded only at that final entry: its defining
orientation cuts a Three first and the remaining Two second. The original
prefix is retained by section14_run_prefix and appendTally. Backwards source
elimination consequently removes that actual Two, leaving a real last Three
on its actual free child. Neither an all-good condition nor a successful
source law, native shape or numerical bound is an input.

The necessary private shortening closure is copied from the final-Three
transport, with only its real final-Two exclusion of Four changed. Existing
O/C Two and Three joint backends are not rebuilt here. The nested-head reader
for the same co-singleton is supplied separately by the imported module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualGeneralFreeFullness

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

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

private theorem shortened_two_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (two : data.incidence.PieceIsTwo S {site}) :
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
    obtain ⟨other, another, third⟩ := two
    have equal : other = atom := Finset.singleton_injective (another.symm.trans one)
    subst atom
    have second : data.incidence.pieceDegree S {site} other = 2 := third.1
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

private theorem final_fixed_two
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally)
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (two : data.incidence.PieceIsTwo S {site}) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ := by
  have same : S = {site} := last_singleton_state data.incidence T S site last
  have raw : data.incidence.PieceIsTwo {site} {site} := same ▸ two
  let fixed := generalCutOutputData data wf (Finset.univ.erase site) false
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false
  let atom := atoms.symm ⟨site, by simp⟩
  have decoded : (atoms atom).val = site := congrArg Subtype.val (atoms.apply_symm_apply _)
  have whole : (Finset.univ : Finset fixed.incidence.Atom) = {atom} := by
    ext other
    constructor
    · intro _member
      apply Finset.mem_singleton.mpr
      apply atoms.injective
      apply Subtype.ext
      have old : (atoms other).val = site := by
        simpa using (of_decide_eq_false (atoms other).property)
      exact old.trans decoded.symm
    · intro _member
      exact Finset.mem_univ other
  have compl : ({site} : Finset data.incidence.Atom)ᶜ = Finset.univ.erase site := by
    ext other
    simp
  have singles := q1217_actual_fixed_singleton_shapes data wf regular {site} ∅
  dsimp only at singles
  rw [compl] at singles
  have live : (Finset.univ.filter (fun other : fixed.incidence.Atom =>
      (atoms other).val ∉ (∅ : Finset data.incidence.Atom))) = Finset.univ := by
    ext other
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true, and_self]
  have contained : ({atom} : Finset fixed.incidence.Atom) ⊆
      Finset.univ.filter (fun other => (atoms other).val ∉ (∅ : Finset data.incidence.Atom)) := by
    rw [live]
    exact Finset.subset_univ _
  have original : data.incidence.PieceIsTwo
      (({site} : Finset data.incidence.Atom) \ ∅)
      (({atom} : Finset fixed.incidence.Atom).image (fun other => (atoms other).val)) := by
    rw [Finset.sdiff_empty, Finset.image_singleton, decoded]
    exact raw
  have native := (singles {atom} contained).1 original
  change fixed.incidence.PieceIsTwo
    (Finset.univ.filter (fun other => (atoms other).val ∉ (∅ : Finset data.incidence.Atom))) {atom} at native
  rw [live, ← whole] at native
  exact native
/-- A real final Two produces its actual fixed Two geometry and the
exact shortened tally on the SAME current free source. All current source
structural hypotheses and normal prefix shapes are produced internally. -/
theorem q1217_actual_choice_one_final_two_shortened_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (two : data.incidence.PieceIsTwo S {site}) :
    let F := generalCutOutputData data wf (Finset.univ.erase site) true
    let lift := q1217ActualChoiceOneShortenedAtoms data wf site
    F.WellFormed ∧ F.incidence.IsRegular ∧ F.IsFull ∧ F.incidence.NoTwoOvSegments ∧
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
        Finset.univ Finset.univ ∧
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
  refine ⟨generalCutOutputData_wellFormed data wf _ true,
    generalCutOutputData_isRegular data wf _ regular true,
    generalCutOutput_free_isFull data wf _ full,
    p1218_actual_output_noTwoOvSegments data wf noTwo _ true,
    final_fixed_two data wf regular T S site last two, ?_⟩
  exact shortened_two_tally data wf regular T start S site last two

private theorem last_piece_state (M : RawIncidence) (T : M.proposition1217Tally)
    (S A : Finset M.Atom) (last : (S, A) ∈ T.steps.getLast?) : S = A := by
  have remaining := T.toproposition1217Run.remaining_of_getLast last
  have exhausted : T.toproposition1217Run.remaining = ∅ := T.complete
  have included : A ⊆ S := T.piece_subset (S, A) (List.mem_of_mem_getLast? last)
  apply Finset.Subset.antisymm
  · intro atom member
    by_contra outside
    have survives : atom ∈ S \ A := Finset.mem_sdiff.mpr ⟨member, outside⟩
    rw [← remaining, exhausted] at survives
    exact Finset.notMem_empty atom survives
  · exact included

private theorem two_not_four (M : RawIncidence) {S A : Finset M.Atom}
    (two : M.PieceIsTwo S A) : ¬ M.PieceIsFour S A := by
  rintro ⟨atom, one, degree⟩
  obtain ⟨other, another, atTwo⟩ := two
  have equal : other = atom := Finset.singleton_injective (another.symm.trans one)
  subst atom
  have second : M.pieceDegree S A other = 2 := atTwo.1
  omega

private theorem three_not_four (M : RawIncidence) {S A : Finset M.Atom}
    (three : M.PieceIsThree S A) : ¬ M.PieceIsFour S A := by
  rintro ⟨atom, one, degree⟩
  obtain ⟨other, another, third⟩ := three
  have equal : other = atom := Finset.singleton_injective (another.symm.trans one)
  subst atom
  omega

private theorem lifted_three
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site x : data.incidence.Atom) (S : Finset data.incidence.Atom)
    (siteState : site ∈ S) (xState : x ∈ S) (different : x ≠ site)
    (three : data.incidence.PieceIsThree S {x}) :
    (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThree
      (q1217ActualChoiceOneShortenedAtoms data wf site S)
      (q1217ActualChoiceOneShortenedAtoms data wf site {x}) := by
  let F := generalCutOutputData data wf (Finset.univ.erase site) true
  let lift := q1217ActualChoiceOneShortenedAtoms data wf site
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let deleted := Finset.univ \ S
  let V := Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ deleted)
  have deletedInside : deleted ⊆ Finset.univ.erase site := by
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
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not, atoms]
  have contained : lift {x} ⊆ V := by
    rw [nativeState]
    intro atom member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have decoded : decode atom = x := Finset.mem_singleton.mp (Finset.mem_filter.mp member).2
    change decode atom ∈ S
    rw [decoded]
    exact xState
  have image : (lift {x}).image decode = {x} :=
    lifted_image data wf site {x} (by
      intro atom member
      have same : atom = x := Finset.mem_singleton.mp member
      subst atom
      exact Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have shapes := q1217_actual_free_singleton_shapes data wf regular (Finset.univ.erase site)
    deleted deletedInside (lift {x}) contained
  change (data.incidence.PieceIsTwo (Finset.univ \ deleted) ((lift {x}).image decode) →
      F.incidence.PieceIsTwo V (lift {x})) ∧
    (data.incidence.PieceIsThree (Finset.univ \ deleted) ((lift {x}).image decode) →
      F.incidence.PieceIsThree V (lift {x})) ∧ _ at shapes
  rw [originalState, image, nativeState] at shapes
  exact shapes.2.1 three

/-- Expand only the real final 33A into its defining Three-then-Two cuts.
Removing that SAME final Two produces a complete actual free-child tally
whose final step is the original first atom as a genuine current Three.
This is backwards elimination of the Two followed by that Three; the
original chronological prefix and all Four costs are retained literally. -/
theorem q1217_actual_choice_one_final_thirtyThreeA_shortening
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (S A : Finset data.incidence.Atom) (last : (S, A) ∈ T.steps.getLast?)
    (shape : data.incidence.PieceIsThirtyThreeA S A) :
    ∃ x y : data.incidence.Atom,
      x ≠ y ∧ S = {x, y} ∧ A = {x, y} ∧
      data.incidence.PieceIsThree S {x} ∧ data.incidence.PieceIsTwo (S.erase x) {y} ∧
      ∃ expanded : data.incidence.proposition1217Tally,
        expanded.start = Finset.univ ∧
        expanded.steps = T.steps.dropLast ++ [(S, {x}), (S.erase x, {y})] ∧
        expanded.fourCount = T.fourCount ∧
        let F := generalCutOutputData data wf (Finset.univ.erase y) true
        let lift := q1217ActualChoiceOneShortenedAtoms data wf y
        let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase y) true
        F.WellFormed ∧ F.incidence.IsRegular ∧ F.IsFull ∧ F.incidence.NoTwoOvSegments ∧
          (generalCutOutputData data wf (Finset.univ.erase y) false).incidence.PieceIsTwo
            Finset.univ Finset.univ ∧
          ∃ short : F.incidence.proposition1217Tally,
            short.start = Finset.univ ∧
            short.steps = T.steps.dropLast.map (fun sa => (lift sa.1, lift sa.2)) ++
              [(lift S, lift {x})] ∧
            short.fourCount = T.fourCount ∧
            (∀ sa ∈ T.steps.dropLast,
              ((F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ↔
                  data.incidence.PieceIsFour sa.1 sa.2) ∧
                ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
                  data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
                F.incidence.PieceIsTwo (lift sa.1) (lift sa.2) ∨
                  F.incidence.PieceIsThree (lift sa.1) (lift sa.2) ∨
                  F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ∨
                  F.incidence.PieceIsThirtyThreeA (lift sa.1) (lift sa.2)) ∧
                (data.incidence.PieceIsFortyFour sa.1 sa.2 →
                  F.incidence.PieceIsFortyFour (lift sa.1) (lift sa.2)))) ∧
            ∃ currentX : F.incidence.Atom,
              (atoms currentX).val = x ∧
              lift S = {currentX} ∧ lift {x} = {currentX} ∧
              ({currentX}, {currentX}) ∈ short.steps.getLast? ∧
              F.incidence.PieceIsThree {currentX} {currentX} := by
  have same : S = A := last_piece_state data.incidence T S A last
  obtain ⟨x, y, different, pair, atTwo⟩ := shape.2
  have xMember : x ∈ A := by rw [pair]; simp
  have yMember : y ∈ A := by rw [pair]; simp
  have xState : x ∈ S := same.symm ▸ xMember
  have yState : y ∈ S := same.symm ▸ yMember
  have firstDegree : data.incidence.pieceDegree S A x = 3 := by
    obtain ⟨m, n, _different, carrier, _bond, mDegree, nDegree⟩ := shape.1
    rw [carrier] at xMember
    rcases Finset.mem_insert.mp xMember with first | second
    · rw [first]
      exact mDegree
    · rw [Finset.mem_singleton.mp second]
      exact nDegree
  have three : data.incidence.PieceIsThree S {x} := by
    refine ⟨x, rfl, ?_⟩
    rw [data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_singleton_self x)]
    exact (data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (by rw [pair]; simp)).symm.trans firstDegree
  have two : data.incidence.PieceIsTwo (S.erase x) {y} := ⟨y, rfl, atTwo⟩
  let finish : data.incidence.proposition1217Tally :=
    { start := S
      steps := [(S, {x}), (S.erase x, {y})]
      piece_subset := by
        intro sa member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact Finset.singleton_subset_iff.mpr xState
        · exact Finset.singleton_subset_iff.mpr
            (Finset.mem_erase.mpr ⟨Ne.symm different, yState⟩)
      elementary := by
        intro sa member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact data.incidence.pieceIsElementary_of_pieceIsThree three
        · exact data.incidence.pieceIsElementary_of_pieceIsTwo two
      chain := by simp [Finset.sdiff_singleton_eq_erase]
      head := by
        intro sa member
        have entry : (S, {x}) = sa := Option.mem_some_iff.mp member
        subst sa
        rfl
      complete := by
        change (S \ {x}) \ {y} = ∅
        rw [same, pair]
        ext atom
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        tauto }
  have record : T.steps = T.steps.dropLast ++ (S, A) :: [] :=
    (List.dropLast_append_getLast? (S, A) last).symm
  obtain ⟨prefixRun, prefixStart, prefixSteps, prefixRemaining⟩ :=
    section14_run_prefix data.incidence T.toproposition1217Run T.steps.dropLast (S, A) [] record
  have compatible : finish.start = prefixRun.remaining := prefixRemaining.symm
  let expanded := prefixRun.appendTally finish compatible
  have expandedStart : expanded.start = Finset.univ := prefixStart.trans start
  have expandedSteps : expanded.steps = T.steps.dropLast ++ [(S, {x}), (S.erase x, {y})] := by
    change prefixRun.steps ++ finish.steps = _
    rw [prefixSteps]
  have firstNoFour := three_not_four data.incidence three
  have secondNoFour := two_not_four data.incidence two
  have finishFour : finish.fourCount = 0 := by
    change [(S, {x}), (S.erase x, {y})].countP
      (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) = 0
    simp [firstNoFour, secondNoFour]
  have pairNoFour : ¬ data.incidence.PieceIsFour S A := by
    rintro ⟨atom, one, _degree⟩
    have countOne : A.card = 1 := by rw [one, Finset.card_singleton]
    have countTwo : A.card = 2 := by rw [pair, Finset.card_pair different]
    omega
  have expandedFour : expanded.fourCount = T.fourCount := by
    rw [proposition1217_appendTally_fourCount, finishFour, Nat.add_zero]
    change prefixRun.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) =
      T.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2))
    rw [prefixSteps]
    conv_rhs => rw [record]
    simp [pairNoFour]
  have lastTwo : (S.erase x, {y}) ∈ expanded.steps.getLast? := by
    rw [expandedSteps]
    simp
  have expandedPrefix : expanded.steps.dropLast = T.steps.dropLast ++ [(S, {x})] := by
    rw [expandedSteps]
    simp
  obtain ⟨freeWf, freeRegular, freeFull, freeNoTwo, fixedTwo,
      short, shortStart, shortSteps, shortFour, shapes⟩ :=
    q1217_actual_choice_one_final_two_shortened_tally data wf regular full noTwo
      expanded expandedStart (S.erase x) y lastTwo two
  let F := generalCutOutputData data wf (Finset.univ.erase y) true
  let lift := q1217ActualChoiceOneShortenedAtoms data wf y
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase y) true
  let currentX := atoms.symm ⟨x, decide_eq_true (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)⟩
  have decoded : (atoms currentX).val = x := congrArg Subtype.val (atoms.apply_symm_apply _)
  have injective : Function.Injective (fun a : F.incidence.Atom => (atoms a).val) :=
    fun _ _ h => atoms.injective (Subtype.ext h)
  have singleton : lift {x} = {currentX} := by
    apply Finset.image_injective injective
    rw [lifted_image data wf y _ (by
      intro atom member
      have equality : atom = x := Finset.mem_singleton.mp member
      subst atom
      exact Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩), Finset.image_singleton, decoded]
  have live : lift S = {currentX} := by
    rw [same, pair]
    have outside (a : F.incidence.Atom) : (atoms a).val ≠ y :=
      (Finset.mem_erase.mp (of_decide_eq_true (atoms a).property)).1
    have only : lift {x, y} = lift {x} := by
      ext atom
      simp only [lift, q1217ActualChoiceOneShortenedAtoms, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      change ((atoms atom).val = x ∨ (atoms atom).val = y) ↔ (atoms atom).val = x
      simp only [outside atom, or_false]
    exact only.trans singleton
  have actualThree := lifted_three data wf regular y x S yState xState different three
  change F.incidence.PieceIsThree (lift S) (lift {x}) at actualThree
  rw [live, singleton] at actualThree
  have shortRecord : short.steps = T.steps.dropLast.map (fun sa => (lift sa.1, lift sa.2)) ++
      [(lift S, lift {x})] := by
    rw [shortSteps, expandedPrefix, List.map_append]
    rfl
  refine ⟨x, y, different, same.trans pair, pair, three, two,
    expanded, expandedStart, expandedSteps, expandedFour,
    freeWf, freeRegular, freeFull, freeNoTwo, fixedTwo,
    short, shortStart, shortRecord, shortFour.trans expandedFour, ?_,
    currentX, decoded, live, singleton, ?_, actualThree⟩
  · intro sa member
    apply shapes sa
    rw [expandedPrefix]
    exact List.mem_append_left _ member
  · rw [shortRecord, live, singleton]
    simp

end

end Boltzmann.HardSphere
