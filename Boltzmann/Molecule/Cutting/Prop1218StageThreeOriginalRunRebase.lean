module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeOtherPartsIsolation
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# Rebase an original Run after deletions in other SELECT parts

The original Run's own endpoints force all its cuts to lie in the selected
part. Terminal SELECT isolation then preserves complete piece data at every
recorded state and at the auxiliary original erase used by ThirtyThreeA.
Map the recorded states by deleting the other parts, retain the literal cuts,
and construct the exact new Run with the same Four count and classification.

The input Run may contain any elementary shape, including FortyFour. No
cut-containment or output-shape certificate is supplied by the caller.
Whole-family composition and restricted-part Four bounds remain subsequent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem remaining_list_facts (start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (D : Finset M.Atom) :
    M.proposition1217Remaining start steps ⊆ start ∧
      (∀ sa ∈ steps, Disjoint sa.2 (M.proposition1217Remaining start steps)) ∧
      M.proposition1217Remaining (start \ D)
          (steps.map (fun sa => (sa.1 \ D, sa.2))) =
        M.proposition1217Remaining start steps \ D := by
  classical
  induction steps generalizing start with
  | nil =>
      refine ⟨Finset.Subset.refl _, ?_, rfl⟩
      intro sa member
      simp at member
  | cons sa rest ih =>
      have tail := ih (start \ sa.2)
      have commute : (start \ D) \ sa.2 = (start \ sa.2) \ D := by
        ext a
        simp only [Finset.mem_sdiff]
        constructor <;> rintro ⟨⟨inside, first⟩, second⟩ <;>
          exact ⟨⟨inside, second⟩, first⟩
      refine ⟨tail.1.trans Finset.sdiff_subset, ?_, ?_⟩
      · intro sb member
        rcases List.mem_cons.mp member with rfl | member
        · exact Finset.disjoint_left.mpr fun a cut remains =>
            (Finset.mem_sdiff.mp (tail.1 remains)).2 cut
        · exact tail.2.1 sb member
      · change M.proposition1217Remaining ((start \ D) \ sa.2)
            (rest.map (fun sb => (sb.1 \ D, sb.2))) =
          M.proposition1217Remaining (start \ sa.2) rest \ D
        rw [commute]
        exact tail.2.2

private theorem otherParts_piece_data
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {D : Finset M.Atom} (removed : D ⊆ (G.erase A).biUnion id)
    {V : Finset M.Atom} (inside : V ⊆ S) (C : Finset M.Atom)
    {a : M.Atom} (inA : a ∈ A) :
    (∀ p : M.Port, M.portAtom p = a →
      M.piecePortForm (V \ D) C p = M.piecePortForm V C p) ∧
      M.pieceDegree (V \ D) C a = M.pieceDegree V C a ∧
      (M.PieceIsTwoAt (V \ D) C a ↔ M.PieceIsTwoAt V C a) := by
  classical
  have forms (p : M.Port) (owner : M.portAtom p = a) :
      M.piecePortForm (V \ D) C p = M.piecePortForm V C p := by
    have selected : M.portAtom p ∈ A := by rw [owner]; exact inA
    obtain ⟨intact, form⟩ := p1218_selectTerminal_otherParts_port_isolation
      hpath family terminal part inside removed selected
    simp only [piecePortForm, intact, form]
  have nonfixed : M.nonFixedPiecePortsIn (V \ D) C a =
      M.nonFixedPiecePortsIn V C a := by
    ext p
    rw [M.mem_nonFixedPiecePortsIn, M.mem_nonFixedPiecePortsIn]
    by_cases owner : M.portAtom p = a
    · rw [forms p owner]
    · simp only [owner, false_and]
  have fixed : M.fixedPiecePortsAt (V \ D) C a = M.fixedPiecePortsAt V C a := by
    ext p
    rw [M.mem_fixedPiecePortsAt, M.mem_fixedPiecePortsAt]
    by_cases owner : M.portAtom p = a
    · rw [forms p owner]
    · simp only [owner, false_and]
  have degrees : M.pieceDegree (V \ D) C a = M.pieceDegree V C a :=
    congrArg Finset.card nonfixed
  refine ⟨forms, degrees, ?_⟩
  simp only [PieceIsTwoAt, degrees, fixed]

private theorem otherParts_piece_shapes
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {D : Finset M.Atom} (removed : D ⊆ (G.erase A).biUnion id)
    {V C : Finset M.Atom} (inside : V ⊆ S) (cut : C ⊆ A) :
    (M.PieceIsElementary (V \ D) C ↔ M.PieceIsElementary V C) ∧
      (M.PieceIsFour (V \ D) C ↔ M.PieceIsFour V C) ∧
      ((M.PieceIsTwo (V \ D) C ∨ M.PieceIsThree (V \ D) C ∨
          M.PieceIsFour (V \ D) C ∨ M.PieceIsThirtyThreeA (V \ D) C) ↔
        (M.PieceIsTwo V C ∨ M.PieceIsThree V C ∨
          M.PieceIsFour V C ∨ M.PieceIsThirtyThreeA V C)) := by
  classical
  have singleOwner {a : M.Atom} (equal : C = {a}) : a ∈ A := by
    apply cut
    rw [equal]
    exact Finset.mem_singleton_self a
  have pairOwners {m n : M.Atom} (equal : C = {m, n}) : m ∈ A ∧ n ∈ A := by
    constructor
    · apply cut
      rw [equal]
      exact Finset.mem_insert_self m {n}
    · apply cut
      rw [equal]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
  have degrees {a : M.Atom} (member : a ∈ A) :
      M.pieceDegree (V \ D) C a = M.pieceDegree V C a :=
    (otherParts_piece_data hpath family terminal part removed inside C member).2.1
  have two : M.PieceIsTwo (V \ D) C ↔ M.PieceIsTwo V C := by
    constructor
    · rintro ⟨a, equal, shape⟩
      exact ⟨a, equal,
        (otherParts_piece_data hpath family terminal part removed inside C
          (singleOwner equal)).2.2.mp shape⟩
    · rintro ⟨a, equal, shape⟩
      exact ⟨a, equal,
        (otherParts_piece_data hpath family terminal part removed inside C
          (singleOwner equal)).2.2.mpr shape⟩
  have singleDegree (d : Nat) :
      (∃ a : M.Atom, C = {a} ∧ M.pieceDegree (V \ D) C a = d) ↔
        (∃ a : M.Atom, C = {a} ∧ M.pieceDegree V C a = d) := by
    constructor
    · rintro ⟨a, equal, value⟩
      exact ⟨a, equal, (degrees (singleOwner equal)).symm.trans value⟩
    · rintro ⟨a, equal, value⟩
      exact ⟨a, equal, (degrees (singleOwner equal)).trans value⟩
  have three : M.PieceIsThree (V \ D) C ↔ M.PieceIsThree V C := singleDegree 3
  have four : M.PieceIsFour (V \ D) C ↔ M.PieceIsFour V C := singleDegree 4
  have bonds {m n : M.Atom} (inM : m ∈ A) (inN : n ∈ A) :
      M.PieceBondBetween (V \ D) C m n ↔ M.PieceBondBetween V C m n := by
    have atM := (otherParts_piece_data hpath family terminal part removed inside C inM).1
    have atN := (otherParts_piece_data hpath family terminal part removed inside C inN).1
    constructor
    · rintro ⟨p, q, ownerP, ownerQ, formP, formQ, seesP, seesQ⟩
      exact ⟨p, q, ownerP, ownerQ, (atM p ownerP).symm.trans formP,
        (atN q ownerQ).symm.trans formQ, seesP, seesQ⟩
    · rintro ⟨p, q, ownerP, ownerQ, formP, formQ, seesP, seesQ⟩
      exact ⟨p, q, ownerP, ownerQ, (atM p ownerP).trans formP,
        (atN q ownerQ).trans formQ, seesP, seesQ⟩
  have pairDegree (d : Nat) :
      (∃ m n : M.Atom, m ≠ n ∧ C = {m, n} ∧
        M.PieceBondBetween (V \ D) C m n ∧
        M.pieceDegree (V \ D) C m = d ∧ M.pieceDegree (V \ D) C n = d) ↔
      (∃ m n : M.Atom, m ≠ n ∧ C = {m, n} ∧
        M.PieceBondBetween V C m n ∧
        M.pieceDegree V C m = d ∧ M.pieceDegree V C n = d) := by
    constructor
    · rintro ⟨m, n, distinct, equal, bond, degreeM, degreeN⟩
      obtain ⟨inM, inN⟩ := pairOwners equal
      exact ⟨m, n, distinct, equal, (bonds inM inN).mp bond,
        (degrees inM).symm.trans degreeM, (degrees inN).symm.trans degreeN⟩
    · rintro ⟨m, n, distinct, equal, bond, degreeM, degreeN⟩
      obtain ⟨inM, inN⟩ := pairOwners equal
      exact ⟨m, n, distinct, equal, (bonds inM inN).mpr bond,
        (degrees inM).trans degreeM, (degrees inN).trans degreeN⟩
  have thirty : M.PieceIsThirtyThree (V \ D) C ↔ M.PieceIsThirtyThree V C :=
    pairDegree 3
  have forty : M.PieceIsFortyFour (V \ D) C ↔ M.PieceIsFortyFour V C :=
    pairDegree 4
  have erasedTwo {m n : M.Atom} (inN : n ∈ A) :
      M.PieceIsTwoAt ((V \ D).erase m) {n} n ↔
        M.PieceIsTwoAt (V.erase m) {n} n := by
    have eraseInside : V.erase m ⊆ S := (Finset.erase_subset m V).trans inside
    have data := (otherParts_piece_data hpath family terminal part removed
      eraseInside {n} inN).2.2
    have commute : (V.erase m) \ D = (V \ D).erase m := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨different, inV⟩, outside⟩
        exact ⟨different, inV, outside⟩
      · rintro ⟨different, inV, outside⟩
        exact ⟨⟨different, inV⟩, outside⟩
    rw [commute] at data
    exact data
  have thirtyA : M.PieceIsThirtyThreeA (V \ D) C ↔ M.PieceIsThirtyThreeA V C := by
    constructor
    · rintro ⟨shape, m, n, distinct, equal, auxiliary⟩
      exact ⟨thirty.mp shape, m, n, distinct, equal,
        (erasedTwo (m := m) (pairOwners equal).2).mp auxiliary⟩
    · rintro ⟨shape, m, n, distinct, equal, auxiliary⟩
      exact ⟨thirty.mpr shape, m, n, distinct, equal,
        (erasedTwo (m := m) (pairOwners equal).2).mpr auxiliary⟩
  have elementary : M.PieceIsElementary (V \ D) C ↔ M.PieceIsElementary V C :=
    or_congr two (or_congr three (or_congr four (or_congr thirty forty)))
  exact ⟨elementary, four, or_congr two (or_congr three (or_congr four thirtyA))⟩

/-- Interpret the same original cutting after deleting atoms from other
terminal SELECT parts. Every cut and the run's own Four counter are retained;
cut containment is recovered internally from the original exact endpoint. -/
theorem p1218_selectTerminal_original_run_rebase
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {D : Finset M.Atom} (removed : D ⊆ (G.erase A).biUnion id)
    (Q : M.proposition1217Run)
    (start : Q.start = S) (finished : Q.remaining = S \ A) :
    ∃ Q' : M.proposition1217Run,
      Q'.start = S \ D ∧ Q'.remaining = (S \ A) \ D ∧
      Q'.steps = Q.steps.map (fun sa => (sa.1 \ D, sa.2)) ∧
      Q'.fourCount = Q.fourCount ∧
      (∀ sa ∈ Q.steps,
        (M.PieceIsTwo (sa.1 \ D) sa.2 ∨
          M.PieceIsThree (sa.1 \ D) sa.2 ∨
          M.PieceIsFour (sa.1 \ D) sa.2 ∨
          M.PieceIsThirtyThreeA (sa.1 \ D) sa.2) ↔
        (M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)) := by
  classical
  have facts := remaining_list_facts Q.start Q.steps D
  have stateInside : ∀ sa ∈ Q.steps, sa.1 ⊆ S := by
    intro sa member
    simpa only [start] using
      proposition1217_state_subset_of_mem Q.chain Q.piece_subset Q.head member
  have cutInside : ∀ sa ∈ Q.steps, sa.2 ⊆ A := by
    intro sa member a cut
    have inState := stateInside sa member (Q.piece_subset sa member cut)
    by_contra outside
    have remains : a ∈ Q.remaining := by
      rw [finished]
      exact Finset.mem_sdiff.mpr ⟨inState, outside⟩
    exact (Finset.disjoint_left.mp (facts.2.1 sa member)) cut remains
  have separate : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro a inA inD
    obtain ⟨B, member, inB⟩ := Finset.mem_biUnion.mp (removed inD)
    have other := Finset.mem_erase.mp member
    exact (Finset.disjoint_left.mp
      (family.2 A part B other.2 other.1.symm)) inA inB
  let Q' : M.proposition1217Run :=
    { start := S \ D
      steps := Q.steps.map (fun sa => (sa.1 \ D, sa.2))
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a cut
        exact Finset.mem_sdiff.mpr ⟨Q.piece_subset old oldMember cut,
          fun inD => (Finset.disjoint_left.mp separate)
            (cutInside old oldMember cut) inD⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        exact (otherParts_piece_shapes hpath family terminal part removed
          (stateInside old oldMember) (cutInside old oldMember)).1.mpr
            (Q.elementary old oldMember)
      chain := by
        apply List.isChain_map_of_isChain
          (fun sa : Finset M.Atom × Finset M.Atom => (sa.1 \ D, sa.2)) _ Q.chain
        intro sa sb link
        change sb.1 \ D = (sa.1 \ D) \ sa.2
        rw [link]
        ext a
        simp only [Finset.mem_sdiff]
        constructor <;> rintro ⟨⟨inside, first⟩, second⟩ <;>
          exact ⟨⟨inside, second⟩, first⟩
      head := by
        intro sa member
        have mapped : (Q.steps.map (fun sb => (sb.1 \ D, sb.2))).head? = some sa :=
          member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        change old.1 \ D = S \ D
        rw [Q.head old oldHead, start] }
  refine ⟨Q', rfl, ?_, rfl, ?_, ?_⟩
  · change M.proposition1217Remaining (S \ D)
        (Q.steps.map (fun sa => (sa.1 \ D, sa.2))) = (S \ A) \ D
    calc
      _ = M.proposition1217Remaining Q.start Q.steps \ D := by
        simpa only [start] using facts.2.2
      _ = (S \ A) \ D := congrArg (fun B : Finset M.Atom => B \ D) finished
  · change (Q.steps.map (fun sa => (sa.1 \ D, sa.2))).countP
        (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      Q.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using
      (otherParts_piece_shapes hpath family terminal part removed
        (stateInside sa member) (cutInside sa member)).2.1
  · intro sa member
    exact (otherParts_piece_shapes hpath family terminal part removed
      (stateInside sa member) (cutInside sa member)).2.2

end Boltzmann.Molecule.RawIncidence
