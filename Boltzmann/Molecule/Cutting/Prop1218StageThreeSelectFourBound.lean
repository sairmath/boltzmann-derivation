module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectFamilyRun
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeRestrictedFour

/-!
# Stage 3: the sharp Four bound for the original SELECT-family Run

Source: arXiv:2408.07818v3, Section 13.5, Stage 3. Retain one actual
family Run and its native counters. Every selected part retains an initial
seed through the genuine merge trace. A positive Four counter excludes
all degree-three seeds, so disjoint positive parts inject into Y minus Z.
The same original Run therefore has at most Y.card Fours.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem selectTrace_parts_hit_seed
    {S H B : Finset M.Atom} {F G : Finset (Finset M.Atom)} {n : Nat}
    (trace : M.proposition1218StageThreeSelectTrace S H F G n)
    (hits : ∀ A ∈ F, ∃ a ∈ A, a ∈ B) :
    ∀ A ∈ G, ∃ a ∈ A, a ∈ B := by
  classical
  revert hits
  induction trace with
  | nil _ =>
      intro hits
      exact hits
  | @step F G q n bridge _ _ _ ih =>
      intro hits
      apply ih
      intro A member
      change A ∈ insert (M.proposition1218StageThreeSelectMergedPart bridge)
        ((F.erase bridge.left).erase bridge.right) at member
      rcases Finset.mem_insert.mp member with rfl | old
      · obtain ⟨a, inLeft, inB⟩ := hits bridge.left bridge.left_mem
        refine ⟨a, ?_, inB⟩
        change a ∈ bridge.left ∪ bridge.right ∪
          M.proposition1218StageThreeSelectInterior bridge
        exact Finset.mem_union_left _ (Finset.mem_union_left _ inLeft)
      · have inOld : A ∈ F :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp old).2).2
        exact hits A inOld

private theorem selectInitialFamily_parts_hit_seed
    (S B A : Finset M.Atom)
    (part : A ∈ M.proposition1218StageThreeSelectInitialFamily S B) :
    ∃ a ∈ A, a ∈ B := by
  classical
  change A ∈ (Finset.univ : Finset (M.AtomIn B)).image
    (M.proposition1218StageThreeSelectInitialPart S B) at part
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp part
  refine ⟨a.1, ?_, a.2⟩
  exact (p1218_selectInitialPart_mem S B a a.1).mpr
    ⟨a.2, Relation.EqvGen.refl _⟩

private theorem selectFamily_sum_le_seed_card
    (G : Finset (Finset M.Atom)) (C : Finset M.Atom)
    (f : Finset M.Atom → Nat)
    (disjoint : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)
    (unit : ∀ A ∈ G, f A ≤ 1)
    (hits : ∀ A ∈ G, 0 < f A → ∃ a ∈ A, a ∈ C) :
    G.sum f ≤ C.card := by
  classical
  let P := G.filter fun A => f A ≠ 0
  have allHit : ∀ A : ↥P, ∃ a : ↥C, a.val ∈ A.val := by
    intro A
    have member := Finset.mem_filter.mp A.property
    obtain ⟨a, inA, inC⟩ := hits A.val member.1 (Nat.pos_of_ne_zero member.2)
    exact ⟨⟨a, inC⟩, inA⟩
  choose charge charged using allHit
  have injective : Function.Injective charge := by
    intro A B same
    apply Subtype.ext
    by_contra different
    have apart := disjoint A.val (Finset.mem_filter.mp A.property).1
      B.val (Finset.mem_filter.mp B.property).1 different
    have inB : (charge A).val ∈ B.val := by
      rw [same]
      exact charged B
    exact Finset.disjoint_left.mp apart (charged A) inB
  have cardBound : P.card ≤ C.card := Finset.card_le_card_of_injective injective
  calc
    G.sum f = P.sum f := (Finset.sum_filter_ne_zero (f := f) G).symm
    _ ≤ P.sum (fun _ => 1) := Finset.sum_le_sum fun A member =>
      unit A (Finset.mem_filter.mp member).1
    _ = P.card := by simp
    _ ≤ C.card := cardBound

/-- Charge any family of unit Four counters to the original SELECT seeds.
The positive-count degree consequence excludes every degree-three seed;
the existing merge trace and disjointness make the charge injective. -/
theorem p1218_selectOutput_fourCounts_le_seed_card
    {U : M.proposition1217UD}
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    (f : Finset M.Atom → Nat)
    (bounds : ∀ A ∈ G, f A ≤ 1 ∧
      (0 < f A → ∀ a ∈ A, M.degreeIn U.state a = 4)) :
    G.sum f ≤ Y.card := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let C := Y \ Z
  let B := Z ∪ C
  obtain ⟨_, _, _, _, trace, family, _⟩ := output
  have hits : ∀ A ∈ G, ∃ a ∈ A, a ∈ B :=
    selectTrace_parts_hit_seed trace
      (fun A part => selectInitialFamily_parts_hit_seed U.state B A part)
  have positiveHits : ∀ A ∈ G, 0 < f A → ∃ a ∈ A, a ∈ C := by
    intro A part positive
    obtain ⟨a, inA, inB⟩ := hits A part
    have degreeFour := (bounds A part).2 positive a inA
    have notZ : a ∉ Z := by
      intro inZ
      have degreeThree := (p1218_mem_stageTwoDegreeThree U.state U.lower a).mp
        (p1218_stageTwoZ_subset_degreeThree U.state U.lower Y inZ)
      omega
    exact ⟨a, inA, (Finset.mem_union.mp inB).resolve_left notZ⟩
  have sumBound : G.sum f ≤ C.card :=
    selectFamily_sum_le_seed_card G C f family.2
      (fun A part => (bounds A part).1) positiveHits
  exact sumBound.trans (Finset.card_le_card Finset.sdiff_subset)

/-- Bound the original SELECT-family Run's own Four count by its seed
budget. The once-produced Run, native executions and original piece
classification are retained throughout the seed charge. -/
theorem p1218_selectFamily_original_run_four_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    ∃ R : M.proposition1217Run,
      R.start = U.state ∧
      R.remaining = U.state \ G.biUnion id ∧
      R.fourCount ≤ Y.card ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  obtain ⟨R, f, start, remaining, four, shapes, natives⟩ :=
    p1218_selectFamily_original_run hpath hacyclic hreg htop hbottom hNoTwo
      canonical output
  have bounds : ∀ A ∈ G,
      f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, M.degreeIn U.state a = 4) := by
    intro A part
    obtain ⟨fin, t, p, native, _finished⟩ := natives A part
    exact p1218_selectPart_native_four_bound hpath hacyclic hreg htop hbottom
      canonical output part native
  refine ⟨R, start, remaining, ?_, shapes⟩
  rw [four]
  exact p1218_selectOutput_fourCounts_le_seed_card output f bounds

end Boltzmann.Molecule.RawIncidence
