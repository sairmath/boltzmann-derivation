module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionRestoration
public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# The exact restored sigma census on a recorded region prefix

The reference state and the original region A stay fixed. At each recorded
pre-state, atoms outside A are restored to their reference presence. The
source restoration theorem supplies equality of intactness on every segment
meeting A, so the current degrees of A and the degree after a virtual first
atom deletion agree in the two states.

An actual degree-two singleton in A and an actual 33A pair wholly in A each
increase twice sigma by two. A degree-three singleton, a mixed pair, and a
cleanup outside A have zero restored increment. The pair argument uses its
actual refinement witness, which need not list the action's selected atom
first. No detached molecule, replacement Run, endpoint estimate, or bound on
remote contact fibers is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual degree-two pieces wholly inside the original selected region. -/
noncomputable def proposition1218StageTwoRegionTwoCount (M : RawIncidence)
    (A : Finset M.Atom) (R : M.proposition1217Run) : ℕ :=
  R.steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A)

/-- Actual 33A pieces whose two atoms both belong to the original region. -/
noncomputable def proposition1218StageTwoInternalPairCount (M : RawIncidence)
    (A : Finset M.Atom) (R : M.proposition1217Run) : ℕ :=
  R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A)

/-- A singleton inside A obeys the general C/O cut law at its actual degree. -/
theorem p1218_restored_sigma_single
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (S A T : Finset M.Atom)
    (agree : ∀ e : M.Edge, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A T) e))
    {m : M.Atom} (selected : m ∈ A) (member : m ∈ T) :
    M.sigmaTwo (M.proposition1218StageTwoRestoredState S A (T \ {m})) =
      M.sigmaTwo (M.proposition1218StageTwoRestoredState S A T) + 6 -
        2 * M.degreeIn T m := by
  have restoredMember : m ∈ M.proposition1218StageTwoRestoredState S A T :=
    Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨selected, member⟩)
  have degree := p1218_region_restored_degree S A T agree selected
  have inside : ({m} : Finset M.Atom) ∩ A = {m} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro equal
      exact ⟨equal, equal.symm ▸ selected⟩
  rw [p1218_restoredState_sdiff S A T {m}, inside, Finset.sdiff_singleton_eq_erase]
  rw [M.sigmaTwo_erase hpath hacyclic hreg hnoTwo restoredMember, ← degree]

/-- An internal pair retains the original 33A refinement order. Its first
atom has degree three and its second has degree two after that deletion. -/
theorem p1218_restored_sigma_internal_pair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (S A T : Finset M.Atom)
    (agree : ∀ e : M.Edge, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A T) e))
    {B : Finset M.Atom} (inside : B ⊆ A) (current : B ⊆ T)
    (shape : M.PieceIsThirtyThreeA T B) :
    M.sigmaTwo (M.proposition1218StageTwoRestoredState S A (T \ B)) =
      M.sigmaTwo (M.proposition1218StageTwoRestoredState S A T) + 2 := by
  obtain ⟨pair, m, n, different, cut, second⟩ := shape
  have hmB : m ∈ B := by rw [cut]; simp
  have hnB : n ∈ B := by rw [cut]; simp
  have hmA : m ∈ A := inside hmB
  have hnA : n ∈ A := inside hnB
  have hmT : m ∈ T := current hmB
  have hnT : n ∈ T := current hnB
  have hmV : m ∈ M.proposition1218StageTwoRestoredState S A T :=
    Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hmA, hmT⟩)
  have hnV : n ∈ (M.proposition1218StageTwoRestoredState S A T).erase m :=
    Finset.mem_erase.mpr ⟨different.symm,
      Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnA, hnT⟩)⟩
  have firstDegree : M.degreeIn T m = 3 := by
    rw [← M.pieceDegree_eq_degreeIn hpath hreg hmB]
    exact M.pieceDegree_eq_three_of_pieceIsThirtyThree pair m hmB
  have restoredFirst :
      M.degreeIn (M.proposition1218StageTwoRestoredState S A T) m = 3 :=
    (p1218_region_restored_degree S A T agree hmA).symm.trans firstDegree
  have secondDegree : M.degreeIn (T.erase m) n = 2 := by
    rw [← M.pieceDegree_singleton hpath hreg]
    exact second.1
  have secondEqual := p1218_region_restored_sdiff_degree S A T agree {m} hnA
  simp only [Finset.sdiff_singleton_eq_erase] at secondEqual
  have restoredSecond :
      M.degreeIn ((M.proposition1218StageTwoRestoredState S A T).erase m) n = 2 :=
    secondEqual.symm.trans secondDegree
  have firstLaw := M.sigmaTwo_erase hpath hacyclic hreg hnoTwo hmV
  have secondLaw := M.sigmaTwo_erase hpath hacyclic hreg hnoTwo hnV
  have remainder :
      M.proposition1218StageTwoRestoredState S A (T \ B) =
        ((M.proposition1218StageTwoRestoredState S A T).erase m).erase n := by
    rw [p1218_restoredState_sdiff S A T B, Finset.inter_eq_left.mpr inside, cut]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  rw [remainder]
  rw [restoredFirst] at firstLaw
  rw [restoredSecond] at secondLaw
  omega

/-- Each actual region action contributes precisely the two internal
counters. Partners outside A are restored, so mixed pairs contribute zero. -/
theorem p1218_regionAction_restored_sigma
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {S L A T B : Finset M.Atom}
    (agree : ∀ e : M.Edge, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A T) e))
    (action : M.proposition1218StageTwoRegionAction L A T B) :
    M.sigmaTwo (M.proposition1218StageTwoRestoredState S A (T \ B)) =
      M.sigmaTwo (M.proposition1218StageTwoRestoredState S A T) +
        2 * ((if M.PieceIsTwo T B ∧ B ⊆ A then 1 else 0 : ℤ) +
          (if M.PieceIsThirtyThreeA T B ∧ B ⊆ A then 1 else 0 : ℤ)) := by
  have notPair (m : M.Atom) : ¬ M.PieceIsThirtyThreeA T {m} := by
    intro shape
    have card := M.card_eq_two_of_pieceIsThirtyThree shape.1
    simp at card
  cases action with
  | @single m selected member _ _ shape =>
      have inside : ({m} : Finset M.Atom) ⊆ A := Finset.singleton_subset_iff.mpr selected
      have law := p1218_restored_sigma_single hpath hacyclic hreg hnoTwo S A T
        agree selected (Finset.mem_inter.mp member).2
      rcases shape with two | three
      · have degree : M.degreeIn T m = 2 := by
          obtain ⟨n, equal, atTwo⟩ := two
          have same := Finset.singleton_injective equal
          subst n
          simpa only [M.pieceDegree_singleton hpath hreg] using atTwo.1
        rw [degree] at law
        simp [two, inside, notPair m]
        omega
      · have notTwo : ¬ M.PieceIsTwo T {m} := by
          obtain ⟨n, hn, atThree⟩ := three
          rintro ⟨k, hk, atTwo⟩
          have same : n = k := Finset.singleton_inj.mp (hn.symm.trans hk)
          have twoDegree : M.pieceDegree T {m} n = 2 := by
            rw [same]
            exact atTwo.1
          omega
        have degree : M.degreeIn T m = 3 := by
          obtain ⟨n, equal, atThree⟩ := three
          have same := Finset.singleton_injective equal
          subst n
          simpa only [M.pieceDegree_singleton hpath hreg] using atThree
        rw [degree] at law
        simp [notTwo, notPair m]
        omega
  | @pair m k selected member partner _ degree _ _ shape =>
      have notTwo : ¬ M.PieceIsTwo T {m, k} := by
        intro two
        have one := M.card_eq_one_of_pieceIsTwo two
        have two := M.card_eq_two_of_pieceIsThirtyThree shape.1
        omega
      by_cases hkA : k ∈ A
      · have inside : ({m, k} : Finset M.Atom) ⊆ A :=
          Finset.insert_subset_iff.mpr ⟨selected, Finset.singleton_subset_iff.mpr hkA⟩
        have current : ({m, k} : Finset M.Atom) ⊆ T :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp member).2,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp partner).2⟩
        have law := p1218_restored_sigma_internal_pair hpath hacyclic hreg hnoTwo
          S A T agree inside current shape
        simpa [notTwo, shape, inside] using law
      · have outside : ¬ ({m, k} : Finset M.Atom) ⊆ A :=
          fun subset => hkA (subset (by simp))
        have sameCut : ({m, k} : Finset M.Atom) ∩ A = {m} := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨equal | equal, ha⟩
            · exact equal
            · exact False.elim (hkA (equal ▸ ha))
          · intro equal
            exact ⟨Or.inl equal, equal.symm ▸ selected⟩
        have sameState :
            M.proposition1218StageTwoRestoredState S A (T \ {m, k}) =
              M.proposition1218StageTwoRestoredState S A (T \ {m}) := by
          rw [p1218_restoredState_sdiff S A T {m, k}, sameCut,
            p1218_restoredState_sdiff S A T {m},
            Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr selected)]
        have law := p1218_restored_sigma_single hpath hacyclic hreg hnoTwo S A T
          agree selected (Finset.mem_inter.mp member).2
        rw [sameState]
        rw [degree] at law
        simp [outside]
        omega
  | @cleanup m member degree shape =>
      by_cases selected : m ∈ A
      · have inside : ({m} : Finset M.Atom) ⊆ A := Finset.singleton_subset_iff.mpr selected
        have law := p1218_restored_sigma_single hpath hacyclic hreg hnoTwo S A T
          agree selected (Finset.mem_inter.mp member).2
        rw [degree] at law
        simp [shape, inside, notPair m]
        omega
      · have outside : ¬ ({m} : Finset M.Atom) ⊆ A :=
          fun subset => selected (subset (Finset.mem_singleton_self m))
        have empty : ({m} : Finset M.Atom) ∩ A = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a member
          obtain ⟨singleton, inA⟩ := Finset.mem_inter.mp member
          exact selected (Finset.mem_singleton.mp singleton ▸ inA)
        rw [p1218_restoredState_sdiff S A T {m}, empty, Finset.sdiff_empty]
        simp [outside]

/-- Exact increments telescope on the displayed chain and head, without
constructing another Run or changing any recorded pre-state. -/
theorem p1218_regionChain_restored_sigma
    (S A : Finset M.Atom) (steps : List (Finset M.Atom × Finset M.Atom))
    (T : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = T)
    (increment : ∀ sa ∈ steps,
      M.sigmaTwo (M.proposition1218StageTwoRestoredState S A (sa.1 \ sa.2)) =
        M.sigmaTwo (M.proposition1218StageTwoRestoredState S A sa.1) +
          2 * ((if M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A then 1 else 0 : ℤ) +
            (if M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A then 1 else 0 : ℤ))) :
    M.sigmaTwo (M.proposition1218StageTwoRestoredState S A
        (M.proposition1217Remaining T steps)) =
      M.sigmaTwo (M.proposition1218StageTwoRestoredState S A T) +
        2 * ((steps.countP (fun sa => decide (M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A)) +
          steps.countP (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A)) : ℕ) : ℤ) := by
  induction steps generalizing T with
  | nil => simp [proposition1217Remaining]
  | cons sa rest ih =>
      have state : sa.1 = T := head sa (by simp)
      have first := increment sa List.mem_cons_self
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sb ∈ rest.head?, sb.1 = T \ sa.2 := by
        intro sb member
        exact (link sb member).trans (congrArg (fun X => X \ sa.2) state)
      have tail := ih (T \ sa.2) tailChain tailHead
        (fun sb member => increment sb (List.mem_cons_of_mem _ member))
      change M.sigmaTwo (M.proposition1218StageTwoRestoredState S A
        (M.proposition1217Remaining (T \ sa.2) rest)) = _
      rw [state] at first
      rw [tail]
      by_cases two : M.PieceIsTwo sa.1 sa.2 ∧ sa.2 ⊆ A <;>
        by_cases pair : M.PieceIsThirtyThreeA sa.1 sa.2 ∧ sa.2 ⊆ A <;>
        simp only [state] at two pair <;>
        simp [List.countP_cons, state, two, pair] at first ⊢ <;> omega

/-- The exact restored census for the same actual region Run. All
intactness equalities come from its source actions and original no-two
entry condition; they are not certificates supplied by the caller. -/
theorem p1218_regionRun_restored_sigma
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {A : Finset M.Atom} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps,
      M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2) :
    M.sigmaTwo (M.proposition1218StageTwoRestoredState U.state A R.remaining) =
      M.sigmaTwo U.state +
        2 * ((M.proposition1218StageTwoRegionTwoCount A R +
          M.proposition1218StageTwoInternalPairCount A R : ℕ) : ℤ) := by
  have increment (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ R.steps) :=
    p1218_regionAction_restored_sigma hpath hacyclic hreg hnoTwo
      (fun _ meets => p1218_region_record_restored_intact hpath hreg hnoTwo hbond
        forest hno hA connected ready R start actions member meets)
      (actions sa member)
  have census := p1218_regionChain_restored_sigma U.state A R.steps R.start
    R.chain R.head increment
  change M.sigmaTwo (M.proposition1218StageTwoRestoredState U.state A R.remaining) =
    M.sigmaTwo (M.proposition1218StageTwoRestoredState U.state A R.start) +
      2 * ((M.proposition1218StageTwoRegionTwoCount A R +
        M.proposition1218StageTwoInternalPairCount A R : ℕ) : ℤ) at census
  simpa only [start, p1218_restoredState_start] using census

end Boltzmann.Molecule.RawIncidence
