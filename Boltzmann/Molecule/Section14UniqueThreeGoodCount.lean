module

public import Boltzmann.Molecule.Section14UniqueThreeFirstPair
public import Boltzmann.Molecule.Section14ReferenceNearFar
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# The first pair of a one-three cluster supplies a good piece in both subcases

Its two fixed ends were created during the actual preceding Three cuts.
Use their existing recorded free-reference witnesses, NoTwo separation,
and regular-contact equality on each original ov-segment. The established
Definition 9.4 near/far theorem then counts a good piece in the same run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- On regular-contact support, the first pair of an actual one-three
cluster supplies a good piece in each of the two literal near/far cases.
The original record and its preceding free-reference cuts are retained. -/
theorem section14_one_three_first_pair_good_count (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (joining : M.Atom)
    (others : ∀ a : M.Atom, a ≠ joining → M.degreeIn Finset.univ a = 4)
    (R : M.proposition1217Run) (start : R.start = Finset.univ)
    {pre post : List (Finset M.Atom × Finset M.Atom)} {current : DownState M} {A : Finset M.Atom}
    (steps : R.steps = pre ++ (current.remaining, A) :: post)
    (run : M.proposition133DownRecordedRun M.initialDownState pre current)
    (threes : ∀ entry ∈ pre, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA current.remaining A)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily) :
    let support : Set (Definition94Variables d M) :=
      {state | ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon}
    ∃ first second : M.Edge,
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces R.steps) := by
  intro support
  obtain ⟨_, initial⟩ := M.section14_one_three_first_pair_boundary path regular top bottom
    joining others R start steps run threes pair
  obtain ⟨n1, n2, different, atoms, _, degree1, degree2⟩ := pair.1
  have pairMember : (current.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have inside := R.piece_subset (current.remaining, A) pairMember
  have fixed (atom : M.Atom) (selected : atom ∈ A) (degree : M.pieceDegree current.remaining A atom = 3) :
      ∃ port : M.Port, M.portAtom port = atom ∧ M.portForm current.remaining port = .nonemptyEnd .fixed := by
    have value : M.degreeIn current.remaining atom = 3 :=
      (M.pieceDegree_eq_degreeIn path regular selected).symm.trans degree
    have count := M.degreeIn_add_card_fixedPortsIn top bottom current.remaining atom
    obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp (by omega : (M.fixedPortsIn current.remaining atom).card = 1)
    refine ⟨port, (M.mem_fixedPortsIn _ _ _).mp ?_⟩
    rw [singleton]; exact Finset.mem_singleton_self _
  obtain ⟨f1, owner1, form1⟩ := fixed n1 (by rw [atoms]; simp) degree1
  obtain ⟨f2, owner2, form2⟩ := fixed n2 (by rw [atoms]; simp) degree2
  have alive1 : M.portAtom f1 ∈ current.remaining := owner1.symm ▸ inside (by rw [atoms]; simp)
  have alive2 : M.portAtom f2 ∈ current.remaining := owner2.symm ▸ inside (by rw [atoms]; simp)
  obtain ⟨first, same1, removed⟩ := M.section14_down_created_reference path acyclic regular
    run threes alive1 (initial f1 alive1) form1
  obtain ⟨second, same2, _⟩ := M.section14_down_created_reference path acyclic regular
    run threes alive2 (initial f2 alive2) form2
  have pair' : M.PieceIsThirtyThreeA current.remaining {n1, n2} := atoms ▸ pair
  have notSame := M.section14_pair_references_not_same noTwo different pair'.1 removed
    owner1 owner2 first.owner same1 same2
  refine ⟨M.portEdge first.port, M.portEdge second.port, ?_⟩
  intro links layers index ctx
  have phase1 : ∀ z ∈ support, z.1 (M.portEdge first.port) = z.1 (M.portEdge f1) := by
    intro z contacts
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z contacts same1).symm
  have phase2 : ∀ z ∈ support, z.1 (M.portEdge second.port) = z.1 (M.portEdge f2) := by
    intro z contacts
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z contacts same2).symm
  have good := M.section14_reference_near_far path acyclic regular top bottom different pair'
    owner1 owner2 form1 form2 first second notSame epsilon support phase1 phase2 links layers index (after := post)
  change 1 ≤ ctx.goodCount (M.section14RecordedPieces _) at good
  have recorded : R.steps = pre ++ (current.remaining, {n1, n2}) :: post := by
    simpa only [atoms] using steps
  rwa [← recorded] at good

end
end Boltzmann.Molecule.RawIncidence
