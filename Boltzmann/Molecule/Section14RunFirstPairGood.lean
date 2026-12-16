module

public import Boltzmann.Molecule.Section14FirstPairWitness
public import Boltzmann.Molecule.Section14RunFreeReference
public import Boltzmann.Molecule.Section14ReferenceNearFar
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# First-pair goodness on the actual original chronological replay

Only the original partial run and its Three prefix are used. The two
pair fixed ends were initially nonfixed at the beginning of the block.
Their proved original free creators and the original contact equations
supply Definition 9.4 goodness directly on the original component list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- The original replay itself has one good piece in each subcase whenever
its first-pair fixed ends were created during its recorded Three prefix. -/
theorem section14_run_first_pair_witnesses (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (R P : M.proposition1217Run) {post : List (Finset M.Atom × Finset M.Atom)} {A : Finset M.Atom}
    (steps : R.steps = P.steps ++ (P.remaining, A) :: post)
    (threes : ∀ entry ∈ P.steps, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA P.remaining A)
    (initial : ∀ port : M.Port, M.portAtom port ∈ A →
      M.portForm P.start port ≠ .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ first second : Section14FreeReference M P.steps,
      ∃ _pair : Section14FirstPairWitness M R.steps first.port second.port,
      ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port) ∧
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon (M.portEdge first.port) (M.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces R.steps) := by
  obtain ⟨n1, n2, different, atoms, _, degree1, degree2⟩ := pair.1
  have pairMember : (P.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have inside := R.piece_subset (P.remaining, A) pairMember
  have fixed (atom : M.Atom) (selected : atom ∈ A) (degree : M.pieceDegree P.remaining A atom = 3) :
      ∃ port : M.Port, M.portAtom port = atom ∧ M.portForm P.remaining port = .nonemptyEnd .fixed := by
    have value : M.degreeIn P.remaining atom = 3 :=
      (M.pieceDegree_eq_degreeIn path regular selected).symm.trans degree
    have count := M.degreeIn_add_card_fixedPortsIn top bottom P.remaining atom
    obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp (by omega : (M.fixedPortsIn P.remaining atom).card = 1)
    refine ⟨port, (M.mem_fixedPortsIn _ _ _).mp ?_⟩
    rw [singleton]; exact Finset.mem_singleton_self _
  obtain ⟨f1, owner1, form1⟩ := fixed n1 (by rw [atoms]; simp) degree1
  obtain ⟨f2, owner2, form2⟩ := fixed n2 (by rw [atoms]; simp) degree2
  have alive1 : M.portAtom f1 ∈ P.remaining := owner1.symm ▸ inside (by rw [atoms]; simp)
  have alive2 : M.portAtom f2 ∈ P.remaining := owner2.symm ▸ inside (by rw [atoms]; simp)
  obtain ⟨first, same1, removed⟩ := M.section14_run_created_reference path acyclic regular
    P threes alive1 (initial f1 (by rw [owner1, atoms]; simp)) form1
  obtain ⟨second, same2, _⟩ := M.section14_run_created_reference path acyclic regular
    P threes alive2 (initial f2 (by rw [owner2, atoms]; simp)) form2
  have pair' : M.PieceIsThirtyThreeA P.remaining {n1, n2} := atoms ▸ pair
  have notSame := M.section14_pair_references_not_same noTwo different pair'.1 removed
    owner1 owner2 first.owner same1 same2
  let witness : Section14FirstPairWitness M R.steps first.port second.port :=
    ⟨P.steps, P.remaining, n1, n2, post,
      by simpa only [atoms] using steps,
      different, pair', f1, f2, owner1, owner2, form1, form2, same1, same2⟩
  refine ⟨first, second, witness, notSame, ?_⟩
  intro links layers index ctx
  have phase1 : ∀ z ∈ support, z.1 (M.portEdge first.port) = z.1 (M.portEdge f1) := by
    intro z selected
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z (contacts z selected) same1).symm
  have phase2 : ∀ z ∈ support, z.1 (M.portEdge second.port) = z.1 (M.portEdge f2) := by
    intro z selected
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z (contacts z selected) same2).symm
  have good := M.section14_reference_near_far path acyclic regular top bottom different pair'
    owner1 owner2 form1 form2 first second notSame epsilon support phase1 phase2 links layers index (after := post)
  change 1 ≤ ctx.goodCount (M.section14RecordedPieces _) at good
  have recorded : R.steps = P.steps ++ (P.remaining, {n1, n2}) :: post := by
    simpa only [atoms] using steps
  rwa [← recorded] at good

/-- The existing reference API projects the SAME retained pair witness. -/
theorem section14_run_first_pair_good_references (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (R P : M.proposition1217Run) {post : List (Finset M.Atom × Finset M.Atom)} {A : Finset M.Atom}
    (steps : R.steps = P.steps ++ (P.remaining, A) :: post)
    (threes : ∀ entry ∈ P.steps, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA P.remaining A)
    (initial : ∀ port : M.Port, M.portAtom port ∈ A →
      M.portForm P.start port ≠ .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ first second : Section14FreeReference M P.steps,
      ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port) ∧
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon (M.portEdge first.port) (M.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces R.steps) := by
  obtain ⟨first, second, _pair, notSame, good⟩ := M.section14_run_first_pair_witnesses
    path acyclic regular top bottom noTwo R P steps threes pair initial epsilon presentations support contacts
  exact ⟨first, second, notSame, good⟩

/-- The original public edge-only count is the projection of the SAME
recorded reference producer, retaining its unchanged statement. -/
theorem section14_run_first_pair_good_count (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (R P : M.proposition1217Run) {post : List (Finset M.Atom × Finset M.Atom)} {A : Finset M.Atom}
    (steps : R.steps = P.steps ++ (P.remaining, A) :: post)
    (threes : ∀ entry ∈ P.steps, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA P.remaining A)
    (initial : ∀ port : M.Port, M.portAtom port ∈ A →
      M.portForm P.start port ≠ .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ first second : M.Edge,
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces R.steps) := by
  obtain ⟨first, second, _, good⟩ := M.section14_run_first_pair_good_references
    path acyclic regular top bottom noTwo R P steps threes pair initial epsilon presentations support contacts
  exact ⟨M.portEdge first.port, M.portEdge second.port, good⟩

end
end Boltzmann.Molecule.RawIncidence
