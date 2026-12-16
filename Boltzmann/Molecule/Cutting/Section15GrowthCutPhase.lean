module

public import Boltzmann.Molecule.Section15GrowthActivation
public import Boltzmann.Molecule.Cutting.Section15TransCentralActual

/-!
# Literal ordered growth cuts in Proposition 15.1, case (1)

Locked source: arXiv:2408.07818v3, printed page 186, case (1). The recorded
one-bond insertion order is executed on original current carriers. At its
turn an atom is cut singly unless the distinguished activation atom is
still present, adjacent, and currently degree three; that pair is unsplit.
The actual complete-molecule replay is the existing Section 10--13 executor.

An already removed attaching neighbor forbids a {4} output at every such
growth insertion. This covers later growth phases, not the first atom of
the initial tree. No {33A}, physical goodness, subcase bound, or complete
Proposition 15.1 conclusion is assumed or asserted here. In particular the
general Proposition-15.1 input is not silently declared full.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The printed live-partner test uses the real current port degree. -/
def section15GrowthCutAction (M : RawIncidence) (m n : M.Atom)
    (S : Finset M.Atom) : ToyMainAction M :=
  if m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3 then
    .upperPair n m else .upperSingle n

/-- Ordered original pre-states, exact unsplit cuts, and literal survivors. -/
def section15GrowthCutPhase (M : RawIncidence) (m : M.Atom)
    (S : Finset M.Atom) (added : List M.Atom) :
    List (Finset M.Atom × ToyMainAction M) × Finset M.Atom :=
  match added with
  | [] => ([], S)
  | n :: rest =>
      let op := M.section15GrowthCutAction m n S
      let later := M.section15GrowthCutPhase m (S \ op.atoms) rest
      ((S, op) :: later.1, later.2)

theorem section15GrowthCutPhase_length (M : RawIncidence) (m : M.Atom)
    (S : Finset M.Atom) (added : List M.Atom) :
    (M.section15GrowthCutPhase m S added).1.length = added.length := by
  induction added generalizing S with
  | nil => rfl
  | cons n rest ih => simp only [section15GrowthCutPhase, List.length_cons, ih]

/-- Exact original survivors, not merely equality of their cardinalities. -/
theorem section15GrowthCutPhase_remaining_fold (M : RawIncidence) (m : M.Atom)
    (S : Finset M.Atom) (added : List M.Atom) :
    ((M.section15GrowthCutPhase m S added).1.map Prod.snd).foldl
      (fun T op => T \ op.atoms) S = (M.section15GrowthCutPhase m S added).2 := by
  induction added generalizing S with
  | nil => rfl
  | cons n rest ih =>
      simpa only [section15GrowthCutPhase, List.map_cons, List.foldl_cons] using
        ih (S \ (M.section15GrowthCutAction m n S).atoms)

/-- Actual unsplit complete-molecule replay on exactly the recorded states. -/
def section15GrowthCutPhase_actual (M : RawIncidence) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (M.section15GrowthCutPhase m S added).2 :=
  M.section15GrowthCutPhase_remaining_fold m S added ▸
    M.toyCutMainActions allC S data wf stateMap
      ((M.section15GrowthCutPhase m S added).1.map Prod.snd)

/-- A live atom with a genuinely removed original bond neighbor has a
fixed port and cannot retain degree four. Fullness is not needed here. -/
theorem section15GrowthCut_degree_le_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a n : M.Atom}
    (missing : a ∉ S) (member : n ∈ S) (adjacent : M.BondAdjacent a n) :
    M.degreeIn S n ≤ 3 := by
  have qmem : n ∈ Finset.univ \ (Finset.univ \ S) := by simpa using member
  have amem : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missing⟩
  obtain ⟨p, hp⟩ := M.toy_boundary_newlyFixed_nonempty path acyclic allC
    (Finset.subset_univ _) amem qmem adjacent
  obtain ⟨atAtom, _, fixed⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
  have fixed' : M.portForm S p = .nonemptyEnd .fixed := by simpa using fixed
  have positive : 0 < (M.fixedPortsIn S n).card := Finset.card_pos.mpr
    ⟨p, (M.mem_fixedPortsIn S n p).mpr ⟨atAtom, fixed'⟩⟩
  have valence := M.degreeIn_add_card_fixedPortsIn top bottom S n
  omega

private theorem action_subset {S : Finset M.Atom} {m n : M.Atom}
    (member : n ∈ S) : (M.section15GrowthCutAction m n S).atoms ⊆ S := by
  unfold section15GrowthCutAction
  split
  · rename_i pair
    simpa only [ToyMainAction.atoms, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro member pair.1
  · exact Finset.singleton_subset_iff.mpr member

private theorem action_nonempty (m n : M.Atom) (S : Finset M.Atom) :
    (M.section15GrowthCutAction m n S).atoms.Nonempty := by
  unfold section15GrowthCutAction
  split <;> simp [ToyMainAction.atoms]

private theorem action_unsplit (m n : M.Atom) (S : Finset M.Atom) :
    (M.section15GrowthCutAction m n S).refinement =
      [(M.section15GrowthCutAction m n S).atoms] := by
  unfold section15GrowthCutAction
  split <;> rfl

private theorem action_no_four
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {m n : M.Atom} {S : Finset M.Atom}
    (different : n ≠ m) (degree : M.degreeIn S n ≤ 3) :
    ¬ M.PieceIsFour S (M.section15GrowthCutAction m n S).atoms := by
  unfold section15GrowthCutAction
  split
  · intro shape
    have card := M.card_eq_one_of_pieceIsFour shape
    simp only [ToyMainAction.atoms, Finset.card_pair different] at card
    omega
  · rintro ⟨q, equal, four⟩
    have qeq : q = n := (Finset.singleton_injective equal).symm
    subst q
    have degreeEq : M.degreeIn S n = 4 := by
      simpa only [ToyMainAction.atoms,
        M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC)
          (Finset.mem_singleton_self n)] using four
    omega

/-- Every entry is an actual nonempty live cut and none is {4}. Its lost
port is derived from the recorded attaching bond into the removed prefix,
not supplied as a terminal degree or output-shape hypothesis. -/
theorem Section15OneBondGrowth.cutPhase_valid_no_four
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {C B S : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    {m : M.Atom} (outside : m ∉ B) (removed : Disjoint S C)
    (live : B \ C ⊆ S) :
    ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      entry.2.atoms.Nonempty ∧ entry.2.atoms ⊆ entry.1 ∧
        entry.2.refinement = [entry.2.atoms] ∧ ¬ M.PieceIsFour entry.1 entry.2.atoms := by
  induction growth generalizing S with
  | nil => simp [section15GrowthCutPhase]
  | @cons C B rest n fresh bond attached _ _ tail ih =>
      have nB : n ∈ B := tail.subset (Finset.mem_insert_self _ _)
      have nS := live (Finset.mem_sdiff.mpr ⟨nB, fresh⟩)
      have different : n ≠ m := fun equal => outside (equal ▸ nB)
      obtain ⟨a, aC, adjacent⟩ := M.section15BondTo_adjacent orientation attached
      have aMissing : a ∉ S := fun member => Finset.disjoint_left.mp removed member aC
      have degree := M.section15GrowthCut_degree_le_three path acyclic allC top bottom
        aMissing nS adjacent.symm
      let op := M.section15GrowthCutAction m n S
      have nCut : n ∈ op.atoms := by
        dsimp [op, section15GrowthCutAction]
        split <;> simp [ToyMainAction.atoms]
      have nextRemoved : Disjoint (S \ op.atoms) (insert n C) := by
        apply Finset.disjoint_left.mpr
        intro q qS qC
        obtain ⟨inside, notCut⟩ := Finset.mem_sdiff.mp qS
        rcases Finset.mem_insert.mp qC with rfl | member
        · exact notCut nCut
        · exact Finset.disjoint_left.mp removed inside member
      have nextLive : B \ insert n C ⊆ S \ op.atoms := by
        intro q hq
        obtain ⟨qB, qNot⟩ := Finset.mem_sdiff.mp hq
        have qC : q ∉ C := fun member => qNot (Finset.mem_insert_of_mem member)
        have qn : q ≠ n := fun equal => qNot (equal ▸ Finset.mem_insert_self n C)
        have qm : q ≠ m := fun equal => outside (equal ▸ qB)
        refine Finset.mem_sdiff.mpr ⟨live (Finset.mem_sdiff.mpr ⟨qB, qC⟩), ?_⟩
        dsimp [op, section15GrowthCutAction]
        split <;> simp [ToyMainAction.atoms, qn, qm]
      intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨action_nonempty m n S, action_subset nS, action_unsplit m n S,
          action_no_four path allC different degree⟩
      · exact ih outside nextRemoved nextLive entry later

end
end Boltzmann.Molecule.RawIncidence
