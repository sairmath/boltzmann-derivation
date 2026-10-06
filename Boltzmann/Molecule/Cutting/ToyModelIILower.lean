module

public import Boltzmann.Molecule.Cutting.ToyFreePieceGraph
public import Boltzmann.Molecule.Cutting.ToyTwoConnFour
public import Boltzmann.Molecule.Cutting.ToyUpAtomAccounting

/-!
# Model II: DOWN inside the lower piece cut as free

The lower algorithm runs on the actual realized free piece, whose initial
degree equals `pieceDegree univ D`. The original cross bonds are its free
ends; no upper atom belongs to its atom carrier. The existing DOWN theorem
then gives only `{3}` and `{4}` pieces, with exactly one `{4}`. Atom
accounting is pointwise on the original retained identity, not inferred from
an aggregate total.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The existing atom count on a singleton is exactly the existing piece
count of cuts containing that particular atom. -/
theorem toyUpCutAtomCount_singleton (M : RawIncidence) (n : M.Atom)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCutAtomCount {n} (fun _ _ => True) steps =
      M.toyUpCount (fun _ cut => n ∈ cut) steps := by
  induction steps with
  | nil => simp [toyUpCount_nil]
  | cons entry steps ih =>
      rw [M.toyUpCutAtomCount_cons, ite_eq_left trivial, M.toyUpCount_cons]
      by_cases hn : n ∈ entry.2 <;> simp [hn, ih, Nat.add_comm]

/-- A completed actual UP trace cuts each original atom exactly once. -/
theorem ToyUpRun.each_atom_once (M : RawIncidence)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅)
    (n : M.Atom) : M.toyUpCount (fun _ cut => n ∈ cut) steps = 1 := by
  have h := hrun.atom_count_conservation M {n} M.toyUp_initial_invariant
  rw [M.toyUpCutAtomCount_singleton, hfin] at h
  simpa only [initialUpState, Finset.empty_inter, Finset.card_empty, Nat.add_zero,
    Finset.univ_inter, Finset.card_singleton] using h

/-- The exact lower-tree execution in Proposition 11.19. This theorem also
applies to any lower-closed full C-tree cut as free. -/
theorem toyFreePiece_down_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hfull : M.IsFull) {A : Finset M.Atom} (hclosed : M.ToyNoBottom A)
    (htree : (M.bondSimpleGraph A).IsTree) :
    ∃ (steps : List ((M.toyFreePiece A).toyReverse.UpState ×
        Finset (M.toyFreePiece A).Atom)) (fin : (M.toyFreePiece A).toyReverse.UpState),
      (M.toyFreePiece A).ToyDownRun (M.toyFreePiece A).toyReverse.initialUpState steps fin ∧
      fin.remaining = ∅ ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        (M.toyFreePiece A).PieceIsThree entry.1.remaining entry.2 ∨
          (M.toyFreePiece A).PieceIsFour entry.1.remaining entry.2) ∧
      (M.toyFreePiece A).toyReverse.toyUpCount (M.toyFreePiece A).PieceIsFour steps = 1 ∧
      (M.toyFreePiece A).toyReverse.toyUpCount (M.toyFreePiece A).PieceIsThirtyThree steps = 0 ∧
      ∀ a : ↥A, (M.toyFreePiece A).toyReverse.toyUpCount
        (fun _ cut => (M.toyFreeAtomEquiv A).symm a ∈ cut) steps = 1 := by
  let F := M.toyFreePiece A
  have fp : F.LinePathWellFormed := M.toyFreePiece_linePath hpath hC hclosed
  have fa : F.ParentAcyclic := M.toyFreePiece_parentAcyclic hpath hC hacyclic A
  have fc : F.IsCMolecule := M.toyFreePiece_isCMolecule hC A
  have ft : F.AtomsHaveTwoTopPorts := M.toyFreePiece_twoTopPorts htop A
  have fb : F.AtomsHaveTwoBottomPorts := M.toyFreePiece_twoBottomPorts hbottom A
  have f104 : F.NoTwoOvSegments := M.toyFreePiece_noTwoOvSegments hC h104 A
  have ff : F.IsFull := M.toyFreePiece_isFull hfull A
  have fTree : (F.bondSimpleGraph Finset.univ).IsTree := M.toyFreePiece_isTree hpath hC htree
  have fconn := F.toy_isOvConnected_of_bond_preconnected fp fc fTree.connected.preconnected
  have fne : (Finset.univ : Finset F.Atom).Nonempty := by
    obtain ⟨n⟩ := fTree.connected.nonempty
    exact ⟨n.1, Finset.mem_univ _⟩
  have fnoBottom : F.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ _ _
    rw [F.portForm_of_intact (Finset.subset_univ _)]
    exact F.isFull_iff_no_fixedEnd.mp ff _
  have fdeg (n : F.Atom) : F.degreeIn Finset.univ n = 4 :=
    (F.degreeIn_univ_eq_degree fp fa n).trans
      ((F.forall_degree_eq_four_iff_isFull fp fa ft fb).mpr ff n)
  have fnoTwo (n : F.Atom) : F.degreeIn Finset.univ n ≠ 2 := by rw [fdeg]; omega
  have fthree : F.toyInitialThreeAtoms.card ≤ 1 := by
    have he : F.toyInitialThreeAtoms = ∅ := by
      ext n
      simp [toyInitialThreeAtoms, toyDegreeThreeAtoms, fdeg n]
    rw [he, Finset.card_empty]
    omega
  obtain ⟨steps, fin, hrun, hfin⟩ := F.toyDown_exists_complete_run fa
  have hshape := F.toyDown_tree_outputs_three_or_four fp fa fc ft fb f104 fconn fne
    fnoBottom fnoTwo fTree fthree hrun hfin
  have hfour := (F.toyDown_four_count fp fa fc ft fb fconn fne fnoBottom hrun hfin).2.mpr ff
  have hzero := (F.toyDown_countThirtyThree_zero_iff fp fa fc ft fb f104 fconn fne
    fnoBottom fnoTwo hrun hfin).mpr ⟨fTree, fthree⟩
  exact ⟨steps, fin, hrun, hfin, hshape.1, hfour, hzero,
    fun a => hrun.each_atom_once F.toyReverse hfin ((M.toyFreeAtomEquiv A).symm a)⟩

/-- Model II's actual lower phase has no upper identities and has exactly
the source lower free-piece degrees and the proved DOWN output counts. -/
theorem toyModelII_lower_down_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho) :
    ∃ (steps : List ((M.toyFreePiece D).toyReverse.UpState ×
        Finset (M.toyFreePiece D).Atom)) (fin : (M.toyFreePiece D).toyReverse.UpState),
      (M.toyFreePiece D).ToyDownRun (M.toyFreePiece D).toyReverse.initialUpState steps fin ∧
      fin.remaining = ∅ ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        (M.toyFreePiece D).PieceIsThree entry.1.remaining entry.2 ∨
          (M.toyFreePiece D).PieceIsFour entry.1.remaining entry.2) ∧
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsFour steps = 1 ∧
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsThirtyThree steps = 0 ∧
      ∀ d : ↥D, (M.toyFreePiece D).toyReverse.toyUpCount
        (fun _ cut => (M.toyFreeAtomEquiv D).symm d ∈ cut) steps = 1 :=
  M.toyFreePiece_down_exists hpath hacyclic hmodel.cMolecule htop hbottom
    hmodel.noTwoOvSegments hmodel.full hmodel.lower_noBottom hmodel.lowerTree

end Boltzmann.Molecule.RawIncidence
