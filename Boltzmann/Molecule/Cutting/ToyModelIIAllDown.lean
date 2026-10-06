module

public import Boltzmann.Molecule.Cutting.ToyModelIIOutputs

/-!
# Every complete legal lower DOWN run in Model II

The caller supplies the actual DOWN trace on the realized free lower piece.
The source tree conclusion holds for every such trace, independently of
which legal choices it makes. Counts use the original piece predicates at
their recorded pre-cut states. Original lower atom identities are recovered
through the existing free-piece equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Every complete legal DOWN run on an actual full lower-closed free tree
has only `{3}` and `{4}` outputs, exactly one `{4}`, and no `{33}`. Each
original retained atom is cut exactly once, with its identity unchanged. -/
theorem toyFreePiece_down_all (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hfull : M.IsFull) {A : Finset M.Atom} (hclosed : M.ToyNoBottom A)
    (htree : (M.bondSimpleGraph A).IsTree)
    {steps : List ((M.toyFreePiece A).toyReverse.UpState ×
      Finset (M.toyFreePiece A).Atom)}
    {fin : (M.toyFreePiece A).toyReverse.UpState}
    (hrun : (M.toyFreePiece A).ToyDownRun
      (M.toyFreePiece A).toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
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
  have fTree : (F.bondSimpleGraph Finset.univ).IsTree :=
    M.toyFreePiece_isTree hpath hC htree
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
  have hshape := F.toyDown_tree_outputs_three_or_four fp fa fc ft fb f104 fconn fne
    fnoBottom fnoTwo fTree fthree hrun hfin
  have hfour := (F.toyDown_four_count fp fa fc ft fb fconn fne fnoBottom hrun hfin).2.mpr ff
  have hzero := (F.toyDown_countThirtyThree_zero_iff fp fa fc ft fb f104 fconn fne
    fnoBottom fnoTwo hrun hfin).mpr ⟨fTree, fthree⟩
  exact ⟨hshape.1, hfour, hzero,
    fun a => hrun.each_atom_once F.toyReverse hfin ((M.toyFreeAtomEquiv A).symm a)⟩

/-- Proposition 11.19's lower phase for every supplied complete legal DOWN
trace. Its carrier is the actual free lower piece, including free cross ends. -/
theorem toyModelII_lower_down_all (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {steps : List ((M.toyFreePiece D).toyReverse.UpState ×
      Finset (M.toyFreePiece D).Atom)}
    {fin : (M.toyFreePiece D).toyReverse.UpState}
    (hrun : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      (M.toyFreePiece D).PieceIsThree entry.1.remaining entry.2 ∨
        (M.toyFreePiece D).PieceIsFour entry.1.remaining entry.2) ∧
    (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsFour steps = 1 ∧
    (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsThirtyThree steps = 0 ∧
    ∀ d : ↥D, (M.toyFreePiece D).toyReverse.toyUpCount
      (fun _ cut => (M.toyFreeAtomEquiv D).symm d ∈ cut) steps = 1 :=
  M.toyFreePiece_down_all hpath hacyclic hmodel.cMolecule htop hbottom
    hmodel.noTwoOvSegments hmodel.full hmodel.lower_noBottom hmodel.lowerTree hrun hfin

/-- The actual typed lower output list cuts a given original atom exactly
once if it belongs to D, and never otherwise. This accounting needs only
the supplied legal complete trace, not the Model-II geometric hypotheses. -/
theorem toyModelII_lower_output_atom_count (M : RawIncidence) (D : Finset M.Atom)
    {steps : List ((M.toyFreePiece D).toyReverse.UpState ×
      Finset (M.toyFreePiece D).Atom)}
    {fin : (M.toyFreePiece D).toyReverse.UpState}
    (hrun : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) (atom : M.Atom) :
    ((M.toyModelIIOutputs D steps []).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = if atom ∈ D then 1 else 0 := by
  have hLower : (steps.filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D (.inl entry)).length = if atom ∈ D then 1 else 0 := by
    by_cases hd : atom ∈ D
    · rw [if_pos hd]
      have hh := hrun.each_atom_once (M.toyFreePiece D).toyReverse hfin
        ((M.toyFreeAtomEquiv D).symm ⟨atom, hd⟩)
      have heq : (steps.filter fun entry =>
          atom ∈ M.toyModelIIOutputAtoms D (.inl entry)).length =
          (M.toyFreePiece D).toyReverse.toyUpCount
            (fun _ cut => (M.toyFreeAtomEquiv D).symm ⟨atom, hd⟩ ∈ cut) steps := by
        unfold toyUpCount
        congr 1
        apply List.filter_congr
        intro entry _
        exact decide_eq_decide.mpr (M.toyModelIIOutput_lower_mem D entry ⟨atom, hd⟩)
      exact heq.trans hh
    · rw [if_neg hd]
      have hempty : steps.filter (fun entry =>
          atom ∈ M.toyModelIIOutputAtoms D (.inl entry)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro entry _ h
        exact hd (M.toyModelIIOutput_lower_subset D entry (of_decide_eq_true h))
      rw [hempty, List.length_nil]
  simpa only [toyModelIIOutputs, List.map_nil, List.append_nil, List.filter_map,
    List.length_map, Function.comp_def] using hLower

/-- The existing typed lower-phase output list has elementary nonempty
pieces, one `{4}`, zero `{33}`, and exact pointwise original-atom coverage
for every supplied complete legal DOWN trace in Model II. -/
theorem toyModelII_lower_outputs_all (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {steps : List ((M.toyFreePiece D).toyReverse.UpState ×
      Finset (M.toyFreePiece D).Atom)}
    {fin : (M.toyFreePiece D).toyReverse.UpState}
    (hrun : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
    (∀ entry ∈ M.toyModelIIOutputs D steps [],
      (M.toyModelIIOutputAtoms D entry).Nonempty → M.toyModelIIOutputElementary D entry) ∧
    ((M.toyModelIIOutputs D steps []).filter fun entry =>
      M.toyModelIIOutputFour D entry).length = 1 ∧
    ((M.toyModelIIOutputs D steps []).filter fun entry =>
      M.toyModelIIOutputThirtyThree D entry).length = 0 ∧
    ∀ atom : M.Atom, ((M.toyModelIIOutputs D steps []).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = if atom ∈ D then 1 else 0 := by
  obtain ⟨hshape, hfour, hzero, _⟩ :=
    M.toyModelII_lower_down_all hpath hacyclic htop hbottom hmodel hrun hfin
  refine ⟨?_, ?_, ?_, M.toyModelII_lower_output_atom_count D hrun hfin⟩
  · intro entry hentry hne
    simp only [toyModelIIOutputs, List.map_nil, List.append_nil, List.mem_map] at hentry
    obtain ⟨old, hold, rfl⟩ := hentry
    have hnonempty : old.2.Nonempty := Finset.Nonempty.of_image hne
    rcases hshape old hold hnonempty with hthree | hfour
    · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsThree hthree
    · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsFour hfour
  · convert hfour using 1
    simp only [toyModelIIOutputs, List.map_nil, List.append_nil, List.filter_map,
      List.length_map, toyUpCount, Function.comp_def, toyModelIIOutputFour]
    apply congrArg List.length
    apply List.filter_congr
    intro entry _
    exact decide_eq_decide.mpr Iff.rfl
  · convert hzero using 1
    simp only [toyModelIIOutputs, List.map_nil, List.append_nil, List.filter_map,
      List.length_map, toyUpCount, Function.comp_def, toyModelIIOutputThirtyThree]
    apply congrArg List.length
    apply List.filter_congr
    intro entry _
    exact decide_eq_decide.mpr Iff.rfl

end Boltzmann.Molecule.RawIncidence
