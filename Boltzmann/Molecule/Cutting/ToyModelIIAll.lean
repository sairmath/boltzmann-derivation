module

public import Boltzmann.Molecule.Cutting.ToyModelIIAllDown
public import Boltzmann.Molecule.Cutting.ToyModelIIUpper
public import Boltzmann.Molecule.Cutting.ToyMainTermination
public import Boltzmann.Molecule.Cutting.ToyThreeCompAllIteration

/-!
# Model II accounting for supplied actual phase runs

The existing chronological output carrier keeps lower DOWN before upper
3COMPUP. The lower outputs are interpreted on the realized free-piece
incidence, and the upper outputs on their actual original remaining states.
Counts and original-atom coverage are combined without choosing substitute
executions or inferring pointwise facts from an aggregate identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The actual `{4}` counter is the sum of the two original phase counters. -/
theorem toyModelIIOutputs_four_count (M : RawIncidence) (D : Finset M.Atom)
    (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
    (upper : List (ToyThreeCompState M × Finset M.Atom)) :
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputFour D entry).length =
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsFour lower +
        M.toyUpCount M.PieceIsFour (upper.map fun entry => (entry.1.up, entry.2)) := by
  simp [toyModelIIOutputs, toyModelIIOutputFour, toyUpCount, List.filter_map, Function.comp_def]
  apply congrArg₂ Nat.add <;> apply congrArg List.length <;> apply List.filter_congr <;>
    intro entry _ <;> exact decide_eq_decide.mpr Iff.rfl

/-- The actual `{33}` counter is the sum of the two original phase counters. -/
theorem toyModelIIOutputs_thirtyThree_count (M : RawIncidence) (D : Finset M.Atom)
    (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
    (upper : List (ToyThreeCompState M × Finset M.Atom)) :
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputThirtyThree D entry).length =
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsThirtyThree lower +
        M.toyUpCount M.PieceIsThirtyThree (upper.map fun entry => (entry.1.up, entry.2)) := by
  simp [toyModelIIOutputs, toyModelIIOutputThirtyThree, toyUpCount, List.filter_map, Function.comp_def]
  apply congrArg₂ Nat.add <;> apply congrArg List.length <;> apply List.filter_congr <;>
    intro entry _ <;> exact decide_eq_decide.mpr Iff.rfl

/-- Counting one displayed original atom splits at the actual phase boundary. -/
theorem toyModelIIOutputs_atom_count_split (M : RawIncidence) (D : Finset M.Atom)
    (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
    (upper : List (ToyThreeCompState M × Finset M.Atom)) (atom : M.Atom) :
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length =
      ((M.toyModelIIOutputs D lower []).filter fun entry =>
        atom ∈ M.toyModelIIOutputAtoms D entry).length +
      M.toyUpCount (fun _ cut => atom ∈ cut) (upper.map fun entry => (entry.1.up, entry.2)) := by
  simp [toyModelIIOutputs, toyModelIIOutputAtoms, toyUpCount, List.filter_map, Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro entry _
  exact decide_eq_decide.mpr Iff.rfl

/-- Any supplied complete legal lower and upper traces on the original
partition cut every original atom exactly once in their chronological
typed output list. Only actual run legality and the source partition are
needed for this pointwise assertion. -/
theorem toyModelIIOutputs_each_atom_once (M : RawIncidence)
    {U D : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hdisjoint : Disjoint U D)
    {lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {lowerFin : (M.toyFreePiece D).toyReverse.UpState}
    {upper : List (ToyThreeCompState M × Finset M.Atom)}
    (hlower : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin)
    (hlowerFin : lowerFin.remaining = ∅)
    (hupper : M.ToyThreeCompRun (M.toyThreeCompInitial U) upper (M.toyThreeCompInitial ∅))
    (atom : M.Atom) :
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  rw [M.toyModelIIOutputs_atom_count_split,
    M.toyModelII_lower_output_atom_count D hlower hlowerFin,
    hupper.atom_count_complete M atom]
  have hmem : atom ∈ U ∪ D := hcover.symm ▸ Finset.mem_univ atom
  rcases Finset.mem_union.mp hmem with hu | hd
  · have hd : atom ∉ D := fun hd => Finset.disjoint_left.mp hdisjoint hu hd
    simp only [hu, hd, if_true, if_false, Nat.zero_add]
  · have hu : atom ∉ U := fun hu => Finset.disjoint_left.mp hdisjoint hu hd
    simp only [hu, hd, if_true, if_false, Nat.add_zero]

/-- **Proposition 11.19 and equation (11.9), for every supplied complete
legal execution.** Lower DOWN is evaluated on the actual lower piece cut
as free, and upper 3COMPUP on the actual original remaining U. Their
chronological outputs are elementary, contain exactly one `{4}`, contain
at least `#comp(X)/10` actual `{33}` pieces, and cut each original atom
exactly once. The existing Model-II structure retains NoTwoOvSegments as
an explicit source premise; it is not derived from Proposition 10.4 here. -/
theorem toy_proposition1119_all (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c)
    {lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {lowerFin : (M.toyFreePiece D).toyReverse.UpState}
    {upper : List (ToyThreeCompState M × Finset M.Atom)}
    (hlower : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin)
    (hlowerFin : lowerFin.remaining = ∅)
    (hupper : M.ToyThreeCompRun (M.toyThreeCompInitial U) upper (M.toyThreeCompInitial ∅)) :
    (∀ entry ∈ M.toyModelIIOutputs D lower upper,
      (M.toyModelIIOutputAtoms D entry).Nonempty → M.toyModelIIOutputElementary D entry) ∧
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputFour D entry).length = 1 ∧
    (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
      (((M.toyModelIIOutputs D lower upper).filter fun entry =>
        M.toyModelIIOutputThirtyThree D entry).length : ℚ) ∧
    ∀ atom : M.Atom, ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  have hcross : (M.toyCrossBonds orientation U D).Nonempty := by
    have hc := M.toy_cross_card_eq_X_card orientation U D hmodel.2.1
    have hx := hmodel.2.2.1
    apply Finset.card_pos.mp
    omega
  have hconn := M.toy_isOvConnected_of_bond_preconnected hpath hmodel.1.cMolecule
    (hmodel.1.preconnected hcross)
  obtain ⟨hnoTop, hforest, hdegree, hcomponents, _, hpotential⟩ :=
    toyModelII_upper_initial hpath hacyclic htop hbottom hmodel
  obtain ⟨hupperElem, hupperFour, hupperGain⟩ :=
    hupper.complete_spec M hpath hacyclic hmodel.1.cMolecule htop hbottom
      hmodel.1.noTwoOvSegments hconn hnoTop hforest hdegree hcomponents
  obtain ⟨hlowerShape, hlowerFour, hlower33, _⟩ :=
    M.toyModelII_lower_down_all hpath hacyclic htop hbottom hmodel.1 hlower hlowerFin
  refine ⟨?_, ?_, ?_,
    M.toyModelIIOutputs_each_atom_once hmodel.1.cover hmodel.1.disjoint hlower hlowerFin hupper⟩
  · intro entry hentry hnonempty
    rcases List.mem_append.mp hentry with hlowerEntry | hupperEntry
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hlowerEntry
      have hne : old.2.Nonempty := Finset.Nonempty.of_image hnonempty
      rcases hlowerShape old hold hne with hthree | hfour
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsThree hthree
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsFour hfour
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hupperEntry
      exact hupperElem old hold hnonempty
  · rw [M.toyModelIIOutputs_four_count, hlowerFour, hupperFour, Nat.add_zero]
  · rw [M.toyModelIIOutputs_thirtyThree_count, hlower33, Nat.zero_add]
    exact hpotential.trans hupperGain

end Boltzmann.Molecule.RawIncidence
