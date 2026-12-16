module

public import Boltzmann.Molecule.Cutting.ToyThreeCompTerminal
public import Boltzmann.Molecule.Cutting.ToyGoodnessModelIIAll

/-!
# Model II for every supplied empty-survivor execution

A complete upper execution may stop after its last actual cut, before the
empty administrative finish steps. The existing normalization appends at
most two empty cuts. Applying the canonical-terminal theorem and removing
only those empty observations proves the result for the original supplied
list. Lower DOWN still precedes upper 3COMPUP on their distinct actual
carriers; no replacement execution or additional source premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The upper 3COMPUP conclusion holds for every supplied legal trace
whose surviving atom set is empty, in any reachable terminal phase.
All conclusions concern its original chronological entries. -/
theorem ToyThreeCompRun.complete_spec_of_remaining_empty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} {fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin)
    (hfin : fin.up.remaining = ∅)
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      M.toyComponentPotential S ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨suffix, _, hempty, _, hextended⟩ := hrun.append_empty_terminal hfin
  obtain ⟨helementary, hfour, hgain⟩ := hextended.complete_spec M hpath hacyclic
    hC htop hbottom h104 hconn hnoTop hforest hdegree hcomponents
  have hfourCount := M.toyThreeComp_count_append_empty M.PieceIsFour
    (fun S h => by
      have hc := M.card_eq_one_of_pieceIsFour (S := S) h
      simp only [Finset.card_empty] at hc
      omega) steps suffix hempty
  have hthreeCount := M.toyThreeComp_count_append_empty M.PieceIsThirtyThree
    (fun S h => by
      have hc := M.card_eq_two_of_pieceIsThirtyThree (S := S) h
      simp only [Finset.card_empty] at hc
      omega) steps suffix hempty
  rw [hfourCount] at hfour
  rw [hthreeCount] at hgain
  exact ⟨fun entry he => helementary entry (List.mem_append_left suffix he), hfour, hgain⟩

/-- Any supplied complete lower and upper traces cut every original atom
exactly once, including when the upper trace ends before its empty finish
steps. This follows pointwise from the actual remaining-set equations. -/
theorem toyModelIIOutputs_each_atom_once_of_remaining_empty (M : RawIncidence)
    {U D : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hdisjoint : Disjoint U D)
    {lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {lowerFin : (M.toyFreePiece D).toyReverse.UpState}
    {upper : List (ToyThreeCompState M × Finset M.Atom)} {upperFin : ToyThreeCompState M}
    (hlower : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin)
    (hlowerFin : lowerFin.remaining = ∅)
    (hupper : M.ToyThreeCompRun (M.toyThreeCompInitial U) upper upperFin)
    (hupperFin : upperFin.up.remaining = ∅) (atom : M.Atom) :
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  have hupperCount : M.toyUpCount (fun _ cut => atom ∈ cut)
      (upper.map fun e => (e.1.up, e.2)) = if atom ∈ U then 1 else 0 := by
    have h := hupper.atom_count M (Finset.empty_subset _) atom
    by_cases hu : atom ∈ U <;>
      simpa only [hupperFin, Finset.notMem_empty, ite_false, Nat.add_zero,
        toyThreeCompInitial, hu, ite_true] using h
  rw [M.toyModelIIOutputs_atom_count_split,
    M.toyModelII_lower_output_atom_count D hlower hlowerFin, hupperCount]
  have hmem : atom ∈ U ∪ D := hcover.symm ▸ Finset.mem_univ atom
  rcases Finset.mem_union.mp hmem with hu | hd
  · have hd : atom ∉ D := fun hd => Finset.disjoint_left.mp hdisjoint hu hd
    simp only [hu, hd, ite_true, ite_false, Nat.zero_add]
  · have hu : atom ∉ U := fun hu => Finset.disjoint_left.mp hdisjoint hu hd
    simp only [hu, hd, ite_true, ite_false, Nat.add_zero]

/-- **Proposition 11.19 and equation (11.9), every empty-survivor run.**
Both actual phase traces are supplied by the caller. The literal ordered
output list is elementary, has one Four, gains at least `#comp(X)/10`
ThirtyThree pieces, and cuts each original atom exactly once. The source
model still explicitly contains NoTwoOvSegments. -/
theorem toy_proposition1119_of_remaining_empty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c)
    {lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {lowerFin : (M.toyFreePiece D).toyReverse.UpState}
    {upper : List (ToyThreeCompState M × Finset M.Atom)} {upperFin : ToyThreeCompState M}
    (hlower : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin)
    (hlowerFin : lowerFin.remaining = ∅)
    (hupper : M.ToyThreeCompRun (M.toyThreeCompInitial U) upper upperFin)
    (hupperFin : upperFin.up.remaining = ∅) :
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
    hupper.complete_spec_of_remaining_empty M hpath hacyclic hmodel.1.cMolecule htop hbottom
      hmodel.1.noTwoOvSegments hconn hupperFin hnoTop hforest hdegree hcomponents
  obtain ⟨hlowerShape, hlowerFour, hlower33, _⟩ :=
    M.toyModelII_lower_down_all hpath hacyclic htop hbottom hmodel.1 hlower hlowerFin
  refine ⟨?_, ?_, ?_, M.toyModelIIOutputs_each_atom_once_of_remaining_empty
    hmodel.1.cover hmodel.1.disjoint hlower hlowerFin hupper hupperFin⟩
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

/-- Equation (11.9) with its literal support-wide good counter, for the
original supplied lower and upper lists and arbitrary empty-survivor
endpoints. The same fixed witnesses serve the whole supplied support. -/
theorem toy_equation1109_good_of_remaining_empty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c)
    {lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {lowerFin : (M.toyFreePiece D).toyReverse.UpState}
    {upper : List (ToyThreeCompState M × Finset M.Atom)} {upperFin : ToyThreeCompState M}
    (hlower : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin)
    (hlowerFin : lowerFin.remaining = ∅)
    (hupper : M.ToyThreeCompRun (M.toyThreeCompInitial U) upper upperFin)
    (hupperFin : upperFin.up.remaining = ∅) :
    (∀ entry ∈ M.toyModelIIOutputs D lower upper,
      (M.toyModelIIOutputAtoms D entry).Nonempty → M.toyModelIIOutputElementary D entry) ∧
    ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputFour D entry).length = 1 ∧
    (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
      (((M.toyModelIIOutputs D lower upper).filter fun entry =>
        M.toyModelIIOutputGoodThirtyThree layers d epsilon support D entry).length : ℚ) ∧
    ∀ atom : M.Atom, ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  obtain ⟨helementary, hfour, hgain, hatoms⟩ :=
    M.toy_proposition1119_of_remaining_empty hpath hacyclic htop hbottom hmodel
      hlower hlowerFin hupper hupperFin
  obtain ⟨_, _, hlower33, _⟩ :=
    M.toyModelII_lower_down_all hpath hacyclic htop hbottom hmodel.1 hlower hlowerFin
  rw [M.toyModelIIOutputs_thirtyThree_count, hlower33, Nat.zero_add] at hgain
  have hupperGood := hupper.good_count_eq (Finset.empty_subset _) hgood
  have hupperLe :=
    M.toyModelIIOutputGoodThirtyThree_upper_le layers d epsilon support D lower upper
  rw [hupperGood] at hupperLe
  refine ⟨helementary, hfour, hgain.trans ?_, hatoms⟩
  exact_mod_cast hupperLe

end Boltzmann.Molecule.RawIncidence
