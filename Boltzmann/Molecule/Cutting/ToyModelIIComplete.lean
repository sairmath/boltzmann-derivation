module

public import Boltzmann.Molecule.Cutting.ToyModelIIOutputs
public import Boltzmann.Molecule.Cutting.ToyModelIIUpper
public import Boltzmann.Molecule.Cutting.ToyMainTermination

/-!
# Proposition 11.19: the complete two-phase toy Model II algorithm

The lower tree is first cut as free and processed by actual DOWN on its
realized incidence carrier. The original remaining upper tree is then
processed by actual 3COMPUP. All phase states, atom maps and operation order
remain explicit in the resulting chronological record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- **Proposition 11.19 and equation (11.9).** The actual lower-DOWN then
upper-3COMPUP execution has elementary nonempty outputs, exactly one `{4}`,
at least `#comp(X)/10` actual `{33}` outputs, and cuts every original atom
exactly once. All lower predicates refer to the actual free-piece state. -/
theorem toy_proposition1119 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c) :
    ∃ (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
      (lowerFin : (M.toyFreePiece D).toyReverse.UpState)
      (upper : List (ToyThreeCompState M × Finset M.Atom)),
      (M.toyFreePiece D).ToyDownRun (M.toyFreePiece D).toyReverse.initialUpState lower lowerFin ∧
      lowerFin.remaining = ∅ ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial U) upper (M.toyThreeCompInitial ∅) ∧
      (∀ entry ∈ M.toyModelIIOutputs D lower upper,
        (M.toyModelIIOutputAtoms D entry).Nonempty → M.toyModelIIOutputElementary D entry) ∧
      ((M.toyModelIIOutputs D lower upper).filter fun entry => M.toyModelIIOutputFour D entry).length = 1 ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((M.toyModelIIOutputs D lower upper).filter fun entry =>
          M.toyModelIIOutputThirtyThree D entry).length : ℚ) ∧
      ∀ atom : M.Atom, ((M.toyModelIIOutputs D lower upper).filter fun entry =>
        atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  classical
  have hcross : (M.toyCrossBonds orientation U D).Nonempty := by
    have hc := M.toy_cross_card_eq_X_card orientation U D hmodel.2.1
    have hx := hmodel.2.2.1
    apply Finset.card_pos.mp
    omega
  have hconn := M.toy_isOvConnected_of_bond_preconnected hpath hmodel.1.cMolecule
    (hmodel.1.preconnected hcross)
  obtain ⟨hnoTop, hforest, hdegree, hcomponents, _, hpotential⟩ :=
    toyModelII_upper_initial hpath hacyclic htop hbottom hmodel
  obtain ⟨upper, hupper, hupperElem, hupperFour, hupperGain⟩ :=
    M.toyThreeComp_complete_exists hpath hacyclic hmodel.1.cMolecule htop hbottom
      hmodel.1.noTwoOvSegments hconn U hnoTop hforest hdegree hcomponents
  obtain ⟨lower, lowerFin, hlower, hlowerFin, hlowerShape, hlowerFour, hlower33, hlowerAtoms⟩ :=
    M.toyModelII_lower_down_exists hpath hacyclic htop hbottom hmodel.1
  have hfour : ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputFour D entry).length =
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsFour lower +
        M.toyUpCount M.PieceIsFour (upper.map fun e => (e.1.up, e.2)) := by
    simp [toyModelIIOutputs, toyModelIIOutputFour, toyUpCount, List.filter_map, Function.comp_def]
    apply congrArg₂ Nat.add <;> apply congrArg List.length <;> apply List.filter_congr <;>
      intro entry _ <;> exact decide_eq_decide.mpr Iff.rfl
  have h33 : ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      M.toyModelIIOutputThirtyThree D entry).length =
      (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsThirtyThree lower +
        M.toyUpCount M.PieceIsThirtyThree (upper.map fun e => (e.1.up, e.2)) := by
    simp [toyModelIIOutputs, toyModelIIOutputThirtyThree, toyUpCount, List.filter_map, Function.comp_def]
    apply congrArg₂ Nat.add <;> apply congrArg List.length <;> apply List.filter_congr <;>
      intro entry _ <;> exact decide_eq_decide.mpr Iff.rfl
  refine ⟨lower, lowerFin, upper, hlower, hlowerFin, hupper, ?_, ?_, ?_, ?_⟩
  · intro entry he hne
    rcases List.mem_append.mp he with he | he
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
      have hold : old.2.Nonempty := Finset.Nonempty.of_image hne
      rcases hlowerShape old ho hold with h3 | h4
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsThree h3
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsFour h4
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
      exact hupperElem old ho hne
  · rw [hfour, hlowerFour, hupperFour, Nat.add_zero]
  · rw [h33, hlower33, Nat.zero_add]
    exact hpotential.trans hupperGain
  · intro atom
    have hupperAtom := hupper.atom_count_complete M atom
    have hLower : (lower.filter fun entry =>
        atom ∈ M.toyModelIIOutputAtoms D (.inl entry)).length = if atom ∈ D then 1 else 0 := by
      by_cases hd : atom ∈ D
      · rw [if_pos hd]
        have hh := hlowerAtoms ⟨atom, hd⟩
        have heq : (lower.filter fun entry =>
            atom ∈ M.toyModelIIOutputAtoms D (.inl entry)).length =
            (M.toyFreePiece D).toyReverse.toyUpCount
              (fun _ cut => (M.toyFreeAtomEquiv D).symm ⟨atom, hd⟩ ∈ cut) lower := by
          unfold toyUpCount
          congr 1
          apply List.filter_congr
          intro entry _
          have hm := M.toyModelIIOutput_lower_mem D entry ⟨atom, hd⟩
          by_cases hc : (M.toyFreeAtomEquiv D).symm ⟨atom, hd⟩ ∈ entry.2 <;> simp [hm, hc]
        exact heq.trans hh
      · rw [if_neg hd]
        have hempty : lower.filter (fun entry =>
            atom ∈ M.toyModelIIOutputAtoms D (.inl entry)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro entry _ h
          exact hd (M.toyModelIIOutput_lower_subset D entry (of_decide_eq_true h))
        rw [hempty, List.length_nil]
    have hsplit : ((M.toyModelIIOutputs D lower upper).filter fun entry =>
        atom ∈ M.toyModelIIOutputAtoms D entry).length =
        (lower.filter fun entry => atom ∈ M.toyModelIIOutputAtoms D (.inl entry)).length +
          M.toyUpCount (fun _ cut => atom ∈ cut) (upper.map fun e => (e.1.up, e.2)) := by
      simp [toyModelIIOutputs, toyModelIIOutputAtoms, toyUpCount, List.filter_map, Function.comp_def]
      apply congrArg List.length
      apply List.filter_congr
      intro entry _
      exact decide_eq_decide.mpr Iff.rfl
    rw [hsplit, hLower, hupperAtom]
    have hcover : atom ∈ U ∪ D := hmodel.1.cover.symm ▸ Finset.mem_univ atom
    rcases Finset.mem_union.mp hcover with hu | hd
    · have hd : atom ∉ D := fun hd => Finset.disjoint_left.mp hmodel.1.disjoint hu hd
      simp only [hu, hd, if_true, if_false, Nat.zero_add]
    · have hu : atom ∉ U := fun hu => Finset.disjoint_left.mp hmodel.1.disjoint hu hd
      simp only [hu, hd, if_true, if_false, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
