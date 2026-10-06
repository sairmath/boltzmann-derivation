module

public import Boltzmann.Molecule.Cutting.ToyGoodnessCarriers
public import Boltzmann.Molecule.Cutting.ToyModelIIComplete

/-!
# Equation (11.9) with the literal goodness count

The original complete lower DOWN and upper 3COMPUP constructors are reused.
Their order and distinct carriers are unchanged. The lower support is read
on the actual free-piece coordinates. All of the quantitative gain comes
from the upper phase, so no additional lower goodness premise is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Each 3COMPUP output lies in its own recorded surviving state. -/
theorem ToyThreeCompRun.entry_subset_current
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) (hf : st.up.focus ⊆ st.up.remaining) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.up.remaining := by
  induction run with
  | nil => simp
  | cons step tail ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact step.atoms_subset hf
      · exact ih (step.focus_subset hf) entry he

/-- Goodness is checked on each individual legal 3COMPUP output before
identifying the two counters. -/
theorem ToyThreeCompRun.good_count_eq
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) (hf : st.up.focus ⊆ st.up.remaining)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support)
        (steps.map fun e => (e.1.up, e.2)) =
      M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) := by
  apply hgood.count_eq
  intro entry he
  obtain ⟨e, hemem, heq⟩ := List.mem_map.mp he
  subst entry
  exact run.entry_subset_current hf e hemem

/-- Proposition 11.19's actual ordered phases satisfy (11.9) with the good
counter, and retain their elementary outputs and unique `{4}`. -/
theorem toy_equation1109_good_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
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
      ((M.toyModelIIOutputs D lower upper).filter fun entry =>
        M.toyModelIIOutputFour D entry).length = 1 ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((M.toyModelIIOutputs D lower upper).filter fun entry =>
          M.toyModelIIOutputGoodThirtyThree layers d epsilon support D entry).length : ℚ) := by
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
  obtain ⟨lower, lowerFin, hlower, hlowerFin, hlowerShape, hlowerFour, _, _⟩ :=
    M.toyModelII_lower_down_exists hpath hacyclic htop hbottom hmodel.1
  refine ⟨lower, lowerFin, upper, hlower, hlowerFin, hupper, ?_, ?_, ?_⟩
  · intro entry he hne
    rcases List.mem_append.mp he with he | he
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
      have hold : old.2.Nonempty := Finset.Nonempty.of_image hne
      rcases hlowerShape old ho hold with h3 | h4
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsThree h3
      · exact (M.toyFreePiece D).pieceIsElementary_of_pieceIsFour h4
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
      exact hupperElem old ho hne
  · have hfour : ((M.toyModelIIOutputs D lower upper).filter fun entry =>
        M.toyModelIIOutputFour D entry).length =
        (M.toyFreePiece D).toyReverse.toyUpCount (M.toyFreePiece D).PieceIsFour lower +
          M.toyUpCount M.PieceIsFour (upper.map fun e => (e.1.up, e.2)) := by
      simp [toyModelIIOutputs, toyModelIIOutputFour, toyUpCount, List.filter_map, Function.comp_def]
      apply congrArg₂ Nat.add <;> apply congrArg List.length <;> apply List.filter_congr <;>
        intro entry _ <;> exact decide_eq_decide.mpr Iff.rfl
    rw [hfour, hlowerFour, hupperFour, Nat.add_zero]
  · have hupperCount := hupper.good_count_eq (Finset.empty_subset _) hgood
    have hle := M.toyModelIIOutputGoodThirtyThree_upper_le layers d epsilon support D lower upper
    rw [hupperCount] at hle
    exact (hpotential.trans hupperGain).trans (by exact_mod_cast hle)

end Boltzmann.Molecule.RawIncidence
