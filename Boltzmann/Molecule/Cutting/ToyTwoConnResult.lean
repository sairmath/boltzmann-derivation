module

public import Boltzmann.Molecule.Cutting.ToyTwoConnFour
public import Boltzmann.Molecule.Cutting.ToyTwoConnCompleteGain

/-!
# Proposition 11.22 and equation (11.17)

All counts refer to the original two-phase execution. The existence theorem
constructs such an execution; the result for any execution proves its output
shapes, unique degree-four output, and the exact two-to-one lower bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A positive two-layer crossing parameter supplies an actual cross bond. -/
theorem ToyTwoLayerStructure.cross_nonempty_of_pos
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho) (hrho : 0 < rho) :
    (M.toyCrossBonds orientation U D).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le hrho hmodel.crossingLowerBound)

/-- Proposition 11.22, for every actual complete run. Positivity records
the source's large positive parameter; Proposition 10.4 remains an input
through the explicit fields of the toy structure. -/
theorem toy_proposition1122
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelIII orientation U D rho c) (hrho : 0 < rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2) ∧
    M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 1 ∧
    ((M.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
      (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) ∧
    (c / 2) * (M.toyX orientation U D).card ≤
      (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  exact ⟨toyTwoConn_refinement_elementary hpath hacyclic htop hbottom hmodel.1 run,
    toyTwoConn_four_count_eq_one hpath hacyclic htop hbottom hmodel.1
      (hmodel.1.cross_nonempty_of_pos hrho) run hfin,
    by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      run.complete_half_twoConnections_le_thirtyThree hpath hacyclic htop hbottom hmodel.1 hfin,
    run.complete_modelIII_gain hpath hacyclic htop hbottom hmodel hfin⟩

/-- Definition 11.21 admits a complete run satisfying Proposition 11.22;
neither termination nor any numerical output assertion is assumed. -/
theorem toy_proposition1122_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelIII orientation U D rho c) (hrho : 0 < rho) :
    ∃ (steps : List (ToyTwoConnState M × Finset M.Atom)) (fin : ToyTwoConnState M),
      M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin ∧ fin.up.remaining = ∅ ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 1 ∧
      ((M.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) ∧
      (c / 2) * (M.toyX orientation U D).card ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨steps, fin, run, hfin⟩ := M.toyTwoConn_exists_complete_run hacyclic U D
  exact ⟨steps, fin, run, hfin, toy_proposition1122 hpath hacyclic htop hbottom hmodel hrho run hfin⟩

end Boltzmann.Molecule.RawIncidence
