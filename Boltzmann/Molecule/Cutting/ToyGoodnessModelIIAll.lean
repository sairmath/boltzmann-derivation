module

public import Boltzmann.Molecule.Cutting.ToyGoodnessModelII
public import Boltzmann.Molecule.Cutting.ToyModelIIAll

/-!
# Literal good-output gain for every complete Model II execution

The supplied lower DOWN and upper 3COMPUP traces are retained. The existing
pointwise legality-to-goodness theorem identifies the upper count, and the
actual lower phase has no structural 33 output. Their ordered typed output
list therefore satisfies equation (11.9) with the literal good counter.

This applies to any supplied support certificate, including an actual Q
branch obtained by splitting. It does not assume goodness of other branches
or replace either supplied run by an existence witness. The existing model
keeps NoTwoOvSegments explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Proposition 11.19 and equation (11.9) for every supplied complete legal
execution, with the original support-wide good-33 predicate. Elementarity,
the unique Four output, and each original atom exactly once are retained. -/
theorem toy_equation1109_good_all (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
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
        M.toyModelIIOutputGoodThirtyThree layers d epsilon support D entry).length : ℚ) ∧
    ∀ atom : M.Atom, ((M.toyModelIIOutputs D lower upper).filter fun entry =>
      atom ∈ M.toyModelIIOutputAtoms D entry).length = 1 := by
  obtain ⟨helementary, hfour, hgain, hatoms⟩ :=
    M.toy_proposition1119_all hpath hacyclic htop hbottom hmodel hlower hlowerFin hupper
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
