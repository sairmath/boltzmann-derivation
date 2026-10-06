module

public import Boltzmann.Molecule.Cutting.Section15StrongDegeneracy
public import Boltzmann.Molecule.Cutting.Section15WeakDegeneracy

/-!
# Finite original-coordinate tests for strong degeneracy

Source: Definition 12.4 and the first branch in the proof of Proposition
15.1, printed pages 132 and 185 of arXiv:2408.07818v3. Each original bond
retains its identity. We test every ordered pair of original ports at its
parent and child, separately for position and velocity. Redundant and
ineligible port pairs are a harmless refinement of the splitting: there
are at most sixty-four Boolean tests per original atom.

Separate coordinate bits are essential: a negative conjunction alone
would not select ONE support-wide far alternative of (9.47). Actual
first-free-output eligibility is still the existing structural
Section15StrongPairEnds test, not part of a supplied goodness premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A bond, one original port at each endpoint, and the coordinate bit
(true for position, false for velocity). No arbitrary atom-pair square
is used in the test carrier. -/
abbrev Section15StrongTest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :=
  Σ edge : M.BondEdge,
    ({p : M.Port // p ∈ M.portsAtAtom (orientation.parentAtom edge)} ×
      {q : M.Port // q ∈ M.portsAtAtom (orientation.childAtom edge)}) × Bool

/-- Both coordinates use exactly the printed epsilon-to-(1-upsilon)
threshold. The port edges are the original edges, including boundary
bonds that a subsequent actual free cut turns into ends. -/
def section15StrongTestDistance (orientation : M.BondOrientationWellFormed)
    {d : ℕ} (test : M.Section15StrongTest orientation)
    (z : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  if test.2.2 then
    dist (z.1 (M.portEdge test.2.1.1.val)).1 (z.1 (M.portEdge test.2.1.2.val)).1
  else
    dist (z.1 (M.portEdge test.2.1.1.val)).2 (z.1 (M.portEdge test.2.1.2.val)).2

def section15StrongTestHolds (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (test : M.Section15StrongTest orientation)
    (z : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  M.section15StrongTestDistance orientation test z ≤
    Real.rpow epsilon (1 - initialLinkUpsilon d)

theorem section15StrongTest_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.Section15StrongTest orientation) ≤ 64 * Fintype.card M.Atom := by
  have bonds : Fintype.card M.BondEdge ≤ 2 * Fintype.card M.Atom := by
    simpa [section15SideBonds] using
      M.section15SideBonds_card_le orientation top bottom .bottom Finset.univ
  have ports (a : M.Atom) : Fintype.card {p : M.Port // p ∈ M.portsAtAtom a} = 4 := by
    simpa only [Fintype.card_coe] using M.section15_portsAtAtom_card top bottom a
  simp only [Section15StrongTest, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_bool, ports, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- One fixed universal exponential bound, with no dependence on the
number of arbitrary atom pairs and no change of the source constants. -/
theorem section15StrongProfile_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.Section15StrongTest orientation → Bool) ≤
      (2 ^ 64 : ℕ) ^ Fintype.card M.Atom := by
  rw [Fintype.card_fun, Fintype.card_bool, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (M.section15StrongTest_card_le orientation top bottom)

end
end Boltzmann.Molecule.RawIncidence
