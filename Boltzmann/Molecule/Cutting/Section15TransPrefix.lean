module

public import Boltzmann.Molecule.Cutting.Section15TransDn
public import Boltzmann.Molecule.Cutting.ToyDownTransport
public import Boltzmann.Molecule.Section15Transversal

/-!
# Source-set specialization and the dual central TRANSUP loop

Locked source: arXiv:2408.07818v3, Definition 15.5, printed page 182.
The partner sets below are the actual fixed `X_0^+(A)` and `X_0^-(A)`.
The dual is implemented by the existing incidence reversal, which retains
all atom, bond, port and particle-line identities. In the all-C setting its
degrees are proved to be the original degrees.

These are the central prefixes (steps 1--3), not the complete algorithms:
the terminal UP/DOWN sweeps, physical degree invariants, elementary output
proofs and Proposition 15.6 counts are still required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- TRANSDN steps with the exact source upper two-connection set. -/
abbrev Section15TransDnPrefixStep (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.Section15TransDnStep A (M.section15XPlusZero orientation A)

/-- Recorded TRANSDN prefix with the partner set fixed before any cut. -/
abbrev Section15TransDnPrefixRun (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.Section15TransDnRun A (M.section15XPlusZero orientation A)

/-- TRANSUP is the opposite-direction loop with the original lower set. -/
abbrev Section15TransUpPrefixStep (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.toyReverse.Section15TransDnStep A (M.section15XMinusZero orientation A)

/-- The literal dual recorded prefix, still on original atom identities. -/
abbrev Section15TransUpPrefixRun (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.toyReverse.Section15TransDnRun A (M.section15XMinusZero orientation A)

/-- The upper partner set has no atom in the original transversal base. -/
theorem section15TransDn_partner_disjoint (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Disjoint A (M.section15XPlusZero orientation A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hn hq
  exact (Finset.mem_filter.mp hq).2.1 hn

/-- The lower partner set has no atom in the original transversal base. -/
theorem section15TransUp_partner_disjoint (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Disjoint A (M.section15XMinusZero orientation A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hn hq
  exact (Finset.mem_filter.mp hq).2.1 hn

/-- Reversal turns the ancestor focus into the actual descendant focus. -/
theorem section15TransUp_focus (M : RawIncidence) (S : Finset M.Atom)
    (n a : M.Atom) :
    a ∈ M.toyReverse.section15AncestorsIn S n ↔
      a ∈ S ∧ (a = n ∨ M.Precedes a n) := by
  rw [mem_section15AncestorsIn, M.toyReverse_precedes]

/-- At a degree-valid original state, the actual dual prefix has a legal step. -/
theorem section15TransUpPrefix_progress (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (A : Finset M.Atom)
    (st : M.toyReverse.Section15TransState)
    (nonempty : (A ∩ st.remaining).Nonempty)
    (degrees : ∀ a ∈ A ∩ st.remaining,
      2 ≤ M.degreeIn st.remaining a ∧ M.degreeIn st.remaining a ≤ 4) :
    ∃ C st', M.Section15TransUpPrefixStep orientation A st C st' := by
  apply M.toyReverse.section15TransDn_progress (M.toyReverse_parentAcyclic acyclic)
    A (M.section15XMinusZero orientation A) st nonempty
  intro a ha
  simpa only [M.toyReverse_degreeIn allC] using degrees a ha

/-- The dual run has the same bound in terms of the original atom count. -/
theorem section15TransUpPrefix_initial_length_le (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransUpPrefixRun orientation A
      M.toyReverse.section15InitialTransState steps fin) :
    steps.length ≤ 2 * M.atomCount + 1 :=
  M.toyReverse.section15TransDn_initial_length_le run

end Boltzmann.Molecule.RawIncidence
