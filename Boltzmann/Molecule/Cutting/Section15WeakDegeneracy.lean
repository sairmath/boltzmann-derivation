module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Section15ClosureRankUpper

/-!
# Section 15: literal weak-degeneracy tests and the marked atom set

Source: Definition 12.16, printed page 150, and the preamble to Definition
15.9, printed page 184, of arXiv:2408.07818v3. Tests read the original edge
velocities and atom times. For an all-C molecule, the internal bond tests
are the ov-adjacent pair tests. Parallel bond identities are retained.

Ordered port pairs include redundant tests, but pairs on the same edge are
always false. This harmless refinement gives a uniform exponential branch
bound without enumerating arbitrary atom pairs. The marked set below is
derived from a Boolean profile, not supplied as an arbitrary goodness set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The finite original-coordinate tests used to identify weak degeneracy. -/
abbrev Section15WeakTest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  (Σ a : M.AtomIn A,
    {p : M.Port // p ∈ M.portsAtAtom a.val} ×
      {q : M.Port // q ∈ M.portsAtAtom a.val}) ⊕
    {e : M.BondEdge // e ∈ M.bondsWithin orientation A}

/-- Definition 12.16 on the existing all-edge reader carrier. -/
def section15WeakTestHolds (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (test : M.Section15WeakTest orientation A)
    (z : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  match test with
  | .inl pair =>
      M.portEdge pair.2.1.val ≠ M.portEdge pair.2.2.val ∧
        dist (z.1 (M.portEdge pair.2.1.val)).2
          (z.1 (M.portEdge pair.2.2.val)).2 ≤ initialLinkFarFactor d epsilon
  | .inr bond =>
      |z.2 (orientation.parentAtom bond.val) -
        z.2 (orientation.childAtom bond.val)| ≤ initialLinkFarFactor d epsilon

/-- Atoms involved in one actual test. -/
def section15WeakTestAtoms (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (test : M.Section15WeakTest orientation A) : Finset M.Atom :=
  match test with
  | .inl pair => {pair.1.val}
  | .inr bond => {orientation.parentAtom bond.val, orientation.childAtom bond.val}

theorem section15WeakTestAtoms_subset (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (test : M.Section15WeakTest orientation A) :
    M.section15WeakTestAtoms orientation test ⊆ A := by
  cases test with
  | inl pair => exact Finset.singleton_subset_iff.mpr pair.1.property
  | inr bond =>
    obtain ⟨hp, hc⟩ := (M.mem_bondsWithin orientation A bond.val).mp bond.property
    exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hc⟩

/-- The actual Y1 of a selected weak-degeneracy profile. -/
def section15WeakMarks (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (profile : M.Section15WeakTest orientation A → Bool) :
    Finset M.Atom :=
  (Finset.univ.filter fun test => profile test = true).biUnion
    (M.section15WeakTestAtoms orientation)

theorem mem_section15WeakMarks (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (profile : M.Section15WeakTest orientation A → Bool)
    (a : M.Atom) : a ∈ M.section15WeakMarks orientation profile ↔
      ∃ test, profile test = true ∧ a ∈ M.section15WeakTestAtoms orientation test := by
  simp [section15WeakMarks]

theorem section15WeakMarks_subset (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (profile : M.Section15WeakTest orientation A → Bool) :
    M.section15WeakMarks orientation profile ⊆ A := by
  intro a ha
  obtain ⟨test, _, hat⟩ := (M.mem_section15WeakMarks orientation profile a).mp ha
  exact M.section15WeakTestAtoms_subset orientation test hat

/-- Exactly four original ports at each atom, without a simple-graph quotient. -/
theorem section15_portsAtAtom_card (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (a : M.Atom) :
    (M.portsAtAtom a).card = 4 := by
  rw [(M.topPortsAt_union_bottomPortsAt a).symm,
    Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt a),
    M.card_topPortsAt top a, M.card_bottomPortsAt bottom a]

/-- At most eighteen tests per base atom: sixteen ordered port pairs and
two internal original bonds. Redundant tests do not affect the partition. -/
theorem section15WeakTest_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    Fintype.card (M.Section15WeakTest orientation A) ≤ 18 * A.card := by
  have bonds : (M.bondsWithin orientation A).card ≤ 2 * A.card := by
    apply (Finset.card_le_card (t := M.section15SideBonds orientation .bottom A) ?_).trans
      (M.section15SideBonds_card_le orientation top bottom .bottom A)
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((M.mem_bondsWithin orientation A e).mp he).1⟩
  have ports (a : M.AtomIn A) :
      Fintype.card {p : M.Port // p ∈ M.portsAtAtom a.val} = 4 := by
    simpa only [Fintype.card_coe] using M.section15_portsAtAtom_card top bottom a.val
  simp only [Section15WeakTest, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, ports, Fintype.card_coe] at *
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at *
  omega

/-- A fixed universal exponential bound for the actual profile family. -/
theorem section15WeakProfile_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    Fintype.card (M.Section15WeakTest orientation A → Bool) ≤
      (2 ^ 18 : ℕ) ^ A.card := by
  rw [Fintype.card_fun, Fintype.card_bool, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (M.section15WeakTest_card_le orientation top bottom A)

end
end Boltzmann.Molecule.RawIncidence
