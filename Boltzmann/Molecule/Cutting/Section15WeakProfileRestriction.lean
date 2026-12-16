module

public import Boltzmann.Molecule.Cutting.Section15WeakSplitting

/-!
# Reusing one original weak profile on every selected base

Source: Definition 15.9 and Proposition 15.1. Restriction keeps the literal
original port and bond identities. A profile on all original atoms already
decides the tests on every later selected base; no independent phase
choices or extra adaptive splitting are needed. This is a restriction of
the original test carrier, not a reversal or a new physical realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

def section15WeakTestInclusion (orientation : M.BondOrientationWellFormed)
    {A B : Finset M.Atom} (subset : A ⊆ B) :
    M.Section15WeakTest orientation A → M.Section15WeakTest orientation B
  | .inl pair => .inl ⟨⟨pair.1.val, subset pair.1.property⟩, pair.2⟩
  | .inr bond => .inr ⟨bond.val, (M.mem_bondsWithin orientation B bond.val).mpr
      ⟨subset ((M.mem_bondsWithin orientation A bond.val).mp bond.property).1,
        subset ((M.mem_bondsWithin orientation A bond.val).mp bond.property).2⟩⟩

theorem section15WeakTestHolds_inclusion (orientation : M.BondOrientationWellFormed)
    {A B : Finset M.Atom} (subset : A ⊆ B) (d : ℕ) (epsilon : ℝ)
    (test : M.Section15WeakTest orientation A)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    M.section15WeakTestHolds orientation d epsilon
        (M.section15WeakTestInclusion orientation subset test) z ↔
      M.section15WeakTestHolds orientation d epsilon test z := by
  cases test <;> rfl

/-- All smaller-base decisions are restrictions of the same profile. -/
theorem section15WeakCell_subset_restrict (orientation : M.BondOrientationWellFormed)
    {A B : Finset M.Atom} (subset : A ⊆ B) (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation B → Bool) :
    M.section15WeakCell orientation d epsilon profile ⊆
      M.section15WeakCell orientation d epsilon
        (profile ∘ M.section15WeakTestInclusion orientation subset) := by
  intro z member
  change M.section15WeakProfile orientation d epsilon z = _
  funext test
  have same := congrFun member (M.section15WeakTestInclusion orientation subset test)
  change decide (M.section15WeakTestHolds orientation d epsilon test z) = _
  rw [section15WeakProfile, M.section15WeakTestHolds_inclusion orientation subset] at same
  exact same

/-- Every original bond has its exact time test in the full profile. -/
def section15WeakFullBondTest (orientation : M.BondOrientationWellFormed)
    (edge : M.BondEdge) : M.Section15WeakTest orientation Finset.univ :=
  .inr ⟨edge, (M.mem_bondsWithin orientation Finset.univ edge).mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

theorem section15WeakCell_bond_time (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation Finset.univ → Bool) (edge : M.BondEdge) :
    (profile (M.section15WeakFullBondTest orientation edge) = true →
      ∀ z ∈ M.section15WeakCell orientation d epsilon profile,
        |z.2 (orientation.parentAtom edge) - z.2 (orientation.childAtom edge)| ≤
          initialLinkFarFactor d epsilon) ∧
    (profile (M.section15WeakFullBondTest orientation edge) = false →
      ∀ z ∈ M.section15WeakCell orientation d epsilon profile,
        initialLinkFarFactor d epsilon ≤
          |z.2 (orientation.parentAtom edge) - z.2 (orientation.childAtom edge)|) := by
  constructor
  · intro positive z member
    exact (M.section15WeakCell_test_iff orientation member _).mpr positive
  · intro negative z member
    apply le_of_lt
    apply lt_of_not_ge
    intro near
    have positive := (M.section15WeakCell_test_iff orientation member
      (M.section15WeakFullBondTest orientation edge)).mp near
    rw [negative] at positive
    cases positive

end
end Boltzmann.Molecule.RawIncidence
