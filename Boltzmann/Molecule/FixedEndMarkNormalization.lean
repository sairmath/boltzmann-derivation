module

public import Boltzmann.Molecule.FixedEndMarkEndpoints
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Exact associated-integral normalization when free ends are fixed


Locked Definition7.3(4), printed64, and Proposition9.3(3), printed78/83.
Fixing the two selected free ends removes exactly two edges from E_*.
The original full integral therefore retains the inverse factor
epsilon^(-2*(d-1)) relative to the newly fixed-end integral. The exponent
is computed in integers, with no truncated edge-count subtraction.

This proves the exact scalar change on the EXISTING marked raw object.
It does not identify its conditional singular source, supply Fubini or
derive a {44} gain. Original atom/edge identities and empty ends remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedEndMarkNormalization

open Classical

noncomputable section

/-- Marking changes exactly the marked integrated-edge memberships. -/
theorem starEdges_eq_sdiff (M : RawIncidence) (marks : Finset M.Edge) :
    (M.withFixedEndMarks marks).starEdges = M.starEdges \ marks := by
  apply @Finset.ext M.Edge
  intro edge
  refine ((M.withFixedEndMarks marks).mem_starEdges edge).trans ?_
  refine Iff.trans ?_ (Finset.mem_sdiff.symm)
  change ((if edge ∈ marks then EdgeForm.nonemptyEnd EndStatus.fixed else M.edgeForm edge) =
      .bond ∨ (if edge ∈ marks then .nonemptyEnd .fixed else M.edgeForm edge) =
        .nonemptyEnd .free ∨
      (if edge ∈ marks then .nonemptyEnd .fixed else M.edgeForm edge) = .emptyEnd) ↔
    edge ∈ M.starEdges ∧ edge ∉ marks
  by_cases marked : edge ∈ marks
  · simp [marked]
  · simpa only [marked, ite_false, not_false_eq_true, and_true] using
      (M.mem_starEdges edge).symm

/-- Admissible free-end marks remove their exact cardinality, including
the zero-mark case, without erasing any isolated empty edge. -/
theorem starEdges_card_add (M : RawIncidence) (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) :
    (M.withFixedEndMarks marks).starEdges.card + marks.card = M.starEdges.card := by
  rw [starEdges_eq_sdiff]
  apply Finset.card_sdiff_add_card_eq_card
  intro edge member
  exact (M.mem_starEdges edge).mpr (Or.inr (Or.inl (free edge member)))

/-- The fixed-end change in the literal integer exponent from (7.6). -/
theorem associatedExponent_eq (d : ℕ) (M : RawIncidence) (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) :
    definition73AssociatedEpsilonExponent d (M.withFixedEndMarks marks) =
      definition73AssociatedEpsilonExponent d M + ((d - 1 : ℕ) : ℤ) * marks.card := by
  have cardinal : ((M.withFixedEndMarks marks).starEdges.card : ℤ) +
      (marks.card : ℤ) = (M.starEdges.card : ℤ) := by
    exact_mod_cast starEdges_card_add M marks free
  unfold definition73AssociatedEpsilonExponent
  change -((d - 1 : ℕ) : ℤ) *
    (((M.withFixedEndMarks marks).starEdges.card : ℤ) - 2 * (M.atomNumber : ℤ)) = _
  rw [← cardinal]
  ring

/-- Undoing the marking keeps the full inverse normalization, not scalar one. -/
theorem originalFactor_eq (d : ℕ) (M : RawIncidence) (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    {epsilon : ℝ} (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d M epsilon =
      epsilon ^ (-((d - 1 : ℕ) : ℤ) * (marks.card : ℤ)) *
        definition73AssociatedEpsilonFactor d (M.withFixedEndMarks marks) epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [associatedExponent_eq d M marks free, ← zpow_add₀ nonzero]
  congr 1
  ring

/-- The paper's two DISTINCT free ends give exactly epsilon^(-2*(d-1)). -/
theorem twoFreeEnds_originalFactor_eq (d : ℕ) (M : RawIncidence)
    (first last : M.Edge) (different : first ≠ last)
    (firstFree : M.edgeForm first = .nonemptyEnd .free)
    (lastFree : M.edgeForm last = .nonemptyEnd .free)
    {epsilon : ℝ} (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d M epsilon =
      epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2) *
        definition73AssociatedEpsilonFactor d (M.withFixedEndMarks {first, last}) epsilon := by
  have free : ∀ edge ∈ ({first, last} : Finset M.Edge),
      M.edgeForm edge = .nonemptyEnd .free := by
    intro edge member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstFree
    · exact lastFree
  simpa [Finset.card_pair different] using
    originalFactor_eq d M {first, last} free nonzero

end

end Boltzmann.Molecule.FixedEndMarkNormalization
