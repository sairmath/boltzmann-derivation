module

public import Boltzmann.Molecule.Section14OriginalTreeCoordinates
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Proposition 14.3: the original tree normalization cancels every radius factor

The paper's one-fixed-root boundary has one fixed edge. Original tree
particle count and actual edge decomposition give exactly 3n star edges.
Consequently the original Definition 7.3 exponent is -n(d-1), and its
factor cancels one native radius power per original atom. No normalized
source or desired scalar identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical
open scoped ENNReal

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

include rhoZero

private theorem originalTree_star_count :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.starEdges.card =
      3 * M.data.incidence.atomCount := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let rootTop : B.data.incidence.Edge := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1
  have fixedSet : B.data.incidence.fixedEndEdges = {rootTop} := by
    apply Finset.ext
    intro edge
    rw [B.data.incidence.mem_fixedEndEdges, Finset.mem_singleton]
    exact M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge
  have fixedCount : B.data.incidence.fixedEndEdges.card = 1 := by
    rw [fixedSet, Finset.card_singleton]
  have partition : B.data.incidence.starEdges.card + B.data.incidence.fixedEndEdges.card =
      B.data.incidence.edgeCount := by
    rw [← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges B.data.incidence),
      starEdges_union_fixedEndEdges, B.data.incidence.card_edgeFinset]
  have edges := RawIncidence.edgeCount_eq_lineCount_add_two_mul_atomCount
    B.wellFormed.linePathWellFormed B.section14CanonicalPresentations
  have lines := section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero
  change M.data.incidence.edgeCount = M.data.incidence.lineCount + 2 * M.data.incidence.atomCount at edges
  change B.data.incidence.starEdges.card + B.data.incidence.fixedEndEdges.card = M.data.incidence.edgeCount at partition
  rw [fixedCount, edges, lines] at partition
  change B.data.incidence.starEdges.card = 3 * M.data.incidence.atomCount
  omega

/-- The literal original exponent is one inverse radius factor per atom. -/
theorem section14OriginalTree_epsilonExponent (d : ℕ) :
    definition73AssociatedEpsilonExponent d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence =
      -((M.data.incidence.atomCount * (d - 1) : ℕ) : ℤ) := by
  rw [definition73AssociatedEpsilonExponent,
    originalTree_star_count M uniqueRoot connected hasAtom rhoZero,
    RawIncidence.atomNumber_eq_atomCount]
  change -((d - 1 : ℕ) : ℤ) *
    (((3 * M.data.incidence.atomCount : ℕ) : ℤ) - 2 * (M.data.incidence.atomCount : ℤ)) = _
  push_cast
  ring

/-- The original associated prefactor cancels the product of native
surface radius factors, retaining the original integer exponent. -/
theorem section14OriginalTree_epsilonFactor_cancel (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence epsilon *
        (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount = 1 := by
  rw [definition73AssociatedEpsilonFactor,
    M.section14OriginalTree_epsilonExponent uniqueRoot connected hasAtom rhoZero d,
    zpow_neg, zpow_natCast, ← pow_mul]
  rw [Nat.mul_comm (d - 1) M.data.incidence.atomCount]
  exact inv_mul_cancel₀ (pow_ne_zero _ nonzero)

/-- The same cancellation in the nonnegative integral normalization,
without changing the native surface measure or introducing a probability. -/
theorem section14OriginalTree_ofReal_epsilonFactor_cancel (d : ℕ) {epsilon : ℝ}
    (positiveEpsilon : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount = 1 := by
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by
    unfold definition73AssociatedEpsilonFactor
    positivity), M.section14OriginalTree_epsilonFactor_cancel uniqueRoot connected hasAtom rhoZero d
      positiveEpsilon.ne', ENNReal.ofReal_one]

end

end Boltzmann.Molecule.LabeledMolecule
