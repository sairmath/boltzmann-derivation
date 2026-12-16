module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved

/-!
# Exact regular placement multiplicity from the existing root rigidity

Reuse the already proved propagation of a fixed line through its complete
molecule component. Every regular component has a root, so physical equality
of two root-fixed relabelings forces equality of the original permutations.
The existing orbit equivalence then gives the original factorial and the
full permutation numerator, without assuming a constant Penrose term.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped BigOperators
noncomputable section

variable {parameters : Definition57Parameters} {ell s n : ℕ}
  {definition511Class : Definition511F parameters ell s}
  {subset : Definition537PhysicalRegularAdmissibleTailSubset n definition511Class}
  (anchor : Definition537PhysicalRegularTailPlacementAnchor definition511Class subset)

/-- The regular residual placement map is faithful by the existing
complete-component rigidity and the original root in every component. -/
theorem regular_anchor_faithful : anchor.Faithful := by
  intro first second equalFiber
  have classes : definition510Equation517PhysicalRetainedClass (anchor.relabeledRepresentative first) =
      definition510Equation517PhysicalRetainedClass (anchor.relabeledRepresentative second) :=
    congrArg (fun fiber => fiber.1.1.1) equalFiber
  obtain ⟨iso⟩ := (definition510Equation517PhysicalRetainedClass_eq_iff
    (anchor.relabeledRepresentative first) (anchor.relabeledRepresentative second)).mp classes
  have relation (line : anchor.representative.1.data.incidence.Line) :
      second.val (iso.dataIso.incidenceIso.lineEquiv line) = first.val line :=
    anchor.representative.1.labels.injective (iso.label_map line)
  have rootsFixed (line : anchor.representative.1.data.incidence.Line)
      (root : anchor.representative.1.data.layers.IsRootLine line) :
      iso.dataIso.incidenceIso.lineEquiv line = line := by
    have mappedRoot := (iso.dataIso.isRootLine_iff line).mpr root
    have same := relation line
    rw [second.2 _ mappedRoot, first.2 line root] at same
    exact same
  apply Subtype.ext
  apply Equiv.ext
  intro line
  obtain ⟨root, isRoot, component⟩ :=
    anchor.regular.1.1.2.2.2.1 (definition57ExactComponentOfLine anchor.representative.1 line)
  have fixed := fixedLineActionPropagatesAcrossExactComponent anchor.representative.1 iso.dataIso
    root line (rootsFixed root isRoot) component
  exact (relation line).symm.trans (congrArg second.val fixed)

include anchor in
/-- The honest regular residual fiber has the original exact factorial
cardinality without an unproved faithfulness premise. -/
theorem regular_placement_card_eq_factorial :
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) =
      (definition537Definition511FParticleCount definition511Class - s).factorial :=
  anchor.residual_card_eq_definition511Factorial (regular_anchor_faithful anchor)

/-- The complete regular residual sum is its original permutation
numerator; individual terms may vary throughout this orbit. -/
theorem regular_placement_tsum_eq_permutationSum
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ) :
    (∑' placement, term placement) = anchor.permutationSum term :=
  anchor.tsum_eq_permutationSum (regular_anchor_faithful anchor) term

end
end Boltzmann.HardSphere
