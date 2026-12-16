module

public import Boltzmann.Molecule.Section14RootBoundaryConvention
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# The actual one-fixed-root prefactor in (14.2)

The sole fixed edge removes exactly one coordinate from E_*. The original
edge/atom/line identity and the unique root then identify the exponent in
(7.6) with the non-root particle exponent in (3.11). This applies to the
paper's actual root-boundary construction, without a tree, regularity or
positive-diameter assumption. It is the scalar part of the physical
leading and subleading integral identification used in Proposition 6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical

noncomputable section

/-- With exactly the root top fixed, the two literal integer exponents
agree. Cardinalities are computed from the original edge and line sets. -/
theorem section14_fixed_root_epsilonExponent
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (fixedRoot : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (M.wellFormed.lineEndWellFormed.topEndOf
          (M.section14RootLine uniqueRoot)).val) (d : ℕ) :
    definition73AssociatedEpsilonExponent d M.data.incidence =
      associatedIntegralEpsilonExponent d M.data := by
  have fixed : M.data.incidence.fixedEndEdges =
      {(M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val} := by
    ext edge
    simp only [RawIncidence.mem_fixedEndEdges, Finset.mem_singleton]
    exact fixedRoot edge
  have roots : M.data.layers.rootLines = {M.section14RootLine uniqueRoot} := by
    ext line
    rw [LayerData.mem_rootLines, Finset.mem_singleton]
    constructor
    · exact (Classical.choose_spec uniqueRoot.1).2 line
    · rintro rfl
      exact M.section14RootLine_isRoot uniqueRoot
  have rootCount : M.data.layers.rootLineNumber = 1 := by
    simp only [LayerData.rootLineNumber, roots, Finset.card_singleton]
  have edgePartition : M.data.incidence.starEdges.card + 1 =
      Fintype.card M.data.incidence.Edge := by
    calc
      M.data.incidence.starEdges.card + 1 =
          M.data.incidence.starEdges.card + M.data.incidence.fixedEndEdges.card := by
            rw [fixed, Finset.card_singleton]
      _ = _ := by
        rw [← Finset.card_union_of_disjoint
          (disjoint_starEdges_fixedEndEdges M.data.incidence),
          starEdges_union_fixedEndEdges, RawIncidence.edgeFinset, Finset.card_univ]
  have edgePartitionZ : (M.data.incidence.starEdges.card : ℤ) + 1 =
      (Fintype.card M.data.incidence.Edge : ℤ) := by exact_mod_cast edgePartition
  have linePartition := M.data.layers.rootLineNumber_add_nonrootLineNumber
  rw [rootCount] at linePartition
  have linePartitionZ : 1 + (M.data.layers.nonrootLineNumber : ℤ) =
      (M.data.incidence.particleLineNumber : ℤ) := by exact_mod_cast linePartition
  have edgeCount := definition73_edge_sub_two_atoms_eq_particleLines M.data M.wellFormed
  have exponentCount : (M.data.incidence.starEdges.card : ℤ) -
      2 * (M.data.incidence.atomNumber : ℤ) = (M.data.layers.nonrootLineNumber : ℤ) := by
    omega
  simp only [definition73AssociatedEpsilonExponent, associatedIntegralEpsilonExponent,
    exponentCount, Nat.cast_mul]
  ring

/-- Applying the paper's existing root marking gives exactly the scalar
prefactor of its original physical associated integral, for every epsilon. -/
theorem section14RootBoundary_epsilonFactor
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence epsilon =
      associatedIntegralEpsilonFactor d M.data epsilon := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  have fixedRoot : ∀ edge : B.data.incidence.Edge,
      B.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (B.wellFormed.lineEndWellFormed.topEndOf
          (B.section14RootLine uniqueRoot)).val := by
    intro edge
    rw [M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom]
    have top := M.section14RootBoundary_root_top uniqueRoot connected hasAtom
    exact congrArg (fun e => edge = e) top.symm |>.to_iff
  have exponent := B.section14_fixed_root_epsilonExponent uniqueRoot fixedRoot d
  unfold definition73AssociatedEpsilonFactor associatedIntegralEpsilonFactor
  rw [exponent]
  rfl

end
end Boltzmann.Molecule.LabeledMolecule
