module

public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# The actual zero-order leading molecule has exactly one physical line

The original T component clause and rho=0 force the zero-atom molecule to
have one particle line. It is the unique root, so the non-root integration
carrier is empty. The original edge/atom/line identity also gives one edge
and one maximal ov-segment. These are the literal carriers needed to prove
the physical free input term in (14.6), not an added empty-tree convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (exactT : MoleculeData.ExactIsTRepresentative parameters M)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (atoms : M.data.incidence.atomCount = 0)

include exactT rhoZero atoms

/-- Original connectedness and rho zero give one particle at order zero. -/
theorem section14_zeroOrder_line_count : M.data.incidence.lineCount = 1 := by
  have count := section14_tree_particle_count M (M.section14RootLine exactT.2.2.2.1)
    (section14_exact_T_connected exactT) rhoZero
  simpa only [atoms, zero_add] using count

/-- The physical non-root integration index is actually empty at order zero. -/
theorem section14_zeroOrder_nonroot_empty : IsEmpty (NonrootLine M.data.layers) := by
  have lines := section14_zeroOrder_line_count exactT rhoZero atoms
  letI : Subsingleton M.data.incidence.Line :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using lines.le)
  refine ⟨fun line => line.property ?_⟩
  have same : line.val = M.section14RootLine exactT.2.2.2.1 := Subsingleton.elim _ _
  rw [same]
  exact M.section14RootLine_isRoot exactT.2.2.2.1

/-- The sole original edge is derived from the full path/valence certificate. -/
theorem section14_zeroOrder_edge_card : Fintype.card M.data.incidence.Edge = 1 := by
  have count := M.data.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
  simpa only [Identity.card, atoms, section14_zeroOrder_line_count exactT rhoZero atoms,
    mul_zero, zero_add] using count

/-- There is exactly one literal maximal ov-segment, as required by the
original topological-reduction certificate for the physical free term. -/
theorem section14_zeroOrder_segment_unique : Nonempty (Unique M.data.incidence.MaximalOvSegment) := by
  letI : Unique M.data.incidence.Edge := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (section14_zeroOrder_edge_card exactT rhoZero atoms))
  have member (segment : M.data.incidence.MaximalOvSegment) (edge : M.data.incidence.Edge) :
      edge ∈ segment.val := by
    obtain ⟨other, inside⟩ := segment.nonempty
    exact Subsingleton.elim other edge ▸ inside
  refine ⟨{ default := M.data.incidence.maximalOvSegmentOf default, uniq := ?_ }⟩
  intro segment
  apply Subtype.ext
  apply Finset.ext
  intro edge
  exact iff_of_true (member segment edge) (member _ edge)

end
end Boltzmann.Molecule
