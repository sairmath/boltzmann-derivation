module

public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.HardSphere.TruncatedDynamics

/-!
# Section 15 DOWN exports: two ways a leaf is not a `{33B}` molecule

Locked arXiv:2408.07818v3: Definition 8.11(4)–(5) (printed p. 71: the `{33}`
and `{44}` shapes, and the `{33A}`/`{33B}` split); Proposition 15.1 and its
cases (printed pp. 177–186).

The no-`{33B}` twins of the Section 15 branch producers
(`Section15ExportDownNoB*`) read, on every leaf of the native cut tree, the
conjunct `¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ`.
Besides the shape exclusions the branches already prove, two kinds of
leaves need a separate argument:

* `section15ExportNoB_of_isEmpty`: a molecule without molecule components
  (a retained residual) has no `{33B}` piece, since a `{33}` piece carries a
  bond port, whose edge has a component;
* `section15ExportNoB_of_fortyFour`: a `{44}` piece is not a `{33B}` piece,
  since its atoms have degree four, not three.

Nonclaims: no tree, inventory, classification or gain is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- **A molecule without molecule components has no `{33B}` piece**: a `{33}`
piece carries a bond port, and the edge of that port has a component. -/
theorem section15ExportNoB_of_isEmpty {M : RawIncidence} (empty : IsEmpty M.MoleculeComponent)
    {S A : Finset M.Atom} : ¬ M.PieceIsThirtyThreeB S A := by
  rintro ⟨⟨-, -, -, -, ⟨port, -⟩, -⟩, -⟩
  exact empty.false (M.moleculeComponentOfEdge (M.portEdge port))

/-- **A `{44}` piece is not a `{33B}` piece**: both shapes list the same atom
set, whose atoms have degree four in the first and three in the second. -/
theorem section15ExportNoB_of_fortyFour {M : RawIncidence} {S A : Finset M.Atom}
    (four : M.PieceIsFortyFour S A) : ¬ M.PieceIsThirtyThreeB S A := by
  rintro ⟨⟨atom, other, -, carrierB, -, degreeB, -⟩, -⟩
  obtain ⟨first, second, -, carrier, -, degreeFirst, degreeSecond⟩ := four
  have member : atom ∈ A := by
    rw [carrierB]
    exact Finset.mem_insert_self atom _
  rw [carrier] at member
  rcases Finset.mem_insert.mp member with same | other
  · rw [same, degreeFirst] at degreeB
    omega
  · rw [Finset.mem_singleton.mp other, degreeSecond] at degreeB
    omega

end Boltzmann.Molecule.RawIncidence
