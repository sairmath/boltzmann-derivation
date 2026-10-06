module

public import Boltzmann.HardSphere.ClusterBondGraphComparison
public import Boltzmann.HardSphere.Remark513Equation532FixedCountRawCountReduction

/-!
# The collision bound as the fixed-count finiteness input

The molecule layer bounds the collisions of a labeled molecule by the number
of particle lines times `1 + Gamma`, once Definition 5.7's per-cluster
recollision bound is available.  The fixed-particle-count finiteness theorem
asks for exactly one number: a bound on `collisionAtoms.card`.

This module performs the carrier translation between the two -- the collision
`Finset` of the raw atom carrier against the `Fintype` of the retained
collision subtype.

It does not unblock the finiteness statement.  That was already proved, from
an independent per-cluster route giving `p * (Lambda + Gamma)`; see
`definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma`.
What the bound below contributes is the constant: `Lambda` is replaced by `1`.
No consumer currently needs the sharper constant.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- The collision `Finset` of the raw atom carrier and the retained collision
subtype have the same cardinality.  Plumbing between two carriers, not a fact
about molecules. -/
theorem card_collisionAtoms_eq_card_cAtom (M : RawIncidence) :
    M.collisionAtoms.card = Fintype.card M.CAtom := by
  rw [← M.card_cAtomFinset_eq_collisionAtoms, RawIncidence.cAtomFinset,
    Finset.card_univ]

/-- **The collision count under Definition 5.7's per-cluster recollision
bound**, in the form the fixed-count finiteness theorem consumes. -/
theorem collisionAtoms_card_le_of_definition57ExactEveryClusterWithinBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule)
    (hbounds : Definition57ExactEveryClusterWithinBounds parameters M) :
    M.data.incidence.collisionAtoms.card ≤
      M.data.incidence.lineCount * (1 + parameters.Gamma) := by
  have hbound :=
    card_cAtom_le_of_definition57ExactEveryClusterWithinBounds
      parameters M hbounds
  rw [card_collisionAtoms_eq_card_cAtom]
  have hline : Fintype.card M.data.incidence.Line =
      M.data.incidence.lineCount := Identity.card
  rw [hline] at hbound
  exact_mod_cast hbound

end Boltzmann.HardSphere
