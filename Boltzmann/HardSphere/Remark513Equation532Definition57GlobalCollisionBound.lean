module

public import Boltzmann.HardSphere.Remark513Equation532Definition57BottomBranchEquiv

/-!
# Global collision-atom bound for Remark 5.13

The literal per-cluster bottom-branch equivalence bounds the retained
C-atoms in each exact Definition-5.7 cluster by its particle number plus its
recollision number.  This module partitions the global retained C-atom
carrier by its actual exact-cluster owner and combines the paper's
`Lambda`/`Gamma` cluster bounds with the fixed particle count.

The owner below is selected through an actual bottom port.  Its proved fiber
equivalence with `Definition57ExactClusterCAtom` is the explicit bridge from
that implementation-oriented selection to the paper-facing cluster fiber.
No arbitrary finite-cardinality equivalence is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-- Canonical exact-cluster owner of a retained C-atom, selected through one
of its actual bottom ports. -/
private noncomputable def definition57ExactClusterOfCAtom
    (M : LabeledMolecule) (atom : M.data.incidence.CAtom) :
    Definition57ExactCluster M :=
  let pair := M.data.incidence.bottomPortPair
    M.wellFormed.atomsHaveTwoBottomPorts atom.1
  definition57ExactClusterOfEdge M
    (M.data.incidence.portEdge pair.first)

/-- The selected owner fiber is exactly the source-exact cluster C-atom
fiber.  In particular, the owner does not depend on which incident edge is
used to witness cluster membership. -/
private theorem definition57_mem_exactClusterCAtoms_iff_clusterOfCAtom_eq
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (atom : M.data.incidence.CAtom) :
    atom ∈ definition57ExactClusterCAtoms M cluster ↔
      definition57ExactClusterOfCAtom M atom = cluster := by
  let pair := M.data.incidence.bottomPortPair
    M.wellFormed.atomsHaveTwoBottomPorts atom.1
  let selected := M.data.incidence.portEdge pair.first
  have hselected : M.data.incidence.EdgeAtAtomOnSide
      atom.1 .bottom selected :=
    M.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem
  constructor
  · intro hmem
    rcases (definition57_mem_exactClusterCAtoms_iff
      M cluster atom).mp hmem with
      ⟨witness, side, hwitnessOwner, hwitnessAt⟩
    have hsame : M.data.incidence.SameDeletedCluster selected witness :=
      Relation.EqvGen.rel _ _ (Or.inl
        ⟨atom.1, .bottom, side, atom.2, hselected, hwitnessAt⟩)
    have howners : definition57ExactClusterOfEdge M selected =
        definition57ExactClusterOfEdge M witness :=
      (M.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr hsame
    change definition57ExactClusterOfEdge M selected = cluster
    exact howners.trans hwitnessOwner
  · intro howner
    rw [definition57_mem_exactClusterCAtoms_iff]
    refine ⟨selected, .bottom, ?_, hselected⟩
    exact howner

/-- Explicit equivalence between a selected owner fiber and the existing
paper-facing exact-cluster C-atom carrier. -/
private def definition57ExactClusterCAtomFiberEquiv
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    {atom : M.data.incidence.CAtom //
      definition57ExactClusterOfCAtom M atom = cluster} ≃
        Definition57ExactClusterCAtom M cluster where
  toFun atom := ⟨atom.1,
    (definition57_mem_exactClusterCAtoms_iff_clusterOfCAtom_eq
      M cluster atom.1).mpr atom.2⟩
  invFun atom := ⟨atom.1,
    (definition57_mem_exactClusterCAtoms_iff_clusterOfCAtom_eq
      M cluster atom.1).mp atom.2⟩
  left_inv atom := by apply Subtype.ext; rfl
  right_inv atom := by apply Subtype.ext; rfl

private theorem definition57ExactClusterCAtom_card_le_Lambda_add_Gamma
    (parameters : Definition57Parameters) (M : LabeledMolecule)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M)
    (cluster : Definition57ExactCluster M) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
      parameters.Lambda + parameters.Gamma := by
  have localBound :=
    definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat
      M cluster
  have particleLe := (bounds cluster).1
  have recollisionLe := (bounds cluster).2
  have recollisionNonnegative :=
    definition57ExactClusterRecollisionNumber_nonneg M cluster
  have recollisionCast :
      (((definition57ExactClusterRecollisionNumber M cluster).toNat : ℕ) : ℤ) =
        definition57ExactClusterRecollisionNumber M cluster :=
    Int.toNat_of_nonneg recollisionNonnegative
  have recollisionToNatLe :
      (definition57ExactClusterRecollisionNumber M cluster).toNat ≤
        parameters.Gamma := by
    omega
  exact localBound.trans (Nat.add_le_add particleLe recollisionToNatLe)

private theorem definition57ExactClusterOfLine_surjective_for_collision_bound
    (M : LabeledMolecule) :
    Function.Surjective (definition57ExactClusterOfLine M) := by
  intro cluster
  refine Quotient.inductionOn cluster ?_
  intro edge
  refine ⟨M.data.incidence.lineOfEdge edge, ?_⟩
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    M (M.data.incidence.lineOfEdge edge) edge rfl).symm

private theorem definition57ExactCluster_card_le_particleLineNumber_for_collision_bound
    (M : LabeledMolecule) :
    Fintype.card (Definition57ExactCluster M) ≤
      M.data.incidence.particleLineNumber := by
  rw [← fintypeCard_line]
  exact Fintype.card_le_of_surjective
    (definition57ExactClusterOfLine M)
    (definition57ExactClusterOfLine_surjective_for_collision_bound M)

/-- For an exact Definition-5.7 representative with `p` particle lines, the
global retained collision-atom count is at most `p * (Lambda + Gamma)`.
Every C-atom is counted in its literal exact-cluster fiber. -/
theorem definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma
    (parameters : Definition57Parameters) (M : LabeledMolecule) (p : ℕ)
    (particleCount : M.data.incidence.particleLineNumber = p)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M) :
    M.data.incidence.collisionAtoms.card ≤
      p * (parameters.Lambda + parameters.Gamma) := by
  classical
  let owner : M.data.incidence.CAtom → Definition57ExactCluster M :=
    definition57ExactClusterOfCAtom M
  have fiberLe (cluster : Definition57ExactCluster M) :
      Fintype.card {atom : M.data.incidence.CAtom // owner atom = cluster} ≤
        parameters.Lambda + parameters.Gamma := by
    rw [Fintype.card_congr
      (definition57ExactClusterCAtomFiberEquiv M cluster)]
    exact definition57ExactClusterCAtom_card_le_Lambda_add_Gamma
      parameters M bounds cluster
  have globalCAtomLe : Fintype.card M.data.incidence.CAtom ≤
      Fintype.card (Definition57ExactCluster M) *
        (parameters.Lambda + parameters.Gamma) := by
    calc
      Fintype.card M.data.incidence.CAtom =
          Fintype.card (Σ cluster : Definition57ExactCluster M,
            {atom : M.data.incidence.CAtom // owner atom = cluster}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv owner)).symm
      _ = ∑ cluster : Definition57ExactCluster M,
          Fintype.card
            {atom : M.data.incidence.CAtom // owner atom = cluster} :=
        Fintype.card_sigma
      _ ≤ ∑ _cluster : Definition57ExactCluster M,
          (parameters.Lambda + parameters.Gamma) := by
        exact Finset.sum_le_sum fun cluster _ ↦ fiberLe cluster
      _ = Fintype.card (Definition57ExactCluster M) *
          (parameters.Lambda + parameters.Gamma) := by simp
  have clusterLe : Fintype.card (Definition57ExactCluster M) ≤ p := by
    rw [← particleCount]
    exact
      definition57ExactCluster_card_le_particleLineNumber_for_collision_bound M
  calc
    M.data.incidence.collisionAtoms.card =
        Fintype.card M.data.incidence.CAtom := by
      rw [← M.data.incidence.card_cAtomFinset_eq_collisionAtoms]
      simp [RawIncidence.cAtomFinset]
    _ ≤ Fintype.card (Definition57ExactCluster M) *
        (parameters.Lambda + parameters.Gamma) := globalCAtomLe
    _ ≤ p * (parameters.Lambda + parameters.Gamma) :=
      Nat.mul_le_mul_right _ clusterLe

end

end Boltzmann.HardSphere
