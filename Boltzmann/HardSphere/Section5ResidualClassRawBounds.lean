module

public import Boltzmann.HardSphere.Remark513Equation532Definition57GlobalCollisionBound
public import Boltzmann.HardSphere.Remark513Equation532FixedCountRawCountReduction

/-!
# Linear raw-carrier bounds for the residual class count

The quantitative finite-class sum in (5.46) needs a collision bound whose
coefficient is independent of Lambda. Sum the already proved local exact
cluster bound over its actual particle fibers. The existing raw-count
reduction then gives linear atom, edge, port and line bounds. This does not
yet assert the class-cardinality estimate or its epsilon absorption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped BigOperators
noncomputable section

/-- Counting each actual line once removes the extra Lambda from the
coarse finiteness bound. Only the original recollision cap remains. -/
theorem definition57Exact_collisionAtoms_card_le_particle_mul_one_add_Gamma
    (parameters : Definition57Parameters) (M : LabeledMolecule) (p : ℕ)
    (particleCount : M.data.incidence.particleLineNumber = p)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M) :
    M.data.incidence.collisionAtoms.card ≤ p * (1 + parameters.Gamma) := by
  classical
  let selected : M.data.incidence.CAtom →
      Σ cluster : Definition57ExactCluster M, Definition57ExactClusterCAtom M cluster :=
    fun atom =>
      let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
      let edge := M.data.incidence.portEdge pair.first
      ⟨definition57ExactClusterOfEdge M edge,
        ⟨atom, (definition57_mem_exactClusterCAtoms_iff M _ atom).mpr
          ⟨edge, .bottom, rfl, M.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩⟩⟩
  have injective : Function.Injective selected := by
    intro first second same
    exact congrArg (fun entry : Σ cluster : Definition57ExactCluster M,
      Definition57ExactClusterCAtom M cluster => entry.2.1) same
  have lineFiber (cluster : Definition57ExactCluster M) :
      Fintype.card {line : M.data.incidence.Line //
        definition57ExactClusterOfLine M line = cluster} =
        definition57ExactClusterParticleNumber M cluster := by
    rw [Fintype.card_subtype]
    rfl
  have particleSum : (∑ cluster : Definition57ExactCluster M,
      definition57ExactClusterParticleNumber M cluster) = p := by
    simp_rw [← lineFiber]
    rw [← Fintype.card_sigma, Fintype.card_congr
      (Equiv.sigmaFiberEquiv (definition57ExactClusterOfLine M))]
    exact (fintypeCard_line M.data.incidence).trans particleCount
  have localBound (cluster : Definition57ExactCluster M) :
      Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
        definition57ExactClusterParticleNumber M cluster + parameters.Gamma := by
    have clusterEstimate := definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat M cluster
    have nonnegative := definition57ExactClusterRecollisionNumber_nonneg M cluster
    have bounded := (bounds cluster).2
    have castEq := Int.toNat_of_nonneg nonnegative
    have toNatBound : (definition57ExactClusterRecollisionNumber M cluster).toNat ≤
        parameters.Gamma := by omega
    exact clusterEstimate.trans (Nat.add_le_add_left toNatBound _)
  have clusterBound : Fintype.card (Definition57ExactCluster M) ≤ p := by
    calc
      _ = ∑ _cluster : Definition57ExactCluster M, 1 := by simp
      _ ≤ ∑ cluster : Definition57ExactCluster M,
          definition57ExactClusterParticleNumber M cluster :=
        Finset.sum_le_sum (fun cluster _ => definition57ExactClusterParticleNumber_pos M cluster)
      _ = p := particleSum
  calc
    M.data.incidence.collisionAtoms.card = Fintype.card M.data.incidence.CAtom := by
      rw [← M.data.incidence.card_cAtomFinset_eq_collisionAtoms]
      simp [RawIncidence.cAtomFinset]
    _ ≤ Fintype.card (Σ cluster : Definition57ExactCluster M,
        Definition57ExactClusterCAtom M cluster) :=
      Fintype.card_le_of_injective selected injective
    _ = ∑ cluster : Definition57ExactCluster M,
        Fintype.card (Definition57ExactClusterCAtom M cluster) := Fintype.card_sigma
    _ ≤ ∑ cluster : Definition57ExactCluster M,
        (definition57ExactClusterParticleNumber M cluster + parameters.Gamma) :=
      Finset.sum_le_sum (fun cluster _ => localBound cluster)
    _ = p + Fintype.card (Definition57ExactCluster M) * parameters.Gamma := by
      rw [Finset.sum_add_distrib, particleSum]
      simp
    _ ≤ p + p * parameters.Gamma :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ clusterBound) _
    _ = p * (1 + parameters.Gamma) := by simp only [Nat.mul_add, Nat.mul_one]

/-- The unchanged exact raw-count reduction now has a collision budget
linear in p with a coefficient depending only on the original Gamma. -/
theorem definition57Exact_fixedParticle_linear_rawCountBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule) (p : ℕ)
    (particleCount : M.data.incidence.particleLineNumber = p)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M)
    (forest : Definition57ExactClusterGraphIsForest M) :
    M.data.incidence.atomCount ≤ p * (1 + parameters.Gamma) + p ∧
      M.data.incidence.edgeCount ≤ 4 * (p * (1 + parameters.Gamma) + p) + p ∧
      M.data.incidence.portCount ≤ 4 * (p * (1 + parameters.Gamma) + p) ∧
      M.data.incidence.lineCount ≤ p ∧
      M.data.incidence.linkCount ≤ Nat.choose (p + 1) 2 :=
  definition57Exact_fixedParticle_rawCountBounds_of_collisionAtoms_le M p
    (p * (1 + parameters.Gamma)) particleCount forest
    (definition57Exact_collisionAtoms_card_le_particle_mul_one_add_Gamma
      parameters M p particleCount bounds)

end
end Boltzmann.HardSphere
