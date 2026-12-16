module

public import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Definition 5.7 C-atom/recollision reduction for Remark 5.13

Paper Definition 3.13 expresses a cluster recollision number as its literal
bond excess.  For the exact Definition-5.7 carriers, that formula reduces the
C-atom estimate needed on the way to Remark 5.13, equation (5.32), to one
finite incidence inequality.  This file records that reduction without
changing the cluster carrier, the integer-valued recollision normalization,
or the C-empty convention.

The constructive sufficient boundary retains the identities of bottom ports,
post-deletion bonds, and particle lines.  Its equivalence says that every
bottom branch based at a retained C-atom is classified either by the bond
immediately below it or by the bottom-most branch of its particle line.

This module does **not** construct that equivalence and therefore does not
prove the C-atom bound unconditionally.  The remaining theorem-facing gap is
the cluster-restricted oriented-traversal bijection: existence and uniqueness
of the traversal-first C-atom on every line of a non-C-empty deleted cluster,
together with exhaustivity of the bond-or-bottom-line classification.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-- Literal lower-going particle branches based at retained C-atoms of one
exact cluster.  Port identities are retained; no cardinal equivalence with
an arbitrarily named two-element type is used. -/
abbrev Definition57ExactClusterBottomBranch (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :=
  Σ atom : Definition57ExactClusterCAtom M cluster,
    {port : M.data.incidence.Port //
      port ∈ M.data.incidence.bottomPortsAt atom.1.1}

/-- Literal particle-line fiber of one exact cluster, presented as a finite
type for the constructive branch-classification boundary. -/
abbrev Definition57ExactClusterParticleLine (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :=
  {line : M.data.incidence.Line //
    line ∈ definition57ExactClusterLines M cluster}

/-- The requested C-atom estimate is exactly a finite incidence inequality.
The genuine graph-component term covers both nonempty and C-empty clusters;
no component is fabricated for the empty vertex carrier. -/
theorem definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat_iff_incidence
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
        definition57ExactClusterParticleNumber M cluster +
          (definition57ExactClusterRecollisionNumber M cluster).toNat ↔
      2 * Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
        Fintype.card (Definition57ExactClusterBond M cluster) +
          definition57ExactClusterParticleNumber M cluster +
            Fintype.card
              (definition57ExactClusterBondMultigraph M cluster).Component := by
  have recollisionNonnegative :
      0 ≤ definition57ExactClusterRecollisionNumber M cluster :=
    definition57ExactClusterRecollisionNumber_nonneg M cluster
  have recollisionCast :
      ((definition57ExactClusterRecollisionNumber M cluster).toNat : ℤ) =
        definition57ExactClusterRecollisionNumber M cluster :=
    Int.toNat_of_nonneg recollisionNonnegative
  have recollisionFormula :=
    definition57ExactClusterRecollisionNumber_eq_card_excess M cluster
  omega

/-- The exact bottom-branch double count is equivalent to the corresponding
particle--recollision identity, with the literal graph-component count kept
visible.  A nonempty connected cluster specializes this component count to
one and hence gives `#CAtom + 1 = particleNumber + recollision.toNat`. -/
theorem definition57ExactClusterCAtom_card_add_component_eq_particle_add_recollision_toNat_iff_incidence
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) +
          Fintype.card
            (definition57ExactClusterBondMultigraph M cluster).Component =
        definition57ExactClusterParticleNumber M cluster +
          (definition57ExactClusterRecollisionNumber M cluster).toNat ↔
      Fintype.card (Definition57ExactClusterBond M cluster) +
          definition57ExactClusterParticleNumber M cluster =
        2 * Fintype.card (Definition57ExactClusterCAtom M cluster) := by
  have recollisionNonnegative :
      0 ≤ definition57ExactClusterRecollisionNumber M cluster :=
    definition57ExactClusterRecollisionNumber_nonneg M cluster
  have recollisionCast :
      ((definition57ExactClusterRecollisionNumber M cluster).toNat : ℤ) =
        definition57ExactClusterRecollisionNumber M cluster :=
    Int.toNat_of_nonneg recollisionNonnegative
  have recollisionFormula :=
    definition57ExactClusterRecollisionNumber_eq_card_excess M cluster
  omega

private theorem definition57ExactClusterIncidenceCard_of_bottomBranchEquiv
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branchEquiv : Definition57ExactClusterBottomBranch M cluster ≃
      Definition57ExactClusterBond M cluster ⊕
        Definition57ExactClusterParticleLine M cluster) :
    Fintype.card (Definition57ExactClusterBond M cluster) +
          definition57ExactClusterParticleNumber M cluster =
      2 * Fintype.card (Definition57ExactClusterCAtom M cluster) := by
  have branchCard := Nat.card_congr branchEquiv
  have bottomFiberCard :
      ∀ atom : Definition57ExactClusterCAtom M cluster,
        Nat.card {port : M.data.incidence.Port //
            port ∈ M.data.incidence.bottomPortsAt atom.1.1} = 2 := by
    intro atom
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact M.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  have lineCard : Nat.card (Definition57ExactClusterParticleLine M cluster) =
      definition57ExactClusterParticleNumber M cluster := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  rw [Nat.card_sigma] at branchCard
  simp_rw [bottomFiberCard] at branchCard
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    Nat.card_sum, lineCard] at branchCard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at branchCard
  simpa [Nat.mul_comm] using branchCard.symm

private theorem definition57ExactClusterCAtom_card_le_of_cAtoms_eq_empty
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (empty : definition57ExactClusterCAtoms M cluster = ∅) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
      definition57ExactClusterParticleNumber M cluster +
        (definition57ExactClusterRecollisionNumber M cluster).toNat := by
  have atomEmpty : IsEmpty (Definition57ExactClusterCAtom M cluster) :=
    ⟨fun atom => by
      have : atom.1 ∈ (∅ : Finset M.data.incidence.CAtom) := by
        simpa only [empty] using atom.2
      simp at this⟩
  rw [Fintype.card_eq_zero_iff.mpr atomEmpty]
  omega

/-- A source-exact constructive sufficient boundary for the C-atom bound.
The C-empty branch is discharged internally.  On every nonempty retained-C
cluster, the sole input is the literal bottom-branch classification; neither
an arbitrary cardinal equivalence nor the desired final inequality is used. -/
theorem definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat_of_nonempty_bottomBranchEquiv
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (branchEquiv :
      (definition57ExactClusterCAtoms M cluster).Nonempty →
        Nonempty (Definition57ExactClusterBottomBranch M cluster ≃
          Definition57ExactClusterBond M cluster ⊕
            Definition57ExactClusterParticleLine M cluster)) :
    Fintype.card (Definition57ExactClusterCAtom M cluster) ≤
      definition57ExactClusterParticleNumber M cluster +
        (definition57ExactClusterRecollisionNumber M cluster).toNat := by
  by_cases empty : definition57ExactClusterCAtoms M cluster = ∅
  · exact definition57ExactClusterCAtom_card_le_of_cAtoms_eq_empty
      M cluster empty
  · have nonempty : (definition57ExactClusterCAtoms M cluster).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr empty
    rcases branchEquiv nonempty with ⟨equiv⟩
    have incidence :=
      definition57ExactClusterIncidenceCard_of_bottomBranchEquiv
        M cluster equiv
    apply
      (definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat_iff_incidence
        M cluster).mpr
    omega

end

end Boltzmann.HardSphere
