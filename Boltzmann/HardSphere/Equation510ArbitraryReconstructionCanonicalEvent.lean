module

public import Boltzmann.HardSphere.Equation510ArbitraryReconstructionCanonicalIso
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Physical cluster events on the actual canonical reconstruction

The full stored reconstruction isomorphism, not merely equality of particle
sets, transports the complete truncated molecule event to the canonical
restriction of the SAME deletion target. The canonical physical chart uses
the explicit ambient label bounds and injectivity already needed by its
existing constructor. No ambient permutation covariance is assumed.

The full event includes the associated reduction, particle-line matching,
and absence of unexpected precollisions. Both directions use the actual
full data isomorphism and exact physical labels. This proves independence
from the supplied reconstruction presentation for this fixed deletion;
it does not compare independent local/global deletions or factor the full
truncated multiplier, pair interactions, or the paper's order condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

namespace Definition57ExactClusterReconstruction

variable {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {cluster : Definition57ExactCluster M.molecule}
    {C : Definition53OneLayerCMolecule N ell}
    (R : Definition57ExactClusterReconstruction M cluster C)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)

/-- The existing canonical molecule chart has exactly the supplied
reconstruction's physical labels under the full canonical isomorphism. -/
theorem canonicalDataIso_particleLabel
    (line : C.data.incidence.Line) :
    (definition57ExactClusterReconstructionMolecule M R.globalDeletion cluster
        labelBounds labelInjective).particleLabel
        (R.canonicalDataIso.incidenceIso.lineEquiv line) =
      C.particleLabel line := by
  apply Subtype.ext
  exact (definition57ExactClusterReconstruction_label_eq M R.globalDeletion
    cluster labelBounds labelInjective
    (definition57AllODeletionBottomEndTransport_proved R.globalDeletion.deletion
      M.molecule.wellFormed R.globalDeletion.wellFormed) _).trans
        (R.canonicalDataIso_physicalLabel line).symm

/-- Literal physical particle-set equality follows from actual line
surjectivity and the proved label square, not equality of cardinalities. -/
theorem canonicalDataIso_particleSet :
    (definition57ExactClusterReconstructionMolecule M R.globalDeletion cluster
      labelBounds labelInjective).particleSet = C.particleSet := by
  let canonical := definition57ExactClusterReconstructionMolecule
    M R.globalDeletion cluster labelBounds labelInjective
  ext label
  constructor
  · intro hmem
    obtain ⟨line, hline⟩ := canonical.lineLabelEquiv.surjective ⟨label, hmem⟩
    have hlabel := R.canonicalDataIso_particleLabel labelBounds labelInjective
      (R.canonicalDataIso.incidenceIso.lineEquiv.symm line)
    rw [Equiv.apply_symm_apply] at hlabel
    have hread : canonical.particleLabel line = label :=
      congrArg Subtype.val hline
    rw [← hread, hlabel]
    exact C.particleLabel_mem _
  · intro hmem
    obtain ⟨line, hline⟩ := C.lineLabelEquiv.surjective ⟨label, hmem⟩
    have hread : C.particleLabel line = label := congrArg Subtype.val hline
    rw [← hread, ← R.canonicalDataIso_particleLabel labelBounds labelInjective line]
    exact canonical.particleLabel_mem _

variable {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (z0 : Definition51FullConfiguration d N)

/-- The actual partial trajectories are conjugate through the full
canonical reconstruction's literal line-index equivalence. -/
theorem canonicalDataIso_partialTrajectory_conjugate :
    TrajectoryConjugate
      (definition53MoleculePartialTrajectory truncated C z0)
      (definition53MoleculePartialTrajectory truncated
        (definition57ExactClusterReconstructionMolecule M R.globalDeletion cluster
          labelBounds labelInjective) z0)
      R.canonicalDataIso.incidenceIso.lineIndexEquiv := by
  apply definition53MoleculePartialTrajectory_trajectoryConjugate
    R.canonicalDataIso (R.canonicalDataIso_particleSet labelBounds labelInjective)
  exact R.canonicalDataIso_particleLabel labelBounds labelInjective

/-- Every clause of the complete truncated molecule event transports
in BOTH directions; no separate partial-flow covariance premise is used. -/
theorem canonicalDataIso_truncatedMoleculeEvent_iff :
    Definition53TruncatedMoleculeEvent truncated C z0 ↔
      Definition53TruncatedMoleculeEvent truncated
        (definition57ExactClusterReconstructionMolecule M R.globalDeletion cluster
          labelBounds labelInjective) z0 := by
  constructor
  · exact definition53TruncatedMoleculeEvent_isoMap
      (first := C)
      (second := definition57ExactClusterReconstructionMolecule
        M R.globalDeletion cluster labelBounds labelInjective) R.canonicalDataIso
      (R.canonicalDataIso_particleSet labelBounds labelInjective)
      (R.canonicalDataIso_particleLabel labelBounds labelInjective) z0
  · intro hcanonical
    exact definition53TruncatedMoleculeEvent_isoMap
      (first := definition57ExactClusterReconstructionMolecule
        M R.globalDeletion cluster labelBounds labelInjective)
      (second := C) R.canonicalDataIso.symm
      (R.canonicalDataIso_particleSet labelBounds labelInjective).symm
      (by
        intro line
        have hlabel := R.canonicalDataIso_particleLabel labelBounds labelInjective
          (R.canonicalDataIso.incidenceIso.lineEquiv.symm line)
        rw [Equiv.apply_symm_apply] at hlabel
        exact hlabel.symm) z0 hcanonical

/-- The actual scalar cluster indicator is unchanged by the canonical
reconstruction presentation, at every ambient configuration. -/
theorem canonicalDataIso_truncatedMoleculeIndicator_eq :
    definition53TruncatedMoleculeIndicator truncated C z0 =
      definition53TruncatedMoleculeIndicator truncated
        (definition57ExactClusterReconstructionMolecule M R.globalDeletion cluster
          labelBounds labelInjective) z0 := by
  simp only [definition53TruncatedMoleculeIndicator,
    R.canonicalDataIso_truncatedMoleculeEvent_iff labelBounds labelInjective truncated z0]

end Definition57ExactClusterReconstruction

end

end Boltzmann.HardSphere
