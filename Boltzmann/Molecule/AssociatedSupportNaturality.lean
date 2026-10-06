module

public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Actual associated-reduction support under trajectory conjugacy

Source: locked arXiv:2408.07818v3, complete printed pages 28--33,
Definition 3.8 and equations (3.8)--(3.10).

The full shifted topological-reduction certificate transports in both
directions under a molecule-data isomorphism and a genuine pointwise
trajectory conjugacy. This includes actual maximal pieces, collision and
overlap events, incidence, particle ownership, order and layer windows.
Each direction transports well-formedness from its actual reduction witness;
no separate well-formedness premise is required.
It is not merely an atom-event correspondence.

The flow corollary uses the TWO specified certified dynamics and their
actual corresponding initial configurations. Its hypothesis is equality
of their actual trajectories after coordinate reindexing, not a desired
support or operator equality. No existence or uniqueness of prescribed
dynamics, fiber summability, integral covariance or weighted bound follows
from this support-only result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The entire associated topological-reduction certificate exists on one
carrier exactly when it exists on the conjugate carrier. -/
theorem nonempty_associatedTopologicalReduction_iff
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e) :
    Nonempty (AssociatedTopologicalReduction source epsilon gamma tau) ↔
      Nonempty (AssociatedTopologicalReduction target epsilon gamma' tau) := by
  constructor
  · rintro ⟨reduction⟩
    exact ⟨reduction.isoTransport iso h
      (iso.wellFormed reduction.moleculeWellFormed)⟩
  · rintro ⟨reduction⟩
    exact ⟨reduction.isoTransport iso.symm h.symm
      (iso.symm.wellFormed reduction.moleculeWellFormed)⟩

/-- Actual equation-(3.8) indicators coincide at corresponding initial
configurations of the specified conjugate prescribed flows. -/
theorem moleculeReductionIndicator_comp_configurationEquiv
    {d : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {sourcePrescribed : MoleculePrescriptionPredicate d source epsilon}
    {targetPrescribed : MoleculePrescriptionPredicate d target epsilon}
    (iso : MoleculeDataIso source target)
    (sourceFlow : CertifiedMoleculePrescribedDynamics d source epsilon sourcePrescribed)
    (targetFlow : CertifiedMoleculePrescribedDynamics d target epsilon targetPrescribed)
    (tau : PositiveLayerWidth)
    (htrajectory : ∀ z0,
      TrajectoryConjugate
        (sourceFlow.trajectory (iso.configurationEquiv d z0))
        (targetFlow.trajectory z0) iso.lineFinEquiv)
    (z0 : Boltzmann.Configuration d target.incidence.lineCount) :
    moleculeReductionIndicator sourceFlow
        (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau)
        (iso.configurationEquiv d z0) =
      moleculeReductionIndicator targetFlow
        (reducesByAssociatedTopologicalReductionCertificate d target epsilon tau) z0 := by
  classical
  have hreduces :
      reducesByAssociatedTopologicalReductionCertificate d source epsilon tau
          (sourceFlow.trajectory (iso.configurationEquiv d z0)) ↔
        reducesByAssociatedTopologicalReductionCertificate d target epsilon tau
          (targetFlow.trajectory z0) :=
    iso.nonempty_associatedTopologicalReduction_iff (htrajectory z0)
  simp only [moleculeReductionIndicator, hreduces]

end

end Boltzmann.Molecule.MoleculeDataIso
