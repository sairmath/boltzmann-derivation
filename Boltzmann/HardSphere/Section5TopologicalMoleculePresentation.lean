module

public import Boltzmann.HardSphere.Section5ActualAEMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility

/-!
# Physical presentation transport of the actual Definition 5.3 body event

The actual selected-path conjugacy and original reduction transport are
reused. Only the body's genuine reduction and particle-line reader are
transported. The separate stronger Footnote-7 clause is neither assumed
nor inferred. This supplies event descent for the physical partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The body's actual witness transports through the existing complete
data map and the proved physical trajectory conjugacy. -/
def ActualMoleculeWitness.physicalIsoMap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) = first.particleLabel line)
    {initial : Definition51FullConfiguration d N}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau first initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau second initial where
  reduction := witness.reduction.isoTransport iso
    (moleculePartialTrajectory_isoConjugate hd positive Lambda Gamma iso labels initial) second.wellFormed
  particleLines := by
    intro targetEdge
    obtain ⟨edge, rfl⟩ := iso.incidenceIso.edgeEquiv.surjective targetEdge
    rw [← iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle,
      witness.particleLines]
    change iso.incidenceIso.lineIndexEquiv
        (Identity.equivFin (first.data.incidence.lineOfEdge edge)) =
      Identity.equivFin (second.data.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge))
    rw [iso.incidenceIso.lineOfEdge_map]
    simp only [RawIncidenceIso.lineIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The original body event is pointwise invariant under preservation
of all physical labels, including on exceptional and off-support inputs. -/
theorem actualTopologicalMoleculeEvent_physicalIso_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) = first.particleLabel line)
    (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second initial := by
  constructor
  · rintro ⟨witness⟩
    exact ⟨ActualMoleculeWitness.physicalIsoMap iso labels witness⟩
  · rintro ⟨witness⟩
    apply Nonempty.intro (ActualMoleculeWitness.physicalIsoMap iso.symm (fun line => ?_) witness)
    simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm, Equiv.apply_symm_apply] using
      (labels (iso.incidenceIso.lineEquiv.symm line)).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
