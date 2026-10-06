module

public import Boltzmann.HardSphere.Section5SubsetMoleculeNormalization

/-!
# Actual molecule comparison across ambient particle charts

The complete data isomorphism matches the selected initial phases.
The existing actual causal comparison then supplies the trajectory and
BODY correspondence on one selected-input set, independently of every
frozen coordinate in either ambient space.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d K N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)
  {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
  (iso : MoleculeDataIso first.data second.data)

/-- The actual selected paths commute with a complete molecule-data chart
whenever its original initial phases agree. The AE set comes BEFORE all
ambient inputs and all observation times. -/
theorem ae_moleculeDataIso_trajectory_allInputs :
    ∀ᵐ selected : Definition51PartialConfiguration d first.particleSet ∂volume,
      ∀ (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N),
      definition51RestrictConfiguration first.particleSet firstInput = selected →
      (∀ line, secondInput (second.particleLabel (iso.incidenceIso.lineEquiv line)) =
        firstInput (first.particleLabel line)) →
      TrajectoryConjugate (moleculePartialTrajectory hd positive Lambda Gamma first firstInput)
        (moleculePartialTrajectory hd positive Lambda Gamma second secondInput) iso.incidenceIso.lineIndexEquiv := by
  let sourceNames := Fintype.equivFin (Definition51SubsetLabel first.particleSet)
  let targetNames := Fintype.equivFin (Definition51SubsetLabel second.particleSet)
  let labels := first.lineLabelEquiv.symm.trans (iso.incidenceIso.lineEquiv.trans second.lineLabelEquiv)
  let particles := targetNames.symm.trans (labels.symm.trans sourceNames)
  filter_upwards [(measurePreserving_definition51SubsetConfigurationEquiv d first.particleSet).quasiMeasurePreserving.ae
    (ae_actualCausalTrajectory_equiv hd positive Lambda Gamma particles)] with selected comparison
  intro firstInput secondInput restriction phases
  rw [← restriction] at comparison
  have initialEq : definition51SubsetConfigurationEquiv d second.particleSet
      (definition51RestrictConfiguration second.particleSet secondInput) =
      fun particle => definition51SubsetConfigurationEquiv d first.particleSet
        (definition51RestrictConfiguration first.particleSet firstInput) (particles particle) := by
    funext particle
    let sourceLine := iso.incidenceIso.lineEquiv.symm
      (second.lineLabelEquiv.symm (targetNames.symm particle))
    have same := phases sourceLine
    simpa only [sourceLine, Definition53OneLayerCMolecule.particleLabel,
      particles, labels, sourceNames, targetNames, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
      finiteLabelConfigurationEquiv, Equiv.coe_fn_mk, definition51RestrictConfiguration] using same
  intro time particle
  have same := comparison time (second.lineToSubsetIndexEquiv (iso.incidenceIso.lineIndexEquiv particle))
  rw [← initialEq] at same
  have index : particles (second.lineToSubsetIndexEquiv (iso.incidenceIso.lineIndexEquiv particle)) =
      first.lineToSubsetIndexEquiv particle := by
    simp only [particles, labels, sourceNames, targetNames,
      Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, RawIncidenceIso.lineIndexEquiv,
      Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [index] at same
  exact same.symm

omit hd positive Lambda Gamma in
private def chartWitness {tau : ℝ≥0}
    {firstPath : RawTrajectory d first.data.incidence.lineCount}
    {secondPath : RawTrajectory d second.data.incidence.lineCount}
    (paths : TrajectoryConjugate firstPath secondPath iso.incidenceIso.lineIndexEquiv)
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau first firstPath) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau second secondPath where
  reduction := witness.reduction.isoTransport iso paths second.wellFormed
  particleLines := by
    intro targetEdge
    obtain ⟨edge, rfl⟩ := iso.incidenceIso.edgeEquiv.surjective targetEdge
    rw [← iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle, witness.particleLines]
    change iso.incidenceIso.lineIndexEquiv (Identity.equivFin (first.data.incidence.lineOfEdge edge)) =
      Identity.equivFin (second.data.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge))
    rw [iso.incidenceIso.lineOfEdge_map]
    simp only [RawIncidenceIso.lineIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Complete original BODY witnesses transport through the proved actual
chart comparison, with the same original maximal pieces and clocks. -/
theorem ae_moleculeDataIso_event_allInputs :
    ∀ᵐ selected : Definition51PartialConfiguration d first.particleSet ∂volume,
      ∀ (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N),
      definition51RestrictConfiguration first.particleSet firstInput = selected →
      (∀ line, secondInput (second.particleLabel (iso.incidenceIso.lineEquiv line)) =
        firstInput (first.particleLabel line)) → ∀ tau : ℝ≥0,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first firstInput ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second secondInput := by
  filter_upwards [ae_moleculeDataIso_trajectory_allInputs hd positive Lambda Gamma iso]
    with selected comparison
  intro firstInput secondInput restriction phases tau
  have paths := comparison firstInput secondInput restriction phases
  constructor
  · rintro ⟨witness⟩
    exact ⟨chartWitness iso paths witness⟩
  · rintro ⟨witness⟩
    exact ⟨chartWitness iso.symm paths.symm witness⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
