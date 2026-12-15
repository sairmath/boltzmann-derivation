module

public import Boltzmann.HardSphere.Section5ActualSubsetEquation56
public import Boltzmann.HardSphere.Section5ActualFullMoleculeChart

/-!
# A molecule on its exact subset chart

Only the ambient particle names change. The complete molecule data, its
line chart, clocks and bounds remain the original ones. Actual trajectory
comparison reuses the existing full-molecule chart theorem, and therefore
does not assume a pointwise covariance of the exceptional fallback.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ}

/-- The particle names of the same physical subset chart used in (5.6). -/
def actualSubsetLabelEquiv (lambda : Definition51ParticleSubset N) :
    Definition51SubsetLabel lambda ≃ Definition46ParticleLabel (actualSubsetParticleCount lambda) :=
  (Fintype.equivFin (Definition51SubsetLabel lambda)).trans
    (definition46ParticleLabelEquivFin (actualSubsetParticleCount lambda)).symm

private def fullSubsetLabelEquiv (K : ℕ) :
    Definition51SubsetLabel (definition51FullParticleSubset K) ≃ Definition46ParticleLabel K :=
  Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun label =>
    ⟨⟨label, Finset.mem_univ label⟩, rfl⟩⟩

/-- The original molecule, with its literal subset read in its own full
physical chart. No atom, edge, particle line or root marker is changed. -/
def subsetNormalizedMolecule (M : Definition53OneLayerCMolecule N ell) :
    Definition55FullOneLayerCMolecule (actualSubsetParticleCount M.particleSet) ell :=
  ⟨{ data := M.data
     wellFormed := M.wellFormed
     isCMolecule := M.isCMolecule
     layer_positive := M.layer_positive
     lowestLayer_eq := M.lowestLayer_eq
     highestLayer_eq := M.highestLayer_eq
     particleSet := definition51FullParticleSubset (actualSubsetParticleCount M.particleSet)
     lineLabelEquiv := M.lineLabelEquiv.trans
       ((actualSubsetLabelEquiv M.particleSet).trans
         (fullSubsetLabelEquiv (actualSubsetParticleCount M.particleSet)).symm) }, rfl⟩

/-- Normalization reads exactly the original line's subset coordinate. -/
theorem subsetNormalizedMolecule_particleLabel (M : Definition53OneLayerCMolecule N ell)
    (line : M.data.incidence.Line) :
    (subsetNormalizedMolecule M).1.particleLabel line =
      actualSubsetLabelEquiv M.particleSet (M.lineLabelEquiv line) := by
  exact (fullSubsetLabelEquiv (actualSubsetParticleCount M.particleSet)).apply_symm_apply _

/-- The configuration chart and the molecule-label chart agree literally. -/
theorem actualSubsetPhysicalChart_apply (lambda : Definition51ParticleSubset N)
    (initial : Definition51PartialConfiguration d lambda) (label : Definition51SubsetLabel lambda) :
    actualSubsetPhysicalChart lambda initial (actualSubsetLabelEquiv lambda label) = initial label := by
  change initial ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm
    ((definition46ParticleLabelEquivFin (actualSubsetParticleCount lambda))
      (actualSubsetLabelEquiv lambda label))) = _
  simp only [actualSubsetLabelEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

/-- The already used subset chart also preserves its own volume. -/
theorem actualSubsetPhysicalChart_measurePreserving (lambda : Definition51ParticleSubset N) :
    MeasurePreserving (actualSubsetPhysicalChart (d := d) lambda) volume volume := by
  exact ((measurePreserving_definition51FullConfigurationEquiv d (actualSubsetParticleCount lambda)).symm
    (definition51FullConfigurationMeasurableEquiv d (actualSubsetParticleCount lambda))).comp
      (measurePreserving_definition51SubsetConfigurationEquiv d lambda)

/-- One selected-input set works for ALL ambient inputs with those same
selected coordinates; in particular the frozen complement is arbitrary. -/
theorem ae_subsetNormalizedMolecule_trajectory_allInputs
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (M : Definition53OneLayerCMolecule N ell) :
    ∀ᵐ selected : Definition51PartialConfiguration d M.particleSet ∂volume,
      ∀ initial : Definition51FullConfiguration d N,
      definition51RestrictConfiguration M.particleSet initial = selected →
      moleculePartialTrajectory hd positive Lambda Gamma (subsetNormalizedMolecule M).1
          (actualSubsetPhysicalChart M.particleSet selected) =
        moleculePartialTrajectory hd positive Lambda Gamma M initial := by
  filter_upwards [(actualSubsetPhysicalChart_measurePreserving (d := d) M.particleSet).quasiMeasurePreserving.ae
    (ae_moleculePartialTrajectory_eq_actualFullFlow hd positive Lambda Gamma
      (subsetNormalizedMolecule M))] with selected comparison
  intro initial restriction
  rw [← restriction] at comparison ⊢
  funext time particle
  let line : M.data.incidence.Line := Identity.equivFin.symm particle
  have same := comparison time line
  rw [subsetNormalizedMolecule_particleLabel] at same
  have index : (definition46ParticleLabelEquivFin (actualSubsetParticleCount M.particleSet))
      (actualSubsetLabelEquiv M.particleSet (M.lineLabelEquiv line)) =
        M.lineToSubsetIndexEquiv particle := by
    simp only [actualSubsetLabelEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, line]
  have input : definition51FullConfigurationEquiv d (actualSubsetParticleCount M.particleSet)
      (actualSubsetPhysicalChart M.particleSet (definition51RestrictConfiguration M.particleSet initial)) =
        definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet initial) := by
    simp only [actualSubsetPhysicalChart, Equiv.trans_apply, Equiv.apply_symm_apply]
  change _ = ((alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
      (definition51FullConfigurationEquiv d (actualSubsetParticleCount M.particleSet)
        (actualSubsetPhysicalChart M.particleSet (definition51RestrictConfiguration M.particleSet initial)))
      time ((definition46ParticleLabelEquivFin (actualSubsetParticleCount M.particleSet))
        (actualSubsetLabelEquiv M.particleSet (M.lineLabelEquiv line)))) at same
  rw [input, index] at same
  change moleculePartialTrajectory hd positive Lambda Gamma (subsetNormalizedMolecule M).1
      (actualSubsetPhysicalChart M.particleSet (definition51RestrictConfiguration M.particleSet initial))
      time (Identity.equivFin line) = moleculePartialTrajectory hd positive Lambda Gamma M initial time particle at same
  exact (congrArg (fun index => moleculePartialTrajectory hd positive Lambda Gamma
    (subsetNormalizedMolecule M).1
    (actualSubsetPhysicalChart M.particleSet (definition51RestrictConfiguration M.particleSet initial))
    time index) (Identity.equivFin.apply_symm_apply particle)).symm.trans same

/-- At the same physical input, both actual trajectories agree in the
UNCHANGED molecule-line chart, for all times on one ambient input set. -/
theorem ae_subsetNormalizedMolecule_trajectory
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (M : Definition53OneLayerCMolecule N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      moleculePartialTrajectory hd positive Lambda Gamma (subsetNormalizedMolecule M).1
          (actualSubsetPhysicalChart M.particleSet
            (definition51RestrictConfiguration M.particleSet initial)) =
        moleculePartialTrajectory hd positive Lambda Gamma M initial := by
  have inverse : MeasureTheory.QuasiMeasurePreserving
      (actualSubsetPhysicalChart (d := d) M.particleSet).symm volume volume :=
    ((measurePreserving_definition51SubsetConfigurationEquiv d M.particleSet).symm
      (definition51SubsetConfigurationMeasurableEquiv d M.particleSet)).quasiMeasurePreserving.comp
        (measurePreserving_definition51FullConfigurationEquiv d
          (actualSubsetParticleCount M.particleSet)).quasiMeasurePreserving
  have restrict := inverse.comp (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) M.particleSet)
  have pulled := restrict.ae (ae_subsetNormalizedMolecule_trajectory_allInputs hd positive Lambda Gamma M)
  simp only [Function.comp_def, Equiv.symm_apply_apply] at pulled
  filter_upwards [pulled] with initial allInputs
  exact allInputs initial rfl

/-- The original BODY event is unchanged by the exact subset chart. The
actual comparison is proved above; no event or dynamics identity is an input. -/
theorem ae_subsetNormalizedMolecule_event
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (M : Definition53OneLayerCMolecule N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, ∀ tau : ℝ≥0,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (subsetNormalizedMolecule M).1
          (actualSubsetPhysicalChart M.particleSet
            (definition51RestrictConfiguration M.particleSet initial)) ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial := by
  filter_upwards [ae_subsetNormalizedMolecule_trajectory hd positive Lambda Gamma M]
    with initial same
  intro tau
  unfold actualTopologicalMoleculeEvent
  rw [same]
  constructor
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines⟩⟩
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
