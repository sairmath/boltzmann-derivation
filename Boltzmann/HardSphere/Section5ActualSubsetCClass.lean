module

public import Boltzmann.HardSphere.Section5SubsetMoleculeNormalization

/-!
# The actual C classes on the original ambient subset

The existing normalized C-class index is read on the literal selected
particle labels. Complete molecule data is unchanged. The actual BODY
comparison holds on one selected-input set before every frozen complement,
every class, and every layer-window width.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell Lambda Gamma : ℕ} (lambda : Definition51ParticleSubset N)

private def fullMoleculePhysicalLabels {K : ℕ} (M : Definition55FullOneLayerCMolecule K ell) :
    Definition51SubsetLabel M.1.particleSet ≃ Definition46ParticleLabel K :=
  Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun label =>
    ⟨⟨label, by rw [M.2]; exact Finset.mem_univ label⟩, rfl⟩⟩

/-- The same local full molecule on the literal ambient subset. -/
def subsetAmbientMolecule
    (M : Definition55FullOneLayerCMolecule (actualSubsetParticleCount lambda) ell) :
    Definition53OneLayerCMolecule N ell where
  data := M.1.data
  wellFormed := M.1.wellFormed
  isCMolecule := M.1.isCMolecule
  layer_positive := M.1.layer_positive
  lowestLayer_eq := M.1.lowestLayer_eq
  highestLayer_eq := M.1.highestLayer_eq
  particleSet := lambda
  lineLabelEquiv := M.1.lineLabelEquiv.trans
    ((fullMoleculePhysicalLabels M).trans (actualSubsetLabelEquiv lambda).symm)

/-- Every ambient particle name is the exact inverse subset coordinate. -/
theorem subsetAmbientMolecule_particleLabel
    (M : Definition55FullOneLayerCMolecule (actualSubsetParticleCount lambda) ell)
    (line : M.1.data.incidence.Line) :
    (subsetAmbientMolecule lambda M).particleLabel line =
      ((actualSubsetLabelEquiv lambda).symm (M.1.particleLabel line)).1 := rfl

/-- Returning to the subset chart recovers all original physical labels,
as well as the definitionally unchanged complete molecule data. -/
theorem subsetNormalizedAmbientMolecule_particleLabel
    (M : Definition55FullOneLayerCMolecule (actualSubsetParticleCount lambda) ell)
    (line : M.1.data.incidence.Line) :
    (subsetNormalizedMolecule (subsetAmbientMolecule lambda M)).1.particleLabel line =
      M.1.particleLabel line := by
  rw [subsetNormalizedMolecule_particleLabel]
  exact (actualSubsetLabelEquiv lambda).apply_symm_apply _

/-- Actual BODY covariance on one selected-input conull set, before ALL
full inputs with these coordinates and ALL original window widths. -/
theorem ae_subsetAmbientMolecule_event
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (M : Definition55FullOneLayerCMolecule (actualSubsetParticleCount lambda) ell) :
    ∀ᵐ selected : Definition51PartialConfiguration d lambda ∂volume,
      ∀ initial : Definition51FullConfiguration d N,
      definition51RestrictConfiguration lambda initial = selected → ∀ tau : ℝ≥0,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (subsetAmbientMolecule lambda M) initial ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M.1
          (actualSubsetPhysicalChart lambda selected) := by
  filter_upwards [ae_subsetNormalizedMolecule_trajectory_allInputs hd positive Lambda Gamma
    (subsetAmbientMolecule lambda M)] with selected comparison
  intro initial restriction tau
  have paths := comparison initial restriction
  have normalized : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
      (subsetNormalizedMolecule (subsetAmbientMolecule lambda M)).1
      (actualSubsetPhysicalChart lambda selected) ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (subsetAmbientMolecule lambda M) initial := by
    unfold actualTopologicalMoleculeEvent
    erw [paths]
    constructor
    · rintro ⟨witness⟩
      exact ⟨⟨witness.reduction, witness.particleLines⟩⟩
    · rintro ⟨witness⟩
      exact ⟨⟨witness.reduction, witness.particleLines⟩⟩
  apply normalized.symm.trans
  exact actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    (first := (subsetNormalizedMolecule (subsetAmbientMolecule lambda M)).1) (second := M.1)
    (MoleculeDataIso.refl M.1.data)
    (fun line => (subsetNormalizedAmbientMolecule_particleLabel lambda M line).symm)
    (actualSubsetPhysicalChart lambda selected)

/-- One actual original-ambient representative for each existing local
class; its particle set is literally `lambda`, including when empty. -/
def actualSubsetClassMolecule
    (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma) :
    Definition53OneLayerCMolecule N ell :=
  subsetAmbientMolecule lambda cls.out.1.1.toFullOneLayerCMolecule

/-- Every class uses one selected-input set before every frozen ambient
complement. There is no additional sum over representative or root choices. -/
theorem ae_actualSubsetClassMolecule_event
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ selected : Definition51PartialConfiguration d lambda ∂volume,
      ∀ (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma)
        (initial : Definition51FullConfiguration d N),
      definition51RestrictConfiguration lambda initial = selected → ∀ tau : ℝ≥0,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (actualSubsetClassMolecule lambda cls) initial ↔
        normalizedPhysicalCClassEvent hd positive tau (actualSubsetPhysicalChart lambda selected) cls := by
  letI := normalizedPhysicalCClass_countable (actualSubsetParticleCount lambda) ell Lambda Gamma
  have allClasses := ae_all_iff.mpr (fun cls : NormalizedPhysicalCClass
      (actualSubsetParticleCount lambda) ell Lambda Gamma =>
    ae_subsetAmbientMolecule_event (Lambda := Lambda) (Gamma := Gamma) lambda hd positive
      cls.out.1.1.toFullOneLayerCMolecule)
  filter_upwards [allClasses] with selected comparisons
  intro cls initial restriction tau
  have events := comparisons cls initial restriction tau
  have out := congrArg
    (normalizedPhysicalCClassEvent hd positive tau (actualSubsetPhysicalChart lambda selected))
    (Quotient.out_eq cls)
  exact events.trans (Iff.of_eq out)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
