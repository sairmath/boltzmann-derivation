module

public import Boltzmann.HardSphere.Section5FullRetainedRootMarginal
public import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Native nonroot integrals under the original physical molecule map

The existing physical root readback and nonroot measure equivalence turn
native AE operator covariance into equality of the original paper-root
integrals. This is the exact integral transport needed when the containing
particle sector selects a different presentation of the retained molecule.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
noncomputable section

/-- Native AE covariance under a physical molecule isomorphism gives
equality of the original nonroot integrals at the same paper root point. -/
theorem ae_actualPaperNonrootIntegral_physical
    {d s : ℕ} {source target : LabeledMolecule} (iso : PhysicalLabeledMoleculeIso source target)
    (sourceRoots : source.labels.rootLabelSet source.data.layers = Finset.Icc 1 s)
    (targetRoots : target.labels.rootLabelSet target.data.layers = Finset.Icc 1 s)
    (first : Configuration d source.data.incidence.lineCount → ℝ)
    (second : Configuration d target.data.incidence.lineCount → ℝ)
    (same : (fun initial => first (iso.dataIso.configurationEquiv d initial)) =ᵐ[volume] second) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ nonroot : MoleculeNonrootConfiguration d source.data,
        first (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot source s sourceRoots
            ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.data,
        second (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot target s targetRoots
            ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  filter_upwards [ae_actualPaperNonrootIntegral_congr target targetRoots _ _ same] with head law
  let sourceIntegral := fun nonroot : MoleculeNonrootConfiguration d source.data =>
    first (assembleMoleculeConfiguration Identity.equivFin
      (remark513PaperConfigurationToMoleculeRoot source s sourceRoots
        ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))
  have coordinate (nonroot : MoleculeNonrootConfiguration d target.data) :
      first (iso.dataIso.configurationEquiv d (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot target s targetRoots
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))) =
      sourceIntegral (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot) := by
    rw [iso.dataIso.configurationEquiv_assemble_of_compatible d Identity.equivFin Identity.equivFin
      iso.dataIso.normalizedLineLabelingCompatible_canonical,
      remark513PaperConfigurationToMoleculeRoot_physicalIso iso s sourceRoots targetRoots]
  simp_rw [coordinate] at law
  rw [iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv d sourceIntegral] at law
  exact law

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
