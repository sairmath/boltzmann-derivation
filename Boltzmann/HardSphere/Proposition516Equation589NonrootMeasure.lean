module

public import Boltzmann.Molecule.Equation589NonrootLineDecomposition
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Product-volume change of variables for the first carrier in (5.89)

The actual non-root line equivalence sends each line to its physical finish
layer, retaining the original raw line. We lift precisely that equivalence
to phase configurations. The direction is from tagged layer configurations
to the original non-root configuration, so every original coordinate reads
the value at its proved tag.

Product Lebesgue measure is preserved. Real integrability is transported by
an iff separately from the unconditional totalized real integral equality;
the extended nonnegative integral equality also needs no measurability
premise on the integrand because the coordinate map is a measurable
equivalence. The source representative corollary fixes the SAME root and
uses its proved all-line lifespan coverage, including atom-free lines.

No gluing of a prescribed piece sequence, full equation (5.90), epsilon
factor, flow composition, or input-factor identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoleculeData

/-- Read a tagged layer configuration in the original non-root coordinates,
using the genuine finish-layer carrier equivalence. -/
def equation589NonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    (data.Equation589TaggedNoncrossingLayerLine → Boltzmann.PhasePoint d) ≃ᵐ
      MoleculeNonrootConfiguration d data :=
  MeasurableEquiv.piCongrLeft
    (fun _ : NonrootLine data.layers => Boltzmann.PhasePoint d)
    (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine hcoverage).symm

/-- Each original phase coordinate is evaluated at its actual finish-layer
tag, without changing its underlying raw line. -/
@[simp] theorem equation589NonrootConfigurationMeasurableEquiv_apply
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (z : data.Equation589TaggedNoncrossingLayerLine → Boltzmann.PhasePoint d)
    (line : NonrootLine data.layers) :
    data.equation589NonrootConfigurationMeasurableEquiv d hcoverage z line =
      z (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
        hcoverage line) := by
  change (Equiv.piCongrLeft
    (fun _ : NonrootLine data.layers => Boltzmann.PhasePoint d)
    (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine hcoverage).symm)
      z line = _
  rw [Equiv.piCongrLeft_apply]
  simp

/-- The exact finite product of phase Lebesgue measures is preserved. -/
theorem measurePreserving_equation589NonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    MeasurePreserving
      (data.equation589NonrootConfigurationMeasurableEquiv d hcoverage) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : NonrootLine data.layers => Boltzmann.PhasePoint d)
    (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine hcoverage).symm

/-- Genuine real integrability is equivalent under the exact coordinate
change; it is not inferred from a totalized integral equality. -/
theorem integrable_comp_equation589NonrootConfigurationMeasurableEquiv_iff
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ) :
    Integrable (fun z =>
      f (data.equation589NonrootConfigurationMeasurableEquiv d hcoverage z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (data.measurePreserving_equation589NonrootConfigurationMeasurableEquiv
      d hcoverage).integrable_comp_emb
        (data.equation589NonrootConfigurationMeasurableEquiv d hcoverage).measurableEmbedding
        (g := f)

/-- The real integral is unchanged, including its totalized convention.
No integrability or measurability of the integrand is assumed. -/
theorem integral_comp_equation589NonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ) :
    (∫ z, f (data.equation589NonrootConfigurationMeasurableEquiv
      d hcoverage z)) = ∫ z, f z := by
  exact (data.measurePreserving_equation589NonrootConfigurationMeasurableEquiv
    d hcoverage).integral_comp' f

/-- The extended nonnegative integral is unchanged even without a
measurability premise on the integrand. -/
theorem lintegral_comp_equation589NonrootConfigurationMeasurableEquiv
    (data : MoleculeData) (d : ℕ)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (f : MoleculeNonrootConfiguration d data → ℝ≥0∞) :
    (∫⁻ z, f (data.equation589NonrootConfigurationMeasurableEquiv
      d hcoverage z)) = ∫⁻ z, f z := by
  exact (data.measurePreserving_equation589NonrootConfigurationMeasurableEquiv
    d hcoverage).lintegral_comp_emb
      (data.equation589NonrootConfigurationMeasurableEquiv d hcoverage).measurableEmbedding f

/-- A genuine corrected regular representative supplies the all-line
coverage needed by the measure change. The root configuration and the
normalized assembly chart remain literally the same on both sides. -/
theorem ExactIsFRepresentative.equation589_fixedRoot_integrals
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hM : ExactIsFRepresentative parameters M) (d : ℕ)
    (labels : NormalizedLineLabeling M.data.incidence)
    (root : MoleculeRootConfiguration d M.data)
    (f : Boltzmann.Configuration d M.data.incidence.lineCount → ℝ)
    (g : Boltzmann.Configuration d M.data.incidence.lineCount → ℝ≥0∞) :
    let e := M.data.equation589NonrootConfigurationMeasurableEquiv d
      hM.allParticleLinesHaveNonemptyLifespan
    (Integrable (fun z => f (assembleMoleculeConfiguration labels (root, e z))) ↔
      Integrable (fun z => f (assembleMoleculeConfiguration labels (root, z)))) ∧
    (∫ z, f (assembleMoleculeConfiguration labels (root, e z))) =
      (∫ z, f (assembleMoleculeConfiguration labels (root, z))) ∧
    (∫⁻ z, g (assembleMoleculeConfiguration labels (root, e z))) =
      (∫⁻ z, g (assembleMoleculeConfiguration labels (root, z))) := by
  dsimp only
  exact ⟨M.data.integrable_comp_equation589NonrootConfigurationMeasurableEquiv_iff
      d hM.allParticleLinesHaveNonemptyLifespan
        (fun z => f (assembleMoleculeConfiguration labels (root, z))),
    M.data.integral_comp_equation589NonrootConfigurationMeasurableEquiv
      d hM.allParticleLinesHaveNonemptyLifespan
        (fun z => f (assembleMoleculeConfiguration labels (root, z))),
    M.data.lintegral_comp_equation589NonrootConfigurationMeasurableEquiv
      d hM.allParticleLinesHaveNonemptyLifespan
        (fun z => g (assembleMoleculeConfiguration labels (root, z)))⟩

end MoleculeData

end

end Boltzmann.Molecule
