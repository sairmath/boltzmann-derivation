module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedCoordinates

/-!
# Retained-coordinate integral transport after equation (5.38)

The retained-coordinate chart identifies the coordinates on `p(M)` with the
root and non-root particle lines of a fixed strict physical representative.
This file transports Bochner integrability and integration through that exact
measurable equivalence and then applies Fubini to expose the non-root integral
at fixed root coordinates.

All measures are written as the literal finite products of one-particle phase
volume.  The target depends on the supplied raw representative; no dependent
quotient descent or representative choice is made.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-- The exact product phase measure on the retained physical coordinates. -/
abbrev Definition538PhysicalRetainedConfigurationMeasure
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Measure (Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained))) :=
  Measure.pi fun _ : Definition51ComplementLabel
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) ↦
    (volume : Measure (Boltzmann.PhasePoint d))

/-- The exact product of the root and non-root molecule-line phase measures. -/
abbrev Definition538PhysicalRetainedRootNonrootMeasure
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Measure (MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data) :=
  (Measure.pi fun _ : RootLine retained.1.data.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))).prod
    (Measure.pi fun _ : NonrootLine retained.1.data.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-- The retained-coordinate chart is a measurable embedding. -/
theorem
    measurableEmbedding_definition538PhysicalRetainedRootNonrootMeasurableEquiv
    (d : ℕ) {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    MeasurableEmbedding
      (definition538PhysicalRetainedRootNonrootMeasurableEquiv d retained) :=
  (definition538PhysicalRetainedRootNonrootMeasurableEquiv
    d retained).measurableEmbedding

/-- Bochner integrability is unchanged by the exact retained-coordinate
chart. -/
theorem
    definition538_integrable_comp_physicalRetainedRootNonrootMeasurableEquiv_iff
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (f : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data → ℝ) :
    Integrable
        (fun configuration ↦
          f (definition538PhysicalRetainedRootNonrootMeasurableEquiv
            d retained configuration))
        (Definition538PhysicalRetainedConfigurationMeasure d retained) ↔
      Integrable f
        (Definition538PhysicalRetainedRootNonrootMeasure d retained) := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalRetainedRootNonrootMeasurableEquiv
      d retained).integrable_comp_emb
        (measurableEmbedding_definition538PhysicalRetainedRootNonrootMeasurableEquiv
          d retained) (g := f)

/-- Change variables from literal retained labels to the molecule's root and
non-root particle lines. -/
theorem
    definition538_integral_comp_physicalRetainedRootNonrootMeasurableEquiv
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (f : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data → ℝ) :
    (∫ configuration,
        f (definition538PhysicalRetainedRootNonrootMeasurableEquiv
          d retained configuration)
          ∂(Definition538PhysicalRetainedConfigurationMeasure d retained)) =
      ∫ parts, f parts
        ∂(Definition538PhysicalRetainedRootNonrootMeasure d retained) := by
  exact
    (measurePreserving_definition538PhysicalRetainedRootNonrootMeasurableEquiv
      d retained).integral_comp
        (measurableEmbedding_definition538PhysicalRetainedRootNonrootMeasurableEquiv
          d retained) f

/-- A retained-coordinate integrand written at fixed root variables and
variable non-root molecule coordinates. -/
def definition538PhysicalRetainedNonrootSlice
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (density : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ)
    (root : MoleculeRootConfiguration d retained.1.data) :
    MoleculeNonrootConfiguration d retained.1.data → ℝ :=
  fun nonroot ↦ density
    (definition538PhysicalRetainedAssembleRootNonrootConfiguration retained
      (root, nonroot))

@[simp]
theorem definition538PhysicalRetainedNonrootSlice_apply
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (density : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ)
    (root : MoleculeRootConfiguration d retained.1.data)
    (nonroot : MoleculeNonrootConfiguration d retained.1.data) :
    definition538PhysicalRetainedNonrootSlice retained density root nonroot =
      density
        (definition538PhysicalRetainedAssembleRootNonrootConfiguration retained
          (root, nonroot)) :=
  rfl

/-- The exact retained integral becomes the iterated root/non-root integral.
The explicit integrability hypothesis rules out the fallback value of the
Bochner integral and is precisely the Fubini boundary needed before the
associated-integral estimate. -/
theorem definition538_physicalRetained_integral_eq_root_nonroot_integral
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (density : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ)
    (densityIntegrable : Integrable density
      (Definition538PhysicalRetainedConfigurationMeasure d retained)) :
    (∫ configuration, density configuration
        ∂(Definition538PhysicalRetainedConfigurationMeasure d retained)) =
      ∫ root : MoleculeRootConfiguration d retained.1.data,
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.data,
          definition538PhysicalRetainedNonrootSlice retained density root
            nonroot
          ∂(Measure.pi fun _ : NonrootLine retained.1.data.layers ↦
            (volume : Measure (Boltzmann.PhasePoint d)))
        ∂(Measure.pi fun _ : RootLine retained.1.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d))) := by
  let chart :=
    definition538PhysicalRetainedRootNonrootMeasurableEquiv d retained
  let rootMeasure : Measure (MoleculeRootConfiguration d retained.1.data) :=
    Measure.pi fun _ : RootLine retained.1.data.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))
  let nonrootMeasure :
      Measure (MoleculeNonrootConfiguration d retained.1.data) :=
    Measure.pi fun _ : NonrootLine retained.1.data.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))
  letI : SigmaFinite rootMeasure := by
    change SigmaFinite (Measure.pi
      (fun _ : RootLine retained.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : RootLine retained.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite nonrootMeasure := by
    change SigmaFinite (Measure.pi
      (fun _ : NonrootLine retained.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : NonrootLine retained.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  let transported : MoleculeRootConfiguration d retained.1.data ×
      MoleculeNonrootConfiguration d retained.1.data → ℝ :=
    fun parts ↦ density (chart.symm parts)
  have transportedIntegrable : Integrable transported
      (rootMeasure.prod nonrootMeasure) := by
    have sourceIntegrable : Integrable
        (fun configuration ↦ transported (chart configuration))
        (Definition538PhysicalRetainedConfigurationMeasure d retained) := by
      simpa [transported, chart] using densityIntegrable
    exact
      (definition538_integrable_comp_physicalRetainedRootNonrootMeasurableEquiv_iff
        retained transported).1 sourceIntegrable
  calc
    (∫ configuration, density configuration
        ∂(Definition538PhysicalRetainedConfigurationMeasure d retained)) =
      ∫ configuration, transported (chart configuration)
        ∂(Definition538PhysicalRetainedConfigurationMeasure d retained) := by
          apply integral_congr_ae
          filter_upwards with configuration
          simp [transported, chart]
    _ = ∫ parts, transported parts ∂(rootMeasure.prod nonrootMeasure) := by
      exact
        definition538_integral_comp_physicalRetainedRootNonrootMeasurableEquiv
          retained transported
    _ = ∫ root, ∫ nonroot, transported (root, nonroot)
        ∂nonrootMeasure ∂rootMeasure :=
      integral_prod transported transportedIntegrable
    _ = ∫ root : MoleculeRootConfiguration d retained.1.data,
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.data,
          definition538PhysicalRetainedNonrootSlice retained density root
            nonroot
          ∂(Measure.pi fun _ : NonrootLine retained.1.data.layers ↦
            (volume : Measure (Boltzmann.PhasePoint d)))
        ∂(Measure.pi fun _ : RootLine retained.1.data.layers ↦
          (volume : Measure (Boltzmann.PhasePoint d))) := by
      rfl

end

end Boltzmann.HardSphere
