module

public import Boltzmann.HardSphere.Remark513Equation515ChartConjugation

/-!
# Equation (5.32) covariance for chart-conjugated Penrose operators

The equation-(5.32) density and root/non-root integral are written in a
selected normalized line chart.  Conjugating the carrier-exact Penrose
operator into that chart makes the covariance calculation use the
chart-induced configuration equivalence directly.  Consequently no equality
between the selected chart and the internal identity chart, and hence no
raw-index compatibility premise, is needed.

This file first proves the exact density-input pullback supplied by ordinary
finite-coordinate symmetry.  It then proves pointwise covariance of the
charted signed integrand.  All analytic hypotheses needed to pass to the
integral remain explicit below.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Density pullback in arbitrary normalized charts -/

/-- Finite-coordinate symmetry identifies the equation-(5.32) density input
after pullback along the configuration equivalence induced by any two
normalized line charts. -/
theorem definition57Equation532Input_pullback_normalizedLineConfigurationEquiv
    {d ell : ℕ} (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (source target : Definition57OneLayerMolecule ell)
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (tau : PositiveLayerWidth) :
    definition57PullbackFunction
        (iso.normalizedLineConfigurationEquiv d sourceLabels targetLabels)
        (definition57Equation532Input density source tau) =
      definition57Equation532Input density target tau := by
  funext targetZ
  exact densityInvariant
    (iso.normalizedLineFinEquiv sourceLabels targetLabels)
    (definition53LayerStart ell tau.1) targetZ

/-! ## Pointwise charted covariance -/

/-- Pointwise covariance of the chart-conjugated equation-(5.32) integrand.
The target root and non-root configurations are transported through the
exact molecule-data equivalences.  No raw-index compatibility between the
two selected charts is assumed. -/
theorem definition57Equation532ChartedSignedIntegrand_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (root : MoleculeRootConfiguration d target.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.data) :
    definition57ChartedPenroseOperator penrose target targetLabels
        (definition57Equation532Input density target tau)
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      definition57ChartedPenroseOperator penrose source sourceLabels
        (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration sourceLabels
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  let chartTransport :=
    iso.dataIso.normalizedLineConfigurationEquiv d sourceLabels targetLabels
  have operatorCovariance :=
    definition57ChartedPenroseOperator_equation515 equation515 source target
      (PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
        iso)
      sourceLabels targetLabels
  have pointwiseCovariance := congrArg
    (fun operator : Definition57LinearOperator
        (Boltzmann.Configuration d
          source.molecule.data.incidence.lineCount) =>
      operator (definition57Equation532Input density source tau)
        (chartTransport
          (assembleMoleculeConfiguration targetLabels (root, nonroot))))
    operatorCovariance
  have densityPullback :
      definition57PullbackFunction chartTransport
          (definition57Equation532Input density source tau) =
        definition57Equation532Input density target tau :=
    definition57Equation532Input_pullback_normalizedLineConfigurationEquiv
      density densityInvariant source target iso.dataIso sourceLabels
      targetLabels tau
  change
    definition57ChartedPenroseOperator penrose target targetLabels
        (definition57PullbackFunction chartTransport
          (definition57Equation532Input density source tau))
        (chartTransport.symm
          (chartTransport
            (assembleMoleculeConfiguration targetLabels (root, nonroot)))) =
      definition57ChartedPenroseOperator penrose source sourceLabels
        (definition57Equation532Input density source tau)
        (chartTransport
          (assembleMoleculeConfiguration targetLabels (root, nonroot)))
    at pointwiseCovariance
  rw [Equiv.symm_apply_apply, densityPullback,
    iso.dataIso.normalizedLineConfigurationEquiv_assemble d sourceLabels
      targetLabels root nonroot]
    at pointwiseCovariance
  exact pointwiseCovariance

/-! ## Integrability and the complete charted signed term -/

/-- Integrability of the signed equation-(5.32) integrand after conjugating
the Penrose operator into the selected normalized line chart. -/
def Definition57Equation532ChartedSignedIntegrable
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence) : Prop :=
  ∀ root : MoleculeRootConfiguration d M.molecule.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        definition57ChartedPenroseOperator penrose M labels
          (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot)))

/-- The signed equation-(5.32) term computed with the Penrose operator
conjugated into the same selected chart used by the density and assembly. -/
noncomputable def definition57Equation532ChartedSignedTerm
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (_integrable : Definition57Equation532ChartedSignedIntegrable
      penrose M tau density labels)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      definition57ChartedPenroseOperator penrose M labels
        (definition57Equation532Input density M tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume

/-- Source-side charted integrability transports to an arbitrary target
normalized chart through a physical molecule isomorphism. -/
theorem definition57Equation532ChartedSignedIntegrable_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable : Definition57Equation532ChartedSignedIntegrable
      penrose source tau density sourceLabels) :
    Definition57Equation532ChartedSignedIntegrable
      penrose target tau density targetLabels := by
  intro root
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      definition57ChartedPenroseOperator penrose source sourceLabels
        (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration sourceLabels
          (sourceRoot, nonroot))
  have transportedIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) :=
    (iso.dataIso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff
      d sourceIntegrand).2 (sourceIntegrable sourceRoot)
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        definition57ChartedPenroseOperator penrose target targetLabels
          (definition57Equation532Input density target tau)
          (assembleMoleculeConfiguration targetLabels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532ChartedSignedIntegrand_physicalIso
      equation515 source target iso sourceLabels targetLabels tau density
      densityInvariant root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- The complete chart-conjugated signed equation-(5.32) term is covariant
under physical molecule isomorphism for arbitrary selected normalized
charts.  The only density premise is ordinary finite-coordinate symmetry. -/
theorem definition57Equation532ChartedSignedTerm_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable : Definition57Equation532ChartedSignedIntegrable
      penrose source tau density sourceLabels)
    (root : MoleculeRootConfiguration d target.molecule.data) :
    definition57Equation532ChartedSignedTerm penrose target epsilon tau
        density targetLabels
        (definition57Equation532ChartedSignedIntegrable_physicalIso
          equation515 source target iso sourceLabels targetLabels tau density
          densityInvariant sourceIntegrable)
        root =
      definition57Equation532ChartedSignedTerm penrose source epsilon tau
        density sourceLabels sourceIntegrable
        (iso.dataIso.rootConfigurationMeasurableEquiv d root) := by
  unfold definition57Equation532ChartedSignedTerm
  rw [associatedIntegralEpsilonFactor_eq_of_moleculeDataIso
    iso.dataIso epsilon]
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      definition57ChartedPenroseOperator penrose source sourceLabels
        (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration sourceLabels
          (sourceRoot, nonroot))
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        definition57ChartedPenroseOperator penrose target targetLabels
          (definition57Equation532Input density target tau)
          (assembleMoleculeConfiguration targetLabels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532ChartedSignedIntegrand_physicalIso
      equation515 source target iso sourceLabels targetLabels tau density
      densityInvariant root nonroot
  rw [integrandEquality,
    iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv]

/-! ## The preferred normalized physical chart -/

/-- The carrier-exact Penrose operator expressed in the normalized physical
chart in which a line with physical label `j` has coordinate `j - 1`. -/
noncomputable def definition57PhysicalChartedPenroseOperator
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (normalized : Remark513NormalizedLabelSet M.molecule) :
    Definition57LinearOperator
      (Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount) :=
  definition57ChartedPenroseOperator penrose M
    (remark513PhysicalNormalizedLineLabeling M.molecule normalized)

/-- Integrability of the chart-conjugated signed integrand in the normalized
physical chart `j |-> j - 1`. -/
abbrev Definition57Equation532PhysicalChartedSignedIntegrable
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (normalized : Remark513NormalizedLabelSet M.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  Definition57Equation532ChartedSignedIntegrable penrose M tau density
    (remark513PhysicalNormalizedLineLabeling M.molecule normalized)

/-- The chart-conjugated equation-(5.32) term in normalized physical line
coordinates and paper root coordinates `[1, s]`. -/
noncomputable def definition57Equation532PhysicalChartedPaperSignedTerm
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M.molecule)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532PhysicalChartedSignedIntegrable
      penrose M normalized tau density)
    (z : PaperConfiguration d s) : ℝ :=
  definition57Equation532ChartedSignedTerm penrose M epsilon tau density
    (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
    integrable
    (remark513PaperConfigurationToMoleculeRoot
      M.molecule s rootLabels z)

/-- The preferred physical charted Penrose operators satisfy pointwise
equation-(5.32) covariance with the value-preserving normalized chart
transport.  No raw-index preservation premise is required. -/
theorem definition57PhysicalChartedPenroseOperator_equation532_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (sourceNormalized : Remark513NormalizedLabelSet source.molecule)
    (targetNormalized : Remark513NormalizedLabelSet target.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (root : MoleculeRootConfiguration d target.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.data) :
    definition57PhysicalChartedPenroseOperator penrose target
        targetNormalized
        (definition57Equation532Input density target tau)
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling
            target.molecule targetNormalized)
          (root, nonroot)) =
      definition57PhysicalChartedPenroseOperator penrose source
        sourceNormalized
        (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling
            source.molecule sourceNormalized)
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  exact definition57Equation532ChartedSignedIntegrand_physicalIso
    equation515 source target iso
      (remark513PhysicalNormalizedLineLabeling
        source.molecule sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.molecule targetNormalized)
      tau density densityInvariant root nonroot

/-- Integrability in the preferred normalized physical chart descends
through every physical molecule isomorphism without a chart-compatibility
premise. -/
theorem definition57Equation532PhysicalChartedSignedIntegrable_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (sourceNormalized : Remark513NormalizedLabelSet source.molecule)
    (targetNormalized : Remark513NormalizedLabelSet target.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable :
      Definition57Equation532PhysicalChartedSignedIntegrable
        penrose source sourceNormalized tau density) :
    Definition57Equation532PhysicalChartedSignedIntegrable
      penrose target targetNormalized tau density :=
  definition57Equation532ChartedSignedIntegrable_physicalIso
    equation515 source target iso
      (remark513PhysicalNormalizedLineLabeling
        source.molecule sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.molecule targetNormalized)
      tau density densityInvariant sourceIntegrable

/-- The complete paper-coordinate charted signed term is invariant under a
physical molecule isomorphism.  This is the chart-conjugated replacement for
the compatibility-dependent covariance theorem for the un-conjugated term. -/
theorem definition57Equation532PhysicalChartedPaperSignedTerm_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (s : ℕ)
    (sourceNormalized : Remark513NormalizedLabelSet source.molecule)
    (targetNormalized : Remark513NormalizedLabelSet target.molecule)
    (sourceRootLabels :
      source.molecule.labels.rootLabelSet source.molecule.data.layers =
        Finset.Icc 1 s)
    (targetRootLabels :
      target.molecule.labels.rootLabelSet target.molecule.data.layers =
        Finset.Icc 1 s)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable :
      Definition57Equation532PhysicalChartedSignedIntegrable
        penrose source sourceNormalized tau density)
    (z : PaperConfiguration d s) :
    definition57Equation532PhysicalChartedPaperSignedTerm penrose target s
        targetNormalized targetRootLabels epsilon tau density
        (definition57Equation532PhysicalChartedSignedIntegrable_physicalIso
          equation515 source target iso sourceNormalized targetNormalized
          tau density densityInvariant sourceIntegrable)
        z =
      definition57Equation532PhysicalChartedPaperSignedTerm penrose source s
        sourceNormalized sourceRootLabels epsilon tau density
        sourceIntegrable z := by
  unfold definition57Equation532PhysicalChartedPaperSignedTerm
  rw [definition57Equation532ChartedSignedTerm_physicalIso
    equation515 source target iso
      (remark513PhysicalNormalizedLineLabeling
        source.molecule sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.molecule targetNormalized)
      epsilon tau density densityInvariant sourceIntegrable
      (remark513PaperConfigurationToMoleculeRoot
        target.molecule s targetRootLabels z)]
  rw [remark513PaperConfigurationToMoleculeRoot_physicalIso
    iso s sourceRootLabels targetRootLabels z]

end

end Boltzmann.HardSphere
