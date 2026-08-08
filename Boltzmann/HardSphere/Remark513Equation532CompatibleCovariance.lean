import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Compatible-chart covariance of equation (5.32)

This file extends the physical-isomorphism covariance of equation (5.32)
from the canonical internal charts to any explicitly compatible pair of
normalized line charts.  Compatibility means exactly that the target chart
is the transport of the source chart through the finite-coordinate
equivalence induced by the molecule-data isomorphism.

The density covariance, carrier-exact equation (5.15), chart compatibility,
and source-side integrability hypotheses all remain explicit.  Target-side
integrability is derived.  The final theorem specializes the result to the
paper charts `j |-> j - 1` on normalized source and target representatives.
Their compatibility is still an explicit premise: it is not asserted to
follow automatically, even in the presence of the supplied physical
isomorphism.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Pointwise covariance in compatible charts -/

/-- Exact pointwise covariance of the signed equation-(5.32) integrand in
any explicitly compatible source and target normalized line charts. -/
theorem definition57Equation532SignedIntegrand_physicalIso_of_compatible
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (compatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceLabels targetLabels)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (root : MoleculeRootConfiguration d target.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.data) :
    penrose target (definition57Equation532Input density target tau)
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      penrose source (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration sourceLabels
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  have operatorCovariance := definition57Equation515CarrierExact_apply
    equation515 source target
      (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
        iso)
      (definition57Equation532Input density source tau)
      (assembleMoleculeConfiguration targetLabels (root, nonroot))
  change
    penrose target
        (definition57RenameFunctionByMoleculeDataIso iso.dataIso
          (definition57Equation532Input density source tau))
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      penrose source (definition57Equation532Input density source tau)
        (definition57MoleculeDataIsoConfigurationEquiv iso.dataIso
          (assembleMoleculeConfiguration targetLabels
            (root, nonroot))) at operatorCovariance
  rw [definition57Equation532Input_rename_of_densityInvariant
    density densityInvariant source target iso.dataIso tau] at operatorCovariance
  rw [definition57MoleculeDataIsoConfigurationEquiv_eq_canonical,
    iso.dataIso.configurationEquiv_assemble_of_compatible d
      sourceLabels targetLabels compatible]
    at operatorCovariance
  exact operatorCovariance

/-! ## Integrability and signed-term covariance -/

/-- Signed integrability transports from the source chart to an explicitly
compatible target chart. -/
theorem definition57Equation532SignedIntegrable_physicalIso_of_compatible
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (compatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceLabels targetLabels)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532SignedIntegrable
      penrose source tau density sourceLabels) :
    Definition57Equation532SignedIntegrable
      penrose target tau density targetLabels := by
  intro root
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      penrose source (definition57Equation532Input density source tau)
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
        penrose target (definition57Equation532Input density target tau)
          (assembleMoleculeConfiguration targetLabels
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_physicalIso_of_compatible
      equation515 source target iso sourceLabels targetLabels compatible
      tau density densityInvariant root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- The complete signed equation-(5.32) term is covariant in any explicitly
compatible pair of normalized line charts. -/
theorem definition57Equation532SignedTerm_physicalIso_of_compatible
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence)
    (compatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceLabels targetLabels)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532SignedIntegrable
      penrose source tau density sourceLabels)
    (root : MoleculeRootConfiguration d target.molecule.data) :
    definition57Equation532SignedTerm penrose target epsilon tau density
        targetLabels
        (definition57Equation532SignedIntegrable_physicalIso_of_compatible
          equation515 source target iso sourceLabels targetLabels compatible
          tau density densityInvariant sourceIntegrable)
        root =
      definition57Equation532SignedTerm penrose source epsilon tau density
        sourceLabels sourceIntegrable
        (iso.dataIso.rootConfigurationMeasurableEquiv d root) := by
  unfold definition57Equation532SignedTerm
  rw [associatedIntegralEpsilonFactor_eq_of_moleculeDataIso
    iso.dataIso epsilon]
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      penrose source (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration sourceLabels
          (sourceRoot, nonroot))
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        penrose target (definition57Equation532Input density target tau)
          (assembleMoleculeConfiguration targetLabels
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_physicalIso_of_compatible
      equation515 source target iso sourceLabels targetLabels compatible
      tau density densityInvariant root nonroot
  rw [integrandEquality,
    iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv]

/-! ## Paper-coordinate covariance -/

/-- The paper-coordinate signed term is physically covariant whenever the
two normalized physical charts are explicitly compatible.  Compatibility is
not inferred automatically from the physical isomorphism and the two
normalized label-set hypotheses. -/
theorem definition57Equation532PaperSignedTerm_physicalIso_of_compatible
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso source.molecule target.molecule)
    (s : ℕ)
    (sourceNormalized : Remark513NormalizedLabelSet source.molecule)
    (targetNormalized : Remark513NormalizedLabelSet target.molecule)
    (sourceRootLabels :
      source.molecule.labels.rootLabelSet source.molecule.data.layers =
        Finset.Icc 1 s)
    (targetRootLabels :
      target.molecule.labels.rootLabelSet target.molecule.data.layers =
        Finset.Icc 1 s)
    (compatible : iso.dataIso.NormalizedLineLabelingCompatible
      (remark513PhysicalNormalizedLineLabeling
        source.molecule sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.molecule targetNormalized))
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532SignedIntegrable
      penrose source tau density
        (remark513PhysicalNormalizedLineLabeling
          source.molecule sourceNormalized))
    (z : PaperConfiguration d s) :
    definition57Equation532PaperSignedTerm penrose target s
        targetNormalized targetRootLabels epsilon tau density
        (definition57Equation532SignedIntegrable_physicalIso_of_compatible
          equation515 source target iso
          (remark513PhysicalNormalizedLineLabeling
            source.molecule sourceNormalized)
          (remark513PhysicalNormalizedLineLabeling
            target.molecule targetNormalized)
          compatible tau density densityInvariant sourceIntegrable)
        z =
      definition57Equation532PaperSignedTerm penrose source s
        sourceNormalized sourceRootLabels epsilon tau density
        sourceIntegrable z := by
  rw [definition57Equation532PaperSignedTerm_eq,
    definition57Equation532PaperSignedTerm_eq]
  rw [definition57Equation532SignedTerm_physicalIso_of_compatible
    equation515 source target iso
      (remark513PhysicalNormalizedLineLabeling
        source.molecule sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.molecule targetNormalized)
      compatible epsilon tau density densityInvariant sourceIntegrable
      (remark513PaperConfigurationToMoleculeRoot
        target.molecule s targetRootLabels z)]
  rw [remark513PaperConfigurationToMoleculeRoot_physicalIso
    iso s sourceRootLabels targetRootLabels z]

end

end Boltzmann.HardSphere
