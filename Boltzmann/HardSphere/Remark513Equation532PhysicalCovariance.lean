module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Definition33Bridge
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Physical-isomorphism covariance of equation (5.32)

This file proves the coordinate-covariance statement needed to descend the
signed equation-(5.32) integral through physical molecule isomorphisms.  The
full finite configuration uses the canonical internal line chart
`Identity.equivFin`.  Root and non-root configurations are transported along
the exact carrier equivalences induced by the molecule-data isomorphism, and
the non-root product Lebesgue measure is preserved.

The density hypothesis below is explicit: its finite-coordinate
realizations must commute with every supplied molecule-data isomorphism.
Carrier-exact equation (5.15) then supplies the corresponding Penrose-operator
identity.  Together they transfer signed integrability and the complete
signed integral, including the exact epsilon prefactor.

The paper root carrier `[1, s]` is also proved natural under every
physical-label-preserving isomorphism.  This does not identify the canonical
internal line chart with the chart `j |-> j - 1` supplied by normalized
physical labels.  That separate chart-change statement requires additional
coordinate symmetry and is not asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## Covariance of the density input -/

/-- Exact covariance of a real density family under a molecule-data
isomorphism.  The renamed source realization is required to be the target
realization on its exact finite configuration carrier. -/
def Definition57RealDensityMoleculeDataIsoInvariant
    {d : ℕ} (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (time : ℝ≥0),
    definition57RenameFunctionByMoleculeDataIso iso
        (density source.incidence.lineCount time) =
      density target.incidence.lineCount time

/-- Ordinary finite-coordinate symmetry of the density family.  Reindexing
an `m`-particle configuration along any equivalence `Fin m ≃ Fin n` gives the
same value as the corresponding `n`-particle realization. -/
def Definition57RealDensityFinEquivInvariant
    {d : ℕ} (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ {sourceCount targetCount : ℕ}
    (equiv : Fin sourceCount ≃ Fin targetCount) (time : ℝ≥0)
    (z : Boltzmann.Configuration d targetCount),
    density sourceCount time (fun index ↦ z (equiv index)) =
      density targetCount time z

/-- The usual same-particle-number permutation-symmetry formulation for a
real density evolution. -/
def Definition57RealDensityPermutationInvariant
    {d : ℕ} (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (particleNumber : ℕ) (time : ℝ≥0)
    (permutation : Equiv.Perm (Fin particleNumber))
    (z : Boltzmann.Configuration d particleNumber),
    density particleNumber time
        (fun index ↦ z (permutation index)) =
      density particleNumber time z

/-- The cross-carrier `Fin`-equivalence formulation is exactly ordinary
same-sector permutation symmetry, since an equivalence of finite intervals
forces their cardinalities to agree. -/
theorem definition57RealDensityFinEquivInvariant_iff_permutationInvariant
    {d : ℕ} (density : Definition57RealDensityEvolution d) :
    Definition57RealDensityFinEquivInvariant density ↔
      Definition57RealDensityPermutationInvariant density := by
  constructor
  · intro invariant particleNumber time permutation z
    exact invariant permutation time z
  · intro invariant sourceCount targetCount equiv time z
    have countEquality : sourceCount = targetCount := by
      simpa only [Fintype.card_fin] using Fintype.card_congr equiv
    subst targetCount
    exact invariant sourceCount time equiv z

/-- Finite-coordinate symmetry supplies the exact molecule-data-isomorphism
covariance required below. -/
theorem definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
    {d : ℕ} (density : Definition57RealDensityEvolution d)
    (invariant : Definition57RealDensityFinEquivInvariant density) :
    Definition57RealDensityMoleculeDataIsoInvariant density := by
  intro source target iso time
  funext z
  change density source.incidence.lineCount time
      (definition57MoleculeDataIsoConfigurationEquiv iso z) =
    density target.incidence.lineCount time z
  have configurationEquality :
      definition57MoleculeDataIsoConfigurationEquiv iso z =
        fun index ↦ z (iso.lineFinEquiv index) := by
    funext index
    rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
      iso.lineFinEquiv_apply]
  rw [configurationEquality]
  exact invariant iso.lineFinEquiv time z

/-- The literal equation-(5.32) input commutes with a molecule-data
isomorphism when the two one-layer molecules have the same layer index. -/
theorem definition57Equation532Input_rename_of_densityInvariant
    {d ell : ℕ} (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (source target : Definition57OneLayerMolecule ell)
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (tau : PositiveLayerWidth) :
    definition57RenameFunctionByMoleculeDataIso iso
        (definition57Equation532Input density source tau) =
      definition57Equation532Input density target tau := by
  exact densityInvariant iso (definition53LayerStart ell tau.1)

/-! ## Pointwise signed-integrand covariance -/

/-- The configuration equivalence used by carrier-exact equation (5.15) is
the canonical internal-line equivalence used by associated-integral
naturality. -/
theorem definition57MoleculeDataIsoConfigurationEquiv_eq_canonical
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    definition57MoleculeDataIsoConfigurationEquiv (d := d) iso =
      iso.configurationEquiv d := by
  apply Equiv.ext
  intro configuration
  funext index
  rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
    iso.configurationEquiv_apply, iso.lineFinEquiv_apply]

/-- Exact pointwise covariance of the signed equation-(5.32) integrand in
the canonical internal line charts.  The target root and non-root arguments
are carried to the source by the induced measurable equivalences. -/
theorem definition57Equation532SignedIntegrand_physicalIso_canonical
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (root : MoleculeRootConfiguration d target.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.data) :
    penrose target (definition57Equation532Input density target tau)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            target.molecule.data)
          (root, nonroot)) =
      penrose source (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.data)
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  have operatorCovariance := definition57Equation515CarrierExact_apply
    equation515 source target
      (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
        iso)
      (definition57Equation532Input density source tau)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          target.molecule.data)
        (root, nonroot))
  change
    penrose target
        (definition57RenameFunctionByMoleculeDataIso iso.dataIso
          (definition57Equation532Input density source tau))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            target.molecule.data)
          (root, nonroot)) =
      penrose source (definition57Equation532Input density source tau)
        (definition57MoleculeDataIsoConfigurationEquiv iso.dataIso
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.data)
            (root, nonroot))) at operatorCovariance
  rw [definition57Equation532Input_rename_of_densityInvariant
    density densityInvariant source target iso.dataIso tau] at operatorCovariance
  rw [definition57MoleculeDataIsoConfigurationEquiv_eq_canonical,
    iso.dataIso.configurationEquiv_assemble_canonical_target]
    at operatorCovariance
  exact operatorCovariance

/-! ## Integrability and integral covariance -/

/-- Signed integrability in the canonical chart transports from a source
representative to any physically isomorphic target representative. -/
theorem definition57Equation532SignedIntegrable_physicalIso_canonical
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532SignedIntegrable
      penrose source tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          source.molecule.data)) :
    Definition57Equation532SignedIntegrable penrose target tau density
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        target.molecule.data) := by
  intro root
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      penrose source (definition57Equation532Input density source tau)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.data)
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
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.data)
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_physicalIso_canonical
      equation515 source target iso tau density densityInvariant root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- The exact integer-power epsilon prefactor is invariant under a
molecule-data isomorphism because the non-root line counts agree. -/
theorem associatedIntegralEpsilonFactor_eq_of_moleculeDataIso
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (epsilon : ℝ) :
    associatedIntegralEpsilonFactor d target epsilon =
      associatedIntegralEpsilonFactor d source epsilon := by
  unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
  rw [iso.nonrootLineNumber_eq]

/-- The complete signed equation-(5.32) term is covariant under a physical
molecule isomorphism in the canonical internal line charts.  The target root
argument is transported to the source root carrier; target integrability is
the theorem derived from the single source-side premise. -/
theorem definition57Equation532SignedTerm_physicalIso_canonical
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso
      source.molecule target.molecule)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532SignedIntegrable
      penrose source tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          source.molecule.data))
    (root : MoleculeRootConfiguration d target.molecule.data) :
    definition57Equation532SignedTerm penrose target epsilon tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          target.molecule.data)
        (definition57Equation532SignedIntegrable_physicalIso_canonical
          equation515 source target iso tau density densityInvariant
          sourceIntegrable)
        root =
      definition57Equation532SignedTerm penrose source epsilon tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          source.molecule.data)
        sourceIntegrable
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
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.data)
          (sourceRoot, nonroot))
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        penrose target (definition57Equation532Input density target tau)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.data)
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_physicalIso_canonical
      equation515 source target iso tau density densityInvariant root nonroot
  rw [integrandEquality,
    iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv]

/-! ## Naturality of the paper root coordinates -/

/-- Reading a paper configuration on `[1, s]` as a root configuration
commutes with every physical-label-preserving molecule isomorphism. -/
theorem remark513PaperConfigurationToMoleculeRoot_physicalIso
    {d : ℕ} {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (s : ℕ)
    (sourceRootLabels :
      source.labels.rootLabelSet source.data.layers = Finset.Icc 1 s)
    (targetRootLabels :
      target.labels.rootLabelSet target.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s) :
    iso.dataIso.rootConfigurationMeasurableEquiv d
        (remark513PaperConfigurationToMoleculeRoot
          target s targetRootLabels z) =
      remark513PaperConfigurationToMoleculeRoot
        source s sourceRootLabels z := by
  funext line
  rw [iso.dataIso.rootConfigurationMeasurableEquiv_apply,
    remark513PaperConfigurationToMoleculeRoot_apply,
    remark513PaperConfigurationToMoleculeRoot_apply]
  apply congrArg z
  apply Subtype.ext
  change target.labels
      (iso.dataIso.incidenceIso.lineEquiv line.1) = source.labels line.1
  exact iso.label_map line.1

end

end Boltzmann.HardSphere
