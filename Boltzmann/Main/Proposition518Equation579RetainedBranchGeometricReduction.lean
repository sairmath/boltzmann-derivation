module

public import Boltzmann.Estimates.Proposition518Equation579RetainedMoleculeExactClauseCSource
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantBranchIntegralRateConsumer

/-!
# Retained-branch geometric reduction for equation (5.79)

## Source map

Definition 3.20(1c), printed page 31, supplies the exact Clause C condition
for a bottom initial-link forest.  Equation (3.16), printed page 34, identifies
the zero-time one-particle factor with the normalized initial density.
Remark 5.13, printed page 48, fixes the canonical representative convention.
Equations (5.71)-(5.72), printed page 54, supply the tensor and complete
initial-link factors.  Equations (5.77)-(5.79), printed page 55, retain the
literal nonempty `H0`, every `H1`, every certified output `F`, and the
exact `h0Candidate F = H0` filter.

This module proves that equation (3.16) turns each retained branch exactly
into the full initial product density times the complete molecule
initial-link factor.  It then isolates the remaining geometric integral in
an explicit certificate.  The unit certificate proves the pointwise factor
bound by one and uses only the canonical measure-preserving equivalence
`paperConfigurationToConfiguration` and probability normalization.  Its
bound sum is therefore the literal retained-branch count, with no positive
power of epsilon.  This is only a reduction toward equations (5.81)-(5.82),
printed page 56.

## Scope boundary

The exact-Clause-C source family, its implementation bridge and remainder
data, configuration-map `AEMeasurable` facts, and any positive geometric
rate are supplied explicitly.  This module proves neither measure
preservation for the supplied source maps nor surjectivity onto all paper
forests.  It does not prove the full equation (5.82), Proposition 5.18, an
epsilon-decaying rate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Exact-Clause-C sources for every genuinely retained branch. -/
abbrev Equation579NonemptyH0ExactClauseCSourceFamily
    (d s : ℕ) :=
  (H0 : PaperLabelSubset s) → H0.1.Nonempty →
    (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeExactClauseCSource (d := d) H1 F

/-- Canonical normalization, the `.near` boundary, and exact Clause C remove
only the corresponding assembly fields from the bottom-forest family. -/
noncomputable def equation579BottomForestSourcesOfExactClauseC
    {d s : ℕ}
    (sources : Equation579NonemptyH0ExactClauseCSourceFamily d s) :
    Equation579NonemptyH0BottomForestSourceFamily d s :=
  fun H0 hH0 H1 F hretained ↦
    equation579RetainedMoleculeBottomForestSource_of_exactClauseCSource
      (sources H0 hH0 H1 F hretained)

private theorem oneParticleTensorComplement_mul_H0Tensor_eq_full
    {d s : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (hf : ∀ w, 0 ≤ f w) (H0 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    |oneParticleTensorComplement f H0.1 z| *
        (∏ label : {label : ℕ // label ∈ H0.1},
          f (restrictPaperConfiguration H0 z label)) =
      oneParticleTensorComplement f ∅ z := by
  classical
  rw [abs_of_nonneg]
  · rw [oneParticleTensorComplement_eq_prod]
    change
      (∏ k : {label : PaperParticleLabel s // label.1 ∉ H0.1},
          f (z k.1)) *
          (∏ label : {label : ℕ // label ∈ H0.1},
            f (restrictPaperConfiguration H0 z label)) =
        ∏ label : PaperParticleLabel s, f (z label)
    have hinside :
        (∏ label : {label : ℕ // label ∈ H0.1},
            f (restrictPaperConfiguration H0 z label)) =
          ∏ label : {label : PaperParticleLabel s // label.1 ∈ H0.1},
            f (z label.1) := by
      rw [← Equiv.prod_comp (paperLabelSubtypeEquiv H0)
        (fun label : {label : ℕ // label ∈ H0.1} ↦
          f (restrictPaperConfiguration H0 z label))]
      rfl
    rw [hinside, mul_comm]
    simpa using
      (Fintype.prod_subtype_mul_prod_subtype
        (fun label : PaperParticleLabel s ↦ label.1 ∈ H0.1)
        (fun label ↦ f (z label)))
  · unfold oneParticleTensorComplement
    apply Finset.prod_nonneg
    intro label _
    split
    · norm_num
    · exact hf _

private theorem ofReal_full_fAZeroTensor_eq_productDensity
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes)
    (h316 : Proposition325Equation316 data classes integrals)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal (oneParticleTensorComplement (data.fA 0) ∅ z) =
      productDensity data.initialOneParticleDensity
        (paperConfigurationToConfiguration z) := by
  have hfull :
      oneParticleTensorComplement (data.fA 0) ∅ z =
        ∏ i : Fin s,
          data.fA 0 (paperConfigurationToConfiguration z i) := by
    have h := oneParticleTensorComplement_empty_symm_apply
      (data.fA 0) (paperConfigurationToConfiguration z)
    simpa [paperConfigurationToConfiguration] using h
  rw [hfull]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · unfold productDensity
    apply Finset.prod_congr rfl
    intro i _
    exact (initialOneParticleDensity_eq_ofReal_fA_zero h316 _).symm
  · intro i _
    rw [h316.1]
    exact data.initialOneParticleDensityReal_nonnegative _

/-- Equation (3.16) gives the exact ENNReal factorization of one retained
branch.  No source-map measurability or measure-preservation assertion is
used: the complete transported molecule factor remains literal. -/
theorem ofReal_equation579H0FAZeroRetainedBranchIntegrand_eq_productDensity_mul_initialLinkFactor
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (equation579H0FAZeroRetainedBranchIntegrand
          data sources H0 hH0 H1 F hretained z) =
      productDensity data.initialOneParticleDensity
          (paperConfigurationToConfiguration z) *
        ENNReal.ofReal
          (let term := equation579RetainedMoleculeTerm_of_bottomForestSource
              (sources H0 hH0 H1 F hretained)
          initialLinkFactor term.moleculeWellFormed term.labels term.boundary
            parameters.epsilon (term.bridge.configurationMap z)) := by
  let term := equation579RetainedMoleculeTerm_of_bottomForestSource
    (sources H0 hH0 H1 F hretained)
  have hfA : ∀ w, 0 ≤ data.fA 0 w := by
    intro w
    rw [h316.1]
    exact data.initialOneParticleDensityReal_nonnegative w
  have hfactor : 0 ≤ initialLinkFactor term.moleculeWellFormed term.labels
      term.boundary parameters.epsilon (term.bridge.configurationMap z) :=
    (initialLinkFactor_pos term.moleculeWellFormed term.labels term.boundary
      parameters.epsilon_positive (term.bridge.configurationMap z)).le
  unfold equation579H0FAZeroRetainedBranchIntegrand
  change ENNReal.ofReal
      (|oneParticleTensorComplement (data.fA 0) H0.1 z| *
        ((∏ label : {label : ℕ // label ∈ H0.1},
            data.fA 0 (restrictPaperConfiguration H0 z label)) *
          initialLinkFactor term.moleculeWellFormed term.labels term.boundary
            parameters.epsilon (term.bridge.configurationMap z))) = _
  rw [← mul_assoc,
    oneParticleTensorComplement_mul_H0Tensor_eq_full
      (data.fA 0) hfA H0 z]
  rw [show oneParticleTensorComplement (data.fA 0) ∅ z *
        initialLinkFactor term.moleculeWellFormed term.labels term.boundary
          parameters.epsilon (term.bridge.configurationMap z) =
      initialLinkFactor term.moleculeWellFormed term.labels term.boundary
          parameters.epsilon (term.bridge.configurationMap z) *
        oneParticleTensorComplement (data.fA 0) ∅ z by ac_rfl,
    ENNReal.ofReal_mul hfactor,
    ofReal_full_fAZeroTensor_eq_productDensity data classes integrals h316,
    mul_comm]

/-- The remaining paper-facing analytic obligation after the exact tensor
factorization: integrate the complete transported molecule factor against
the literal full initial product density on the paper carrier. -/
structure Equation579RetainedBranchGeometricIntegralCertificate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s) where
  bound : (H0 H1 : PaperLabelSubset s) →
    {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)} → ℝ≥0∞
  configurationMap_aemeasurable :
    ∀ (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
      (H1 : PaperLabelSubset s)
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)})
      (hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0),
      AEMeasurable
        (equation579RetainedMoleculeTerm_of_bottomForestSource
          (sources H0 hH0 H1 F hretained)).bridge.configurationMap volume
  geometric_lintegral_le :
    ∀ (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
      (H1 : PaperLabelSubset s)
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)})
      (hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0),
      (let term := equation579RetainedMoleculeTerm_of_bottomForestSource
          (sources H0 hH0 H1 F hretained)
      ∫⁻ z : PaperConfiguration d s,
        productDensity data.initialOneParticleDensity
            (paperConfigurationToConfiguration z) *
          ENNReal.ofReal
            (initialLinkFactor term.moleculeWellFormed term.labels
              term.boundary parameters.epsilon
              (term.bridge.configurationMap z)) ∂volume) ≤
        bound H0 H1 F

/-- The sole measurability datum missing from the algebraic source bridge if
one is content with the non-decaying unit bound for each branch. -/
def Equation579RetainedConfigurationMapsAEMeasurable
    {d s : ℕ}
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s) : Prop :=
  ∀ (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0),
    AEMeasurable
      (equation579RetainedMoleculeTerm_of_bottomForestSource
        (sources H0 hH0 H1 F hretained)).bridge.configurationMap volume

private theorem initialLinkDistanceFactor_le_one
    (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon separation : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon ≤ 1) :
    initialLinkDistanceFactor convention d epsilon separation ≤ 1 := by
  rcases initialLinkDistanceFactor_satisfies_printed_relation convention d
      epsilon separation with hnear | hfar
  · rw [hnear.2]
  · rw [hfar.2]
    exact Real.rpow_le_one hepsilon hepsilonOne
      (initialLinkUpsilon_pos d).le

private theorem initialLinkFactor_le_one
    {d : ℕ} {molecule : MoleculeData}
    (wellFormed : molecule.WellFormed)
    (labels : NormalizedLineLabeling molecule.incidence)
    (boundary : molecule.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (z : Boltzmann.Configuration d molecule.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon z ≤ 1 := by
  unfold initialLinkFactor
  apply Finset.prod_le_one₀
  · intro link _
    exact (initialLinkDistanceFactor_pos (boundary link) hepsilon).le
  · intro link _
    exact initialLinkDistanceFactor_le_one (boundary link)
      hepsilon.le hepsilonOne

/-- Without new geometry, equation (3.16), probability normalization, and
measurable source maps construct a valid certificate with bound `1` on every
branch.  This is finite but carries no epsilon decay. -/
private noncomputable def equation579RetainedBranchUnitGeometricCertificate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (hmaps : Equation579RetainedConfigurationMapsAEMeasurable sources) :
    Equation579RetainedBranchGeometricIntegralCertificate data sources where
  bound := fun _H0 _H1 _F ↦ 1
  configurationMap_aemeasurable := hmaps
  geometric_lintegral_le := by
    intro H0 hH0 H1 F hretained
    let term := equation579RetainedMoleculeTerm_of_bottomForestSource
      (sources H0 hH0 H1 F hretained)
    calc
      (∫⁻ z : PaperConfiguration d s,
          productDensity data.initialOneParticleDensity
              (paperConfigurationToConfiguration z) *
            ENNReal.ofReal
              (initialLinkFactor term.moleculeWellFormed term.labels
                term.boundary parameters.epsilon
                (term.bridge.configurationMap z)) ∂volume) ≤
          ∫⁻ z : PaperConfiguration d s,
            productDensity data.initialOneParticleDensity
              (paperConfigurationToConfiguration z) ∂volume := by
        apply lintegral_mono
        intro z
        have hfactor : ENNReal.ofReal
              (initialLinkFactor term.moleculeWellFormed term.labels
                term.boundary parameters.epsilon
                (term.bridge.configurationMap z)) ≤ 1 := by
          simpa using ENNReal.ofReal_le_ofReal
            (initialLinkFactor_le_one term.moleculeWellFormed term.labels
              term.boundary parameters.epsilon_positive
                parameters.epsilon_lt_one.le
                  (term.bridge.configurationMap z))
        simpa only [mul_one, one_mul, mul_comm] using
          mul_le_mul_right hfactor
            (productDensity data.initialOneParticleDensity
              (paperConfigurationToConfiguration z))
      _ = ∫⁻ z : Boltzmann.Configuration d s,
          productDensity data.initialOneParticleDensity z ∂volume := by
        rw [(measurePreserving_paperConfigurationToConfiguration d s).lintegral_comp
          (measurable_productDensity
            data.initialOneParticleDensity.measurable_toFun)]
      _ = 1 :=
        lintegral_productDensity_eq_one data.initialOneParticleDensity

/-- The exact geometric integral certificate constructs the existing branch
certificate without changing any carrier or bound. -/
noncomputable def equation579RetainedBranchIntegralCertificate_of_geometric
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (geometric :
      Equation579RetainedBranchGeometricIntegralCertificate data sources) :
    Equation579RetainedBranchIntegralCertificate data sources where
  bound := geometric.bound
  configurationMap_aemeasurable := geometric.configurationMap_aemeasurable
  branch_lintegral_le := by
    intro H0 hH0 H1 F hretained
    simp_rw [ofReal_equation579H0FAZeroRetainedBranchIntegrand_eq_productDensity_mul_initialLinkFactor
      h316 sources H0 hH0 H1 F hretained]
    exact geometric.geometric_lintegral_le H0 hH0 H1 F hretained

/-- Exact Clause C reaches the existing branch certificate precisely after
the same geometric integral and configuration-map measurability data are
supplied for its canonical bottom-forest conversion. -/
noncomputable def
    equation579RetainedBranchIntegralCertificate_of_exactClauseC_of_geometric
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (exactSources : Equation579NonemptyH0ExactClauseCSourceFamily d s)
    (geometric : Equation579RetainedBranchGeometricIntegralCertificate data
      (equation579BottomForestSourcesOfExactClauseC exactSources)) :
    Equation579RetainedBranchIntegralCertificate data
      (equation579BottomForestSourcesOfExactClauseC exactSources) :=
  equation579RetainedBranchIntegralCertificate_of_geometric h316 geometric

/-- The unit construction shows exactly what the committed algebra can
already supply: a genuine retained-branch certificate from measurable source
maps, but no positive power for its finite bound sum. -/
noncomputable def equation579RetainedBranchUnitIntegralCertificate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (hmaps : Equation579RetainedConfigurationMapsAEMeasurable sources) :
    Equation579RetainedBranchIntegralCertificate data sources :=
  equation579RetainedBranchIntegralCertificate_of_geometric h316
    (equation579RetainedBranchUnitGeometricCertificate hmaps)

/-- The literal ENNReal count carried by the unit certificate.  Every
nonempty target, retained carrier, certified output, and exact retained test
is preserved. -/
noncomputable def equation579AllNonemptyH0RetainedBranchCountENNReal
    (s : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
      (fun H0 ↦ H0.1.Nonempty),
    ∑ H1 : PaperLabelSubset s,
      ∑ F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          1
        else 0

/-- The unit certificate's exact finite bound sum is only the retained branch
count.  Exact Clause C and probability normalization alone add no epsilon
power to it. -/
theorem equation579RetainedBranchBoundSum_unitCertificate_eq_count
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (hmaps : Equation579RetainedConfigurationMapsAEMeasurable sources) :
    equation579RetainedBranchBoundSum
        (equation579RetainedBranchUnitIntegralCertificate h316 hmaps) =
      equation579AllNonemptyH0RetainedBranchCountENNReal s := by
  rfl

end

end Boltzmann.Main
