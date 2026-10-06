module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedTensorMoleculeAggregate
public import Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingBottomForestReduction
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates

/-!
# Reduce retained molecule families to source-facing data

## Source map

Definition 3.20(1c) on printed page 31 makes the complete bottom
initial-link multigraph of a molecule representative a forest.  Equation
(5.79) on printed page 55 indexes the retained contribution by a literal
subset `H1` and a certified Penrose output `F`.  The last step around (5.82)
on printed page 56 absorbs the selected factors into a complete molecule
initial-link factor.

The aggregate consumers already use an `Equation579RetainedMoleculeTerm`
whose endpoint-forest realization has been assembled in advance.  This
module replaces that derived premise by a source-facing record containing:

* a `LabeledMolecule` and a supplied Remark-5.13 normalized label set;
* the explicit selected-Penrose-edge/molecule-link representation bridge;
* a boundary convention on every molecule link;
* inclusion of every actual remainder-incident physical line label in the
  literal retained carrier `H1`; and
* the bottom initial-link forest from Definition 3.20(1c).

The Clause-C constructor extracts only its bottom-forest conjunct.  A caller
holding a full Definition-3.20 representative may project its Clause-C field
before using that constructor; the unrelated representative clauses are not
part of this API.  Internally, physical-label injectivity turns the
remainder-label inclusion into the incident-line embedding required by the
bottom-forest reduction.  The resulting retained term feeds the
tensor-retaining aggregate theorem without changing its native
restricted-coverage premise or its single `parameters.epsilon`.

## Scope boundary

Every branch of the dependent source family remains caller supplied.  This
module does not choose a molecule, normalized label set, bridge, boundary, or
remainder-label proof.  It does not identify the certified Penrose range with
all paper forests, construct the paper's auxiliary `L1`, prove incident
support surjectivity or a no-isolated condition, or identify `H`, `H0`, and
`H1`.  Empty and singleton retained carriers remain governed by the explicit
inclusion and bottom-forest premises.

The final theorem also keeps the native coverage inequalities explicit.  It
does not assume equation (3.16), identify the native initial-density tensor
with the printed `f^A(0)` tensor, restore the full signed formula (5.79), prove
complete (5.82), construct a cumulant representation, prove Proposition
5.18, supply the missing `B0` estimate, prove the zero-time bound, or prove
Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.HardSphere
  MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Source-facing data sufficient to build one exact retained molecule term
from the Definition-3.20 bottom forest. -/
structure Equation579RetainedMoleculeBottomForestSource
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) where
  representative : LabeledMolecule
  normalized : Remark513NormalizedLabelSet representative
  bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
    (d := d) H1 F representative.data representative.wellFormed
      (remark513PhysicalNormalizedLineLabeling representative normalized)
  boundary : representative.data.incidence.Link →
    InitialLinkBoundaryConvention
  remainderLabel_mem : ∀
    line : Equation579MoleculeRemainingIncidentLine bridge,
      representative.labels line.1 ∈ H1.1
  bottomForest : representative.data.BottomInitialLinkGraphIsForest
    representative.wellFormed

/-- Definition 3.20(1c) supplies the bottom-forest field of one source-facing
retained branch.  Its layer-cluster-forest conjunct is preserved in the
premise but is not used by this base-layer reduction. -/
noncomputable def equation579RetainedMoleculeBottomForestSource_of_clauseC
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    (representative : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet representative)
    (bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
      (d := d) H1 F representative.data representative.wellFormed
        (remark513PhysicalNormalizedLineLabeling representative normalized))
    (boundary : representative.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (remainderLabel_mem : ∀
      line : Equation579MoleculeRemainingIncidentLine bridge,
        representative.labels line.1 ∈ H1.1)
    (hClauseC : representative.data.Definition320ClauseC
      representative.wellFormed) :
    Equation579RetainedMoleculeBottomForestSource (d := d) H1 F where
  representative := representative
  normalized := normalized
  bridge := bridge
  boundary := boundary
  remainderLabel_mem := remainderLabel_mem
  bottomForest := hClauseC.2

/-- Physical labels restrict to the exact injection from remainder-incident
lines into the literal retained carrier.  Only inclusion, not surjectivity,
is used. -/
private def equation579RetainedMoleculeIncidentLineEmbedding
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    (source : Equation579RetainedMoleculeBottomForestSource
      (d := d) H1 F) :
    Equation579MoleculeRemainingIncidentLine source.bridge ↪
      {label : ℕ // label ∈ H1.1} where
  toFun line := ⟨source.representative.labels line.1,
    source.remainderLabel_mem line⟩
  inj' := by
    intro first second same
    apply Subtype.ext
    apply source.representative.labels.injective
    exact congrArg Subtype.val same

/-- Convert the source-facing fields into the exact retained molecule term
consumed by the aggregate theorems. -/
noncomputable def equation579RetainedMoleculeTerm_of_bottomForestSource
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    (source : Equation579RetainedMoleculeBottomForestSource
      (d := d) H1 F) :
    Equation579RetainedMoleculeTerm (d := d) H1 F where
  molecule := source.representative.data
  moleculeWellFormed := source.representative.wellFormed
  labels := remark513PhysicalNormalizedLineLabeling
    source.representative source.normalized
  bridge := source.bridge
  boundary := source.boundary
  endpointForest :=
    equation579MoleculeRemainingEndpointForestRealization_of_bottomInitialLinkForest
      source.bridge
        (equation579RetainedMoleculeIncidentLineEmbedding source)
        source.bottomForest

/-- Convert a dependent family of source-facing branch data to the exact
dependent retained-term family used internally by the aggregate theorem. -/
private noncomputable def
    equation579RetainedMoleculeFamily_of_bottomForestSources
    {d s : ℕ} (H0 : PaperLabelSubset s)
    (sources : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeBottomForestSource (d := d) H1 F) :
    (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F :=
  fun H1 F hH0 ↦
    equation579RetainedMoleculeTerm_of_bottomForestSource
      (sources H1 F hH0)

/-- The tensor-retaining aggregate closes from source-facing
Definition-3.20 data and native restricted-coverage bounds. -/
theorem
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_bottomForestSources_of_coverage
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (sources : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeBottomForestSource (d := d) H1 F)
    (hcoverage : ∀ (H1 : PaperLabelSubset s)
        (hH1 : H1.1 ⊆ H0.1),
        ∀ (zH0 : LabelConfiguration d H0.1),
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
        equation579H0TensorMoleculeInitialLinkFactorSum
          data H H0 hH
            (fun H1 F hH0 ↦
              equation579RetainedMoleculeTerm_of_bottomForestSource
                (sources H1 F hH0)) z := by
  exact
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_coverage
      data H H0 hH
        (equation579RetainedMoleculeFamily_of_bottomForestSources H0 sources)
        hcoverage

end

end Boltzmann.Estimates
