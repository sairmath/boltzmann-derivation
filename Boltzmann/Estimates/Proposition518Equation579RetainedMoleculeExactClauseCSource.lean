module

public import Boltzmann.Estimates.Proposition518Equation579RetainedMoleculeFamilyReduction
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Reduce exact-Clause-C retained sources to bottom-forest sources

## Source map

Definition 3.20(1c) on printed page 31 includes the bottom initial-link
forest of a supplied molecule representative.  Remark 5.13 and equation
(5.34) on printed page 48 permit a representative with consecutive physical
labels.  Equations (5.77)--(5.79) on printed page 55 retain a literal subset
`H1` and a certified Penrose output, while the last step after (5.82) on
printed page 56 absorbs a selected close product into a complete initial-link
factor.  Equation (5.72) on printed page 54 has overlapping non-strict
branches at exact contact.

The existing retained-family reduction asks for a normalized labeled
representative, a deterministic contact convention, and a bottom-forest
proof.  This module removes those three assembly obligations.  A caller
supplies an arbitrary labeled representative together with the explicit
root-label interval needed by Remark 5.13.  The canonical Remark-5.13
normalization changes only the labeling and is related to the input by
`remark513NormalizedRepresentativeIso`, whose molecule-data isomorphism is
the identity.  Consequently the source-exact Definition-3.20 Clause-C bottom
forest transports definitionally.  The equality convention is fixed to
`.near`; away from contact the printed relation already forces the value.

The selected-edge/molecule-link bridge and the inclusion of every actual
remainder-incident physical label in `H1` remain explicit.  They are exactly
the representation data not supplied by Clause C or by the certified
Penrose output.

## Scope boundary

This module does not construct a molecule, root-label interval proof,
selected link subcarrier, selected-edge equivalence, configuration map,
distance equality, or remainder-label inclusion.  It does not turn
`ExactDefinition320ClauseC` into the older layer-cluster Clause-C predicate;
only their common bottom-forest conjunct is used.  The root count is
independent of the ambient paper count `s` and is not identified with `H1`,
`H0`, or any molecule support.

No certified Penrose range is identified with all paper forests.  In
particular this module does not construct the paper's auxiliary `L1`, prove
support equality, surjectivity, a no-isolated condition, or resolve the empty
or singleton retained carriers.  It proves no signed equation (5.79),
complete estimate (5.82), cumulant representation, Proposition 5.18,
epsilon-rate, zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.HardSphere

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Source-facing retained-branch data after removing the constructible
normalization, contact-convention, and bottom-forest fields.

The bridge is deliberately stated for the canonical normalized
representative.  This records the representation change explicitly instead
of silently transporting an arbitrary bridge across a relabeling. -/
structure Equation579RetainedMoleculeExactClauseCSource
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) where
  representative : LabeledMolecule
  rootCount : ℕ
  rootLabels :
    representative.labels.rootLabelSet representative.data.layers =
      Finset.Icc 1 rootCount
  bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
    (d := d) H1 F
      (remark513NormalizedRepresentative
        representative rootCount rootLabels).data
      (remark513NormalizedRepresentative
        representative rootCount rootLabels).wellFormed
      (remark513PhysicalNormalizedLineLabeling
        (remark513NormalizedRepresentative
          representative rootCount rootLabels)
        (remark513NormalizedRepresentative_isNormalized
          representative rootCount rootLabels))
  remainderLabel_mem : ∀
    line : Equation579MoleculeRemainingIncidentLine bridge,
      (remark513NormalizedRepresentative
        representative rootCount rootLabels).labels line.1 ∈ H1.1
  exactClauseC : representative.data.ExactDefinition320ClauseC
    representative.wellFormed

/-- Canonical normalization keeps `MoleculeData` and its well-formedness
proof definitionally unchanged, so the common bottom-forest conjunct of the
source-exact Clause C is the required normalized-representative forest. -/
private theorem
    equation579RetainedMoleculeExactClauseCSource_bottomForest
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    (source : Equation579RetainedMoleculeExactClauseCSource
      (d := d) H1 F) :
    (remark513NormalizedRepresentative source.representative
        source.rootCount source.rootLabels).data.BottomInitialLinkGraphIsForest
      (remark513NormalizedRepresentative source.representative
        source.rootCount source.rootLabels).wellFormed := by
  change source.representative.data.BottomInitialLinkGraphIsForest
    source.representative.wellFormed
  exact source.exactClauseC.2

/-- Assemble the existing retained bottom-forest source by canonical
normalization, the `.near` contact convention, and the exact-Clause-C bottom
forest.  The explicit selected-link bridge and remainder-label inclusion are
preserved byte-for-byte as dependent fields. -/
noncomputable def
    equation579RetainedMoleculeBottomForestSource_of_exactClauseCSource
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}}
    (source : Equation579RetainedMoleculeExactClauseCSource
      (d := d) H1 F) :
    Equation579RetainedMoleculeBottomForestSource (d := d) H1 F where
  representative := remark513NormalizedRepresentative source.representative
    source.rootCount source.rootLabels
  normalized := remark513NormalizedRepresentative_isNormalized
    source.representative source.rootCount source.rootLabels
  bridge := source.bridge
  boundary := fun _link ↦ .near
  remainderLabel_mem := source.remainderLabel_mem
  bottomForest :=
    equation579RetainedMoleculeExactClauseCSource_bottomForest source

end

end Boltzmann.Estimates
