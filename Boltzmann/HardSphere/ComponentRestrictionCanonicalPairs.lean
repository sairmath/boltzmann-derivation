module

public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Literal physical possible pairs under complete-component restriction

Locked source: Definitions 3.1--3.11, printed pages 25--29, and the COMPLETE
Proposition 5.10 context, pages 41--47, especially the possible-edge carrier
in proof part 1 and physical label ordering in part 4 on page 46.

A proper restriction keeps the original, possibly sparse physical labels.
It is not a full-label [N] base. The labeled possible-overlap carrier below
therefore retains the literal canonical raw-edge pair and distinct complete
component owners on an arbitrary labeled molecule. Its full-base bridge is
the identity. Actual restriction gives an equivalence with the independently
specified original fiber where BOTH raw edges survive, not just the pairs
that already support O-atoms. No label compression, selected-set coverage,
alignment, order-preservation or dynamics hypothesis is added to the
canonical restriction consumer. The generic lemma states its primitive
label-map premise explicitly; the canonical consumer discharges it.

This file does not compare serial edge positions, selection algorithms,
AL-prime regimes, physical multipliers or operators. In a C-molecule the
complete components are precisely its clusters; the general labeled helper
retains complete components and does not claim that for arbitrary O-molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The original possible-overlap predicate, without imposing that the
literal physical labels exhaust an initial segment. -/
abbrev Definition510LabeledPossibleOverlap (M : LabeledMolecule) :=
  {pair : Definition57CanonicalJoinableEdgePair M //
    M.data.incidence.moleculeComponentOfEdge pair.1.1 ≠
      M.data.incidence.moleculeComponentOfEdge pair.1.2}

/-- The generalized label carrier is literally the existing physical
possible-overlap carrier on every original full base. -/
def definition510LabeledPossibleOverlapEquivFullBase
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell) :
    Definition510LabeledPossibleOverlap (definition510BaseLabeledMolecule base) ≃
      Definition510PossibleOverlap base := Equiv.refl _

variable {source target : LabeledMolecule}
    {components : Finset source.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.data target.data components)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) = source.labels line.1)

include labels in
/-- The exact decoded raw edge lies on the same physically labeled line. -/
theorem componentRestriction_edgeLabel_source (edge : target.data.incidence.Edge) :
    target.labels (target.data.incidence.lineOfEdge edge) =
      source.labels (source.data.incidence.lineOfEdge
        (restriction.edgeEquiv.symm edge).1) := by
  have hline := restriction.lineOfEdge_map (restriction.edgeEquiv.symm edge)
  rw [restriction.edgeEquiv.apply_symm_apply] at hline
  rw [hline, labels]
  rfl

/-- All local canonical raw-edge pairs correspond to exactly those original
canonical pairs whose two edges survive. Orientation uses original labels. -/
def definition57CanonicalPairEquivSelectedSource :
    Definition57CanonicalJoinableEdgePair target ≃
      {pair : Definition57CanonicalJoinableEdgePair source //
        pair.1.1 ∈ source.data.edgesInMoleculeComponents components ∧
        pair.1.2 ∈ source.data.edgesInMoleculeComponents components} where
  toFun pair :=
    ⟨⟨((restriction.edgeEquiv.symm pair.1.1).1,
        (restriction.edgeEquiv.symm pair.1.2).1), by
      rw [← componentRestriction_edgeLabel_source restriction labels pair.1.1,
        ← componentRestriction_edgeLabel_source restriction labels pair.1.2]
      exact pair.2⟩,
      (restriction.edgeEquiv.symm pair.1.1).2,
      (restriction.edgeEquiv.symm pair.1.2).2⟩
  invFun pair :=
    ⟨(restriction.edgeEquiv ⟨pair.1.1.1, pair.2.1⟩,
      restriction.edgeEquiv ⟨pair.1.1.2, pair.2.2⟩), by
      rw [componentRestriction_edgeLabel_source restriction labels,
        componentRestriction_edgeLabel_source restriction labels]
      simpa only [Equiv.symm_apply_apply] using pair.1.2⟩
  left_inv pair := by
    apply Subtype.ext
    apply Prod.ext
    · exact restriction.edgeEquiv.apply_symm_apply pair.1.1
    · exact restriction.edgeEquiv.apply_symm_apply pair.1.2
  right_inv pair := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        (restriction.edgeEquiv.symm_apply_apply ⟨pair.1.1.1, pair.2.1⟩)
    · exact congrArg Subtype.val
        (restriction.edgeEquiv.symm_apply_apply ⟨pair.1.1.2, pair.2.2⟩)

/-- The source-facing pair reader preserves BOTH original raw edge identities. -/
theorem definition57CanonicalPairEquivSelectedSource_val
    (pair : Definition57CanonicalJoinableEdgePair target) :
    (definition57CanonicalPairEquivSelectedSource restriction labels pair).1.1 =
      ((restriction.edgeEquiv.symm pair.1.1).1,
        (restriction.edgeEquiv.symm pair.1.2).1) := rfl

/-- Distinct complete-component owners are equivalent under the actual
edge decoder, not inferred merely from a label or cardinality comparison. -/
theorem componentRestriction_edgeComponents_ne_iff
    (first second : target.data.incidence.Edge) :
    target.data.incidence.moleculeComponentOfEdge first ≠
        target.data.incidence.moleculeComponentOfEdge second ↔
      source.data.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm first).1 ≠
        source.data.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm second).1 := by
  constructor
  · intro htarget hsource
    apply htarget
    apply restriction.moleculeComponentEquivSelectedSource.injective
    apply Subtype.ext
    rw [restriction.moleculeComponentEquivSelectedSource_moleculeComponentOfEdge,
      restriction.moleculeComponentEquivSelectedSource_moleculeComponentOfEdge]
    exact hsource
  · intro hsource htarget
    apply hsource
    have heq := congrArg
      (fun component => (restriction.moleculeComponentEquivSelectedSource component).1)
      htarget
    simpa only
      [restriction.moleculeComponentEquivSelectedSource_moleculeComponentOfEdge] using heq

/-- Restrict the all-pair equivalence by the independently proved exact
different-component condition. Every possible pair is retained, not just
the realized O-atom pairs. -/
def definition510LabeledPossibleOverlapEquivSelectedSource :
    Definition510LabeledPossibleOverlap target ≃
      {overlap : Definition510LabeledPossibleOverlap source //
        overlap.1.1.1 ∈ source.data.edgesInMoleculeComponents components ∧
        overlap.1.1.2 ∈ source.data.edgesInMoleculeComponents components} where
  toFun overlap :=
    ⟨⟨(definition57CanonicalPairEquivSelectedSource restriction labels overlap.1).1,
      (componentRestriction_edgeComponents_ne_iff restriction
        overlap.1.1.1 overlap.1.1.2).mp overlap.2⟩,
      (definition57CanonicalPairEquivSelectedSource restriction labels overlap.1).2⟩
  invFun overlap := by
    let pair := (definition57CanonicalPairEquivSelectedSource restriction labels).symm
      ⟨overlap.1.1, overlap.2⟩
    refine ⟨pair, (componentRestriction_edgeComponents_ne_iff restriction
      pair.1.1 pair.1.2).mpr ?_⟩
    change source.data.incidence.moleculeComponentOfEdge
        (restriction.edgeEquiv.symm
          (restriction.edgeEquiv ⟨overlap.1.1.1.1, overlap.2.1⟩)).1 ≠
      source.data.incidence.moleculeComponentOfEdge
        (restriction.edgeEquiv.symm
          (restriction.edgeEquiv ⟨overlap.1.1.1.2, overlap.2.2⟩)).1
    simpa only [Equiv.symm_apply_apply] using overlap.1.2
  left_inv overlap := by
    apply Subtype.ext
    exact (definition57CanonicalPairEquivSelectedSource restriction labels).symm_apply_apply
      overlap.1
  right_inv overlap := by
    have hpair := congrArg Subtype.val
      ((definition57CanonicalPairEquivSelectedSource restriction labels).apply_symm_apply
        ⟨overlap.1.1, overlap.2⟩)
    exact Subtype.ext (Subtype.ext hpair)

/-- Both raw edges of each source possible overlap are the genuine selected
source edges. This is stronger than preserving only component owners. -/
theorem definition510LabeledPossibleOverlapEquivSelectedSource_val
    (overlap : Definition510LabeledPossibleOverlap target) :
    (definition510LabeledPossibleOverlapEquivSelectedSource restriction labels overlap).1.1.1 =
      ((restriction.edgeEquiv.symm overlap.1.1.1).1,
        (restriction.edgeEquiv.symm overlap.1.1.2).1) := rfl

/-- For the actually constructed labeled component restriction of an original
full C-base, the local possible pairs are exactly its ORIGINAL possible
overlaps with both endpoints retained. No compressed labels or extra
label-map/alignment/coverage premise is supplied. -/
def definition510CanonicalRestrictionPossibleOverlapEquiv
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    Definition510LabeledPossibleOverlap
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          (definition510BaseLabeledMolecule base) selected) ≃
      {overlap : Definition510PossibleOverlap base //
        overlap.firstEdge ∈ base.1.data.edgesInMoleculeComponents selected ∧
        overlap.secondEdge ∈ base.1.data.edgesInMoleculeComponents selected} := by
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510LabeledPossibleOverlapEquivSelectedSource realization
    (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected line)

end

end Boltzmann.HardSphere
