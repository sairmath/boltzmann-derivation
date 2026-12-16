module

public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.DisjointUnion
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Actual one-layer disjoint-union carriers for equation (5.14)

Definition 5.7(2b) uses a disconnected union of one-layer labeled molecules.
The preliminary equation-(5.14) interface leaves that union as an abstract
predicate.  This file instantiates its binary carrier by the genuine finite
coproduct `LabeledMolecule.disjointUnion`.

The two source one-layer equalities prove the required equality of complete
layer bounds.  The output keeps the canonical additive raw line names, and
its normalized configuration splits into the left and right normalized
configuration carriers in the same order.  The coordinate formulas below
tie that split directly to the raw line coproduct equivalence.

This is only the carrier realization of a binary disconnected union.  It does
not assert that the associated transport, the truncated multiplier, the
allowed-prime multiplier, or the artificial Penrose operator respects this
union, and hence does not yet prove the operator identity in equation (5.14).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Two Definition-5.7 one-layer molecules at the same physical layer have
literally equal complete layer bounds. -/
theorem definition57OneLayerDisjointUnion_bounds_eq
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell) :
    left.molecule.data.layers.bounds =
      right.molecule.data.layers.bounds := by
  cases hleft : left.molecule.data.layers.bounds with
  | mk leftLo leftHi leftNonempty =>
      cases hright : right.molecule.data.layers.bounds with
      | mk rightLo rightHi rightNonempty =>
          have leftLo_eq : leftLo = ell := by
            simpa [hleft] using left.lowestLayer_eq
          have leftHi_eq : leftHi = ell := by
            simpa [hleft] using left.highestLayer_eq
          have rightLo_eq : rightLo = ell := by
            simpa [hright] using right.lowestLayer_eq
          have rightHi_eq : rightHi = ell := by
            simpa [hright] using right.highestLayer_eq
          subst leftLo
          subst leftHi
          subst rightLo
          subst rightHi
          rfl

/-- The genuine binary disjoint union of two one-layer labeled molecules.
Label-set disjointness is exactly the cross-summand injectivity premise of
`LabeledMolecule.disjointUnion`; no labels are renamed or identified. -/
abbrev definition57OneLayerDisjointUnion
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    Definition57OneLayerMolecule ell where
  molecule := LabeledMolecule.disjointUnion left.molecule right.molecule
    (definition57OneLayerDisjointUnion_bounds_eq left right) labelsDisjoint
  layer_positive := left.layer_positive
  lowestLayer_eq := left.lowestLayer_eq
  highestLayer_eq := left.highestLayer_eq

/-- Exact raw line-carrier bridge from the sum of the two source line
carriers to the canonical additive line carrier of their genuine union. -/
def definition57OneLayerDisjointUnionLineEquiv
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    left.molecule.data.incidence.Line ⊕
        right.molecule.data.incidence.Line ≃
      (definition57OneLayerDisjointUnion left right
        labelsDisjoint).molecule.data.incidence.Line :=
  RawIncidence.disjointUnionLineEquiv left.molecule.data.incidence
    right.molecule.data.incidence

/-- The raw line bridge sends a left source line to the literal left
injection in the union. -/
@[simp]
theorem definition57OneLayerDisjointUnionLineEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : left.molecule.data.incidence.Line) :
    definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
        (.inl line) =
      RawIncidence.inlLine left.molecule.data.incidence
        right.molecule.data.incidence line :=
  rfl

/-- The raw line bridge sends a right source line to the literal right
injection in the union. -/
@[simp]
theorem definition57OneLayerDisjointUnionLineEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : right.molecule.data.incidence.Line) :
    definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
        (.inr line) =
      RawIncidence.inrLine left.molecule.data.incidence
        right.molecule.data.incidence line :=
  rfl

/-- Split a normalized configuration of the genuine union into its left and
right normalized configuration blocks.  The direction is
`union configuration ≃ left configuration × right configuration`. -/
def definition57OneLayerDisjointUnionConfigurationEquiv
    (d : ℕ) {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    Boltzmann.Configuration d
        (definition57OneLayerDisjointUnion left right
          labelsDisjoint).molecule.data.incidence.lineCount ≃
      Boltzmann.Configuration d left.molecule.data.incidence.lineCount ×
        Boltzmann.Configuration d right.molecule.data.incidence.lineCount :=
  (Boltzmann.Statistical.configurationAppendEquiv d
    left.molecule.data.incidence.lineCount
    right.molecule.data.incidence.lineCount).symm

/-- The forward configuration split reads a left coordinate at the canonical
left additive index. -/
@[simp]
theorem definition57OneLayerDisjointUnionConfigurationEquiv_apply_left
    (d : ℕ) {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (z : Boltzmann.Configuration d
      (definition57OneLayerDisjointUnion left right
        labelsDisjoint).molecule.data.incidence.lineCount)
    (line : left.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionConfigurationEquiv d left right
      labelsDisjoint z).1 (Identity.equivFin line) =
      z (Identity.equivFin
        (definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
          (.inl line))) := by
  rfl

/-- The forward configuration split reads a right coordinate at the
canonical right additive index. -/
@[simp]
theorem definition57OneLayerDisjointUnionConfigurationEquiv_apply_right
    (d : ℕ) {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (z : Boltzmann.Configuration d
      (definition57OneLayerDisjointUnion left right
        labelsDisjoint).molecule.data.incidence.lineCount)
    (line : right.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionConfigurationEquiv d left right
      labelsDisjoint z).2 (Identity.equivFin line) =
      z (Identity.equivFin
        (definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
          (.inr line))) := by
  rfl

/-- The inverse configuration split places every left source coordinate at
the union line selected by the raw line bridge. -/
@[simp]
theorem definition57OneLayerDisjointUnionConfigurationEquiv_symm_apply_left
    (d : ℕ) {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (parts :
      Boltzmann.Configuration d left.molecule.data.incidence.lineCount ×
        Boltzmann.Configuration d right.molecule.data.incidence.lineCount)
    (line : left.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionConfigurationEquiv d left right
      labelsDisjoint).symm parts
        (Identity.equivFin
          (definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
            (.inl line))) =
      parts.1 (Identity.equivFin line) := by
  change Boltzmann.Statistical.appendConfiguration parts.1 parts.2
      (Fin.castAdd right.molecule.data.incidence.lineCount
        (Identity.equivFin line)) =
    parts.1 (Identity.equivFin line)
  exact Boltzmann.Statistical.appendConfiguration_castAdd parts.1 parts.2
    (Identity.equivFin line)

/-- The inverse configuration split places every right source coordinate at
the union line selected by the raw line bridge. -/
@[simp]
theorem definition57OneLayerDisjointUnionConfigurationEquiv_symm_apply_right
    (d : ℕ) {ell : ℕ}
    (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (parts :
      Boltzmann.Configuration d left.molecule.data.incidence.lineCount ×
        Boltzmann.Configuration d right.molecule.data.incidence.lineCount)
    (line : right.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionConfigurationEquiv d left right
      labelsDisjoint).symm parts
        (Identity.equivFin
          (definition57OneLayerDisjointUnionLineEquiv left right labelsDisjoint
            (.inr line))) =
      parts.2 (Identity.equivFin line) := by
  change Boltzmann.Statistical.appendConfiguration parts.1 parts.2
      (Fin.natAdd left.molecule.data.incidence.lineCount
        (Identity.equivFin line)) =
    parts.2 (Identity.equivFin line)
  exact Boltzmann.Statistical.appendConfiguration_natAdd parts.1 parts.2
    (Identity.equivFin line)

end

end Boltzmann.HardSphere
