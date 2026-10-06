module

public import Boltzmann.Molecule.ComponentRestrictionEdgeOrder
public import Boltzmann.HardSphere.ComponentRestrictionCanonicalPairs

/-!
# Physical possible-overlap order on literal component restrictions

The physical key is the same four-coordinate lexicographic key used in
Proposition 5.10, proof part 4, page 46: first label, second label, first
bottom-to-top edge position, second bottom-to-top edge position. The labels
on a proper component restriction may be sparse. They are never compressed
into a new full-label base, and both endpoints remain literal raw edges.

The actual canonical restriction consumer discharges the primitive label-map
law by inherited labeling. Exact edge-position transport is supplied by the
same `ComponentRestrictionRealization` that supplies the pair decoder. No
alignment, coverage, or order-preservation premise is added. The direction is
`descendant < ancestor`, and the full-base bridge is definitionally the
existing physical key. This establishes neither selection-algorithm nor
root-priority, AL-prime, multiplier, or operator transport.

No second global order instance is installed on the generalized carrier:
at a full base it is literally the existing possible-overlap carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The paper's exact four-coordinate key on every labeled molecule,
including a proper component restriction with sparse physical labels. -/
def definition510LabeledPossibleOverlapOrderKey
    (M : LabeledMolecule) (overlap : Definition510LabeledPossibleOverlap M) :
    Definition510PossibleOverlapOrderKey :=
  toLex
    (M.labels (M.data.incidence.lineOfEdge overlap.1.1.1),
      toLex
        (M.labels (M.data.incidence.lineOfEdge overlap.1.1.2),
          toLex
            (M.wellFormed.linePathWellFormed.edgePosition overlap.1.1.1,
              M.wellFormed.linePathWellFormed.edgePosition overlap.1.1.2)))

/-- At an original full base, the generalized key agrees literally with
the existing physical key through the identity carrier equivalence. -/
@[simp]
theorem definition510LabeledPossibleOverlapOrderKey_fullBase
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510LabeledPossibleOverlap
      (definition510BaseLabeledMolecule base)) :
    definition510LabeledPossibleOverlapOrderKey
        (definition510BaseLabeledMolecule base) overlap =
      definition510PossibleOverlapOrderKey base
        (definition510LabeledPossibleOverlapEquivFullBase base overlap) := rfl

/-- The physical strict order is read from the exact four-coordinate key;
this relation does not impose an alternative global instance. -/
def Definition510LabeledPossibleOverlapPrecedes (M : LabeledMolecule)
    (lower upper : Definition510LabeledPossibleOverlap M) : Prop :=
  definition510LabeledPossibleOverlapOrderKey M lower <
    definition510LabeledPossibleOverlapOrderKey M upper

/-- The generalized relation is literally the existing full-base physical
order after the identity possible-overlap carrier bridge. -/
theorem definition510LabeledPossibleOverlapPrecedes_fullBase_iff
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (lower upper : Definition510LabeledPossibleOverlap
      (definition510BaseLabeledMolecule base)) :
    Definition510LabeledPossibleOverlapPrecedes
        (definition510BaseLabeledMolecule base) lower upper ↔
      definition510LabeledPossibleOverlapEquivFullBase base lower <
        definition510LabeledPossibleOverlapEquivFullBase base upper := Iff.rfl

variable {source target : LabeledMolecule}
    {components : Finset source.data.incidence.MoleculeComponent}

/-- The literal restriction decoder preserves all four physical order
coordinates. The only extra generic premise is the primitive label-map law,
not a hypothesis about possible-pair alignment or ordering. -/
theorem definition510LabeledPossibleOverlapOrderKey_eq_selectedSource
    (restriction : ComponentRestrictionRealization source.data target.data components)
    (labels : ∀ line,
      target.labels (restriction.lineEquiv line) = source.labels line.1)
    (overlap : Definition510LabeledPossibleOverlap target) :
    definition510LabeledPossibleOverlapOrderKey target overlap =
      definition510LabeledPossibleOverlapOrderKey source
        (definition510LabeledPossibleOverlapEquivSelectedSource
          restriction labels overlap).1 := by
  change
    toLex
        (target.labels (target.data.incidence.lineOfEdge overlap.1.1.1),
          toLex
            (target.labels (target.data.incidence.lineOfEdge overlap.1.1.2),
              toLex
                (target.wellFormed.linePathWellFormed.edgePosition overlap.1.1.1,
                  target.wellFormed.linePathWellFormed.edgePosition
                    overlap.1.1.2))) =
      toLex
        (source.labels (source.data.incidence.lineOfEdge
            (restriction.edgeEquiv.symm overlap.1.1.1).1),
          toLex
            (source.labels (source.data.incidence.lineOfEdge
                (restriction.edgeEquiv.symm overlap.1.1.2).1),
              toLex
                (source.wellFormed.linePathWellFormed.edgePosition
                    (restriction.edgeEquiv.symm overlap.1.1.1).1,
                  source.wellFormed.linePathWellFormed.edgePosition
                    (restriction.edgeEquiv.symm overlap.1.1.2).1)))
  apply congrArg toLex
  apply Prod.ext
  · exact componentRestriction_edgeLabel_source restriction labels overlap.1.1.1
  · apply congrArg toLex
    apply Prod.ext
    · exact componentRestriction_edgeLabel_source restriction labels overlap.1.1.2
    · apply congrArg toLex
      exact Prod.ext (restriction.edgePosition_eq_source overlap.1.1.1)
        (restriction.edgePosition_eq_source overlap.1.1.2)

/-- The actual all-possible-pair decoder preserves and reflects strict
physical order, not only cardinalities or component endpoints. -/
theorem definition510LabeledPossibleOverlapPrecedes_iff_selectedSource
    (restriction : ComponentRestrictionRealization source.data target.data components)
    (labels : ∀ line,
      target.labels (restriction.lineEquiv line) = source.labels line.1)
    (lower upper : Definition510LabeledPossibleOverlap target) :
    Definition510LabeledPossibleOverlapPrecedes target lower upper ↔
      Definition510LabeledPossibleOverlapPrecedes source
        (definition510LabeledPossibleOverlapEquivSelectedSource
          restriction labels lower).1
        (definition510LabeledPossibleOverlapEquivSelectedSource
          restriction labels upper).1 := by
  unfold Definition510LabeledPossibleOverlapPrecedes
  rw [definition510LabeledPossibleOverlapOrderKey_eq_selectedSource
      restriction labels lower,
    definition510LabeledPossibleOverlapOrderKey_eq_selectedSource
      restriction labels upper]

/-- The canonically constructed restriction inherits exactly the original
full-base order key. Its actual label map and exact edge positions discharge
all transport obligations, with no additional alignment or coverage premise. -/
theorem definition510CanonicalRestrictionPossibleOverlapOrderKey_eq
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (overlap : Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) :
    definition510LabeledPossibleOverlapOrderKey
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          (definition510BaseLabeledMolecule base) selected) overlap =
      definition510PossibleOverlapOrderKey base
        (definition510CanonicalRestrictionPossibleOverlapEquiv
          base selected overlap).1 := by
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510LabeledPossibleOverlapOrderKey_eq_selectedSource realization
    (source := definition510BaseLabeledMolecule base)
    (target := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected)
    (components := selected)
    (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected line) overlap

/-- On every actual canonical component restriction, the generalized local
physical order is exactly the existing order on the original possible pairs
with both edges retained. -/
theorem definition510CanonicalRestrictionPossibleOverlapPrecedes_iff
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (lower upper : Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) :
    Definition510LabeledPossibleOverlapPrecedes
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          (definition510BaseLabeledMolecule base) selected) lower upper ↔
      (definition510CanonicalRestrictionPossibleOverlapEquiv
          base selected lower).1 <
        (definition510CanonicalRestrictionPossibleOverlapEquiv
          base selected upper).1 := by
  unfold Definition510LabeledPossibleOverlapPrecedes
  rw [definition510PossibleOverlap_lt_iff_key_lt,
    definition510CanonicalRestrictionPossibleOverlapOrderKey_eq,
    definition510CanonicalRestrictionPossibleOverlapOrderKey_eq]

end

end Boltzmann.HardSphere
