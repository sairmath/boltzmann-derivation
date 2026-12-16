module

public import Boltzmann.HardSphere.ComponentRestrictionPossibleOverlapOrder
public import Boltzmann.HardSphere.ComponentRestrictionExternalRoots

/-!
# Explicit physical orders for sparse-label restriction carriers

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed pages
41--47, especially the physical label and descendant-before-ancestor order
in proof part 4 on page 46. The key is proved injective on actual raw edge
pairs, not assumed so that an arbitrary finite-carrier order can be used.

These orders are explicit definitions, NOT new global instances. In
particular the generalized overlap carrier is definitionally the old
carrier at a full base, and its order there agrees with the existing order.
Root lines are ordered by their literal physical labels, never by their
finite line names. Actual restriction gives an ordered equivalence to the
surviving ORIGINAL roots. No selection or forbidden-set naturality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The original labels and exact serial positions determine both raw edges. -/
theorem definition510LabeledPossibleOverlapOrderKey_injective (M : LabeledMolecule) :
    Function.Injective (definition510LabeledPossibleOverlapOrderKey M) := by
  intro first second hkey
  have hfirstLabel := congrArg Definition510PossibleOverlapOrderKey.firstLabel hkey
  have hsecondLabel := congrArg Definition510PossibleOverlapOrderKey.secondLabel hkey
  have hfirstPosition := congrArg Definition510PossibleOverlapOrderKey.firstPosition hkey
  have hsecondPosition := congrArg Definition510PossibleOverlapOrderKey.secondPosition hkey
  change M.labels (M.data.incidence.lineOfEdge first.1.1.1) =
    M.labels (M.data.incidence.lineOfEdge second.1.1.1) at hfirstLabel
  change M.labels (M.data.incidence.lineOfEdge first.1.1.2) =
    M.labels (M.data.incidence.lineOfEdge second.1.1.2) at hsecondLabel
  change M.wellFormed.linePathWellFormed.edgePosition first.1.1.1 =
    M.wellFormed.linePathWellFormed.edgePosition second.1.1.1 at hfirstPosition
  change M.wellFormed.linePathWellFormed.edgePosition first.1.1.2 =
    M.wellFormed.linePathWellFormed.edgePosition second.1.1.2 at hsecondPosition
  have hfirst := M.wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
    (M.labels.injective hfirstLabel) hfirstPosition
  have hsecond := M.wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
    (M.labels.injective hsecondLabel) hsecondPosition
  exact Subtype.ext (Subtype.ext (Prod.ext hfirst hsecond))

/-- An explicit, non-global instance value for the physical possible-pair order. -/
@[reducible]
def definition510LabeledPossibleOverlapLinearOrder (M : LabeledMolecule) :
    LinearOrder (Definition510LabeledPossibleOverlap M) :=
  LinearOrder.lift' (definition510LabeledPossibleOverlapOrderKey M)
    (definition510LabeledPossibleOverlapOrderKey_injective M)

/-- The explicit order uses exactly the already proved physical-key relation. -/
theorem definition510LabeledPossibleOverlapLinearOrder_lt_iff
    (M : LabeledMolecule) (first second : Definition510LabeledPossibleOverlap M) :
    letI := definition510LabeledPossibleOverlapLinearOrder M
    first < second ↔ Definition510LabeledPossibleOverlapPrecedes M first second :=
  Iff.rfl

/-- No alternate order is introduced at an original full base. -/
theorem definition510LabeledPossibleOverlapLinearOrder_fullBase
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell) :
    definition510LabeledPossibleOverlapLinearOrder
        (definition510BaseLabeledMolecule base) =
      definition510PossibleOverlapLinearOrder base := rfl

/-- The ALL-pair decoder is an ordered equivalence for the explicit physical
orders. Its range is the independent fiber where both raw edges survive. -/
def definition510RestrictionPossibleOverlapOrderIso
    {source target : LabeledMolecule}
    {components : Finset source.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.data target.data components)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) = source.labels line.1) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    Definition510LabeledPossibleOverlap target ≃o
      {overlap : Definition510LabeledPossibleOverlap source //
        overlap.1.1.1 ∈ source.data.edgesInMoleculeComponents components ∧
        overlap.1.1.2 ∈ source.data.edgesInMoleculeComponents components} := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  refine
    { toEquiv := definition510LabeledPossibleOverlapEquivSelectedSource restriction labels
      map_rel_iff' := ?_ }
  intro first second
  change definition510LabeledPossibleOverlapOrderKey source
        (definition510LabeledPossibleOverlapEquivSelectedSource restriction labels first).1 ≤
      definition510LabeledPossibleOverlapOrderKey source
        (definition510LabeledPossibleOverlapEquivSelectedSource restriction labels second).1 ↔
    definition510LabeledPossibleOverlapOrderKey target first ≤
      definition510LabeledPossibleOverlapOrderKey target second
  rw [definition510LabeledPossibleOverlapOrderKey_eq_selectedSource restriction labels first,
    definition510LabeledPossibleOverlapOrderKey_eq_selectedSource restriction labels second]

/-- The external physical root order is induced by actual numeric labels. -/
@[reducible]
def definition510ExternalRootLineLinearOrder (M : LabeledMolecule) (s : ℕ) :
    LinearOrder (Definition510ExternalRootLine M s) :=
  LinearOrder.lift' (fun root => M.labels root.1)
    (M.labels.injective.comp Subtype.val_injective)

/-- Root priority compares actual physical labels, not raw finite line names. -/
theorem definition510ExternalRootLineLinearOrder_lt_iff
    (M : LabeledMolecule) (s : ℕ) (first second : Definition510ExternalRootLine M s) :
    letI := definition510ExternalRootLineLinearOrder M s
    first < second ↔ M.labels first.1 < M.labels second.1 := Iff.rfl

/-- The actual external-root equivalence is ordered for the explicit physical
order and the inherited ORIGINAL root-label order. -/
def definition510RestrictionExternalRootOrderIso
    {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule} {s_le_N : s ≤ N}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1) :
    letI := definition510ExternalRootLineLinearOrder target s
    Definition510ExternalRootLine target s ≃o
      Definition510SelectedExternalRoot base s_le_N selected := by
  letI := definition510ExternalRootLineLinearOrder target s
  exact
    { toEquiv := definition510RestrictionExternalRootEquiv
        (s_le_N := s_le_N) restriction labels
      map_rel_iff' := Iff.rfl }

end

end Boltzmann.HardSphere
