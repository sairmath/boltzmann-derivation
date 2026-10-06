module

public import Boltzmann.Estimates.ActualLayerBoundaryCopyCount
public import Mathlib.Data.Fintype.BigOperators

/-!
# Original cross-layer bonds inject into actual crossing-line occurrences

Locked paper, printed94, equation(9.105). Each original cross-layer bond
has its actual bottom-end copy in the higher, parent layer k. Charge that
copy to its ORIGINAL owner line at physical layer k-1. The child lies at
or below k-1, so this is a valid physical layer even at the lower boundary.
The child and parent lifespan inequalities prove that the owner line
actually belongs to linesCrossingAt(k-1).

Equal charges recover the same parent layer because both layer indices
are positive. Both original edge names then give bottom ends on the SAME
actual cut line. The delivered cut well-formedness and unique-bottom-end
property force the literal edges to coincide. No assumed multiplicity,
injectivity, no-parallel condition, or simple-graph quotient is used.

The original-crossing-bond/bottom-copy equivalence from C1715 transfers this
injection to the desired cardinal inequality. Synthetic empty cut edges
are not incident bond copies; all original empty lines remain untouched.
Only original well-formedness is required. This is the Section9 case-two
boundary count, not a molecule enumeration or a source-measure theorem.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossLayerBondCount

open Classical ActualLayerBoundaryCopyCount
open scoped BigOperators

noncomputable section

private theorem copy_above_lower
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (copy : IncidentBondEndCopy data wellFormed .bottom) :
    data.layers.bounds.ellLo < copy.1.1 := by
  obtain ⟨_parent, child, _via, _parentLayer, below⟩ :=
    (ActualLayerCutEnergyFrontier.retained_bottom_bond_iff
      data wellFormed copy.1 copy.2.1).mp copy.2.2
  exact lt_of_le_of_lt (AtomLayer.lower_le (data.layers.atomLayer child)) below

private def previousLayer
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (copy : IncidentBondEndCopy data wellFormed .bottom) : AtomLayer data.layers.bounds :=
  ⟨copy.1.1 - 1, by
    apply Finset.mem_Icc.mpr
    have lower := copy_above_lower data wellFormed copy
    have upper := AtomLayer.le_upper copy.1
    constructor <;> omega⟩

private theorem owner_crosses_previous
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (copy : IncidentBondEndCopy data wellFormed .bottom) :
    data.incidence.lineOfEdge copy.2.1.1 ∈
      data.layers.linesCrossingAt (previousLayer data wellFormed copy) := by
  obtain ⟨parent, child, via, parentLayer, below⟩ :=
    (ActualLayerCutEnergyFrontier.retained_bottom_bond_iff
      data wellFormed copy.1 copy.2.1).mp copy.2.2
  have onLine := data.incidence.parentVia_atomsOnLine via
  have childSpan := wellFormed.atomsWithinLifespans onLine.2
  have parentSpan := wellFormed.atomsWithinLifespans onLine.1
  have finish := (FinishLayer.contains_iff_le_endpointIndex
    (data.layers.finishLayer (data.incidence.lineOfEdge copy.2.1.1))
    (data.layers.atomLayer parent)).mp parentSpan.2
  rw [parentLayer] at finish
  apply (data.layers.mem_linesCrossingAt _ _).mpr
  apply (data.layers.lineCrossesAt_iff_endpointIndex _ _).mpr
  change (data.layers.startLayer (data.incidence.lineOfEdge copy.2.1.1)).1 ≤
      copy.1.1 - 1 ∧
    copy.1.1 - 1 + 1 ≤
      (data.layers.finishLayer (data.incidence.lineOfEdge copy.2.1.1)).endpointIndex
  have lower := copy_above_lower data wellFormed copy
  constructor <;> omega

private def crossingSlot
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (copy : IncidentBondEndCopy data wellFormed .bottom) :
    Σ layer : AtomLayer data.layers.bounds, ↥(data.layers.linesCrossingAt layer) :=
  ⟨previousLayer data wellFormed copy,
    ⟨data.incidence.lineOfEdge copy.2.1.1, owner_crosses_previous data wellFormed copy⟩⟩

private theorem crossingSlot_injective
    (data : MoleculeData) (wellFormed : data.WellFormed) :
    Function.Injective (crossingSlot data wellFormed) := by
  rintro ⟨firstLayer, first, firstEnd⟩ ⟨secondLayer, second, secondEnd⟩ equal
  have previousEqual : firstLayer.1 - 1 = secondLayer.1 - 1 :=
    congrArg (fun slot : Σ layer : AtomLayer data.layers.bounds,
      ↥(data.layers.linesCrossingAt layer) => slot.1.1) equal
  have ownerEqual : data.incidence.lineOfEdge first.1 =
      data.incidence.lineOfEdge second.1 :=
    congrArg (fun slot : Σ layer : AtomLayer data.layers.bounds,
      ↥(data.layers.linesCrossingAt layer) => slot.2.1) equal
  have firstAbove := copy_above_lower data wellFormed ⟨firstLayer, first, firstEnd⟩
  have secondAbove := copy_above_lower data wellFormed ⟨secondLayer, second, secondEnd⟩
  change data.layers.bounds.ellLo < firstLayer.1 at firstAbove
  change data.layers.bounds.ellLo < secondLayer.1 at secondAbove
  have layerEqual : firstLayer = secondLayer := Subtype.ext (by omega)
  cases layerEqual
  let raw := (data.layerCutMoleculeData wellFormed firstLayer).incidence
  let ends := (data.layerCutMoleculeData_wellFormed wellFormed firstLayer).lineEndWellFormed
  have cutOwnerEqual : data.layerCutEdgeLine wellFormed firstLayer (.inl first) =
      data.layerCutEdgeLine wellFormed firstLayer (.inl second) :=
    Subtype.ext ownerEqual
  have namedOwnerEqual :
      raw.lineOfEdge (data.layerCutEdgeEquivIdentity firstLayer (Sum.inl first)) =
        raw.lineOfEdge (data.layerCutEdgeEquivIdentity firstLayer (Sum.inl second)) := by
    change (data.layerCutRawIncidence wellFormed firstLayer
      (data.layerCutInitialLinkCount firstLayer)).lineOfEdge _ = _
    erw [data.layerCutRawIncidence_lineOfEdge_naming,
      data.layerCutRawIncidence_lineOfEdge_naming]
    exact congrArg (data.layerCutLineEquivIdentity firstLayer) cutOwnerEqual
  have namedEqual :
      data.layerCutEdgeEquivIdentity firstLayer (Sum.inl first) =
        data.layerCutEdgeEquivIdentity firstLayer (Sum.inl second) :=
    (ends.existsUnique_bottomEnd
      (raw.lineOfEdge (data.layerCutEdgeEquivIdentity firstLayer (Sum.inl first)))).unique
      ⟨firstEnd.1, rfl⟩ ⟨secondEnd.1, namedOwnerEqual.symm⟩
  have retainedEqual : first = second :=
    Sum.inl.inj ((data.layerCutEdgeEquivIdentity firstLayer).injective namedEqual)
  cases retainedEqual
  rfl

/-- The number of original cross-layer bonds is bounded by the sum of
actual original crossing-line counts. The injection is derived from
lifespans and unique actual cut ends, with no multiplicity premise. -/
theorem card_crossLayerBond_le_sum_linesCrossingAt
    (data : MoleculeData) (wellFormed : data.WellFormed) :
    Fintype.card (CrossLayerBond data) ≤
      ∑ layer : AtomLayer data.layers.bounds, (data.layers.linesCrossingAt layer).card := by
  classical
  calc
    _ = Fintype.card (IncidentBondEndCopy data wellFormed .bottom) :=
      (Fintype.card_congr (incidentBondEndCopyEquiv data wellFormed .bottom)).symm
    _ ≤ Fintype.card
        (Σ layer : AtomLayer data.layers.bounds, ↥(data.layers.linesCrossingAt layer)) :=
      Fintype.card_le_of_injective (crossingSlot data wellFormed)
        (crossingSlot_injective data wellFormed)
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_coe]

end

end Boltzmann.Molecule.ActualCrossLayerBondCount
