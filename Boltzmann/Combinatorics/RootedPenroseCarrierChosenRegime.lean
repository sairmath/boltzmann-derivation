module

public import Boltzmann.Combinatorics.RootedPenroseRegimeUnique
public import Boltzmann.Combinatorics.RootedPenroseCarrierAllowed
public import Boltzmann.Combinatorics.RootedPenroseCarrierForest

/-!
# Independently chosen selection-forest regimes and AL-prime carriers

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47. The existing source and target SelectionForest values refer to
independently computed selection ranges. Each existing selectionForestRegime
chooses a range witness independently. Actual regime uniqueness proves that
these choices commute with the primitive CarrierIso, without any witness-
alignment premise or replacement of the chosen target regime definition.

The actual forbidden set and AL-prime carrier therefore commute at those
independently chosen regimes. Every literal edge is preserved by the same
ordered edge map. This is full-carrier renaming, NOT Case-2 deletion locality,
and it does not prove physical factor or operator naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso

universe uCluster uEdge uRoot vCluster vEdge vRoot

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    {Cluster' : Type vCluster} {Edge' : Type vEdge} {Root' : Type vRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [Fintype Cluster'] [Fintype Edge'] [Fintype Root']
    [DecidableEq Cluster] [DecidableEq Cluster']
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

/-- Actual uniqueness, not alignment of Classical.choose witnesses, equates
the independently chosen target regime with the transported source regime. -/
theorem selectionForestRegime_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda E) :
    target.selectionForestRegime Lambda (iso.mapEdges E) two_le
        (iso.selectionForestEquiv Lambda E F) =
      iso.mapForbiddenRegime (source.selectionForestRegime Lambda E two_le F) :=
  target.selectionForestRegime_eq Lambda (iso.mapEdges E) two_le
    (iso.selectionForestEquiv Lambda E F) _

/-- The actual forbidden sets computed from independent range witnesses
are exactly related by the original ordered edge map. -/
theorem forbiddenSet_selectionForestRegime_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda E) :
    target.forbiddenSet (iso.mapEdges E)
        (target.selectionForestRegime Lambda (iso.mapEdges E) two_le
          (iso.selectionForestEquiv Lambda E F)) =
      iso.mapEdges (source.forbiddenSet E
        (source.selectionForestRegime Lambda E two_le F)) := by
  rw [iso.selectionForestRegime_eq_map]
  exact iso.forbiddenSet_eq_map E (source.selectionForestRegime Lambda E two_le F)

/-- AL-prime membership uses the actual independently chosen target regime
and its actual discarded-internal set, with no remaining certificate premise. -/
theorem mem_penroseAllowedPrime_selectionForestRegime_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda E) (edge : Edge) :
    iso.edgeOrderIso edge ∈ penroseAllowedPrime (iso.mapEdges E)
        (iso.selectionForestEquiv Lambda E F).1
        (target.forbiddenSet (iso.mapEdges E)
          (target.selectionForestRegime Lambda (iso.mapEdges E) two_le
            (iso.selectionForestEquiv Lambda E F)))
        (target.discardedInternalEdges (iso.mapEdges E)
          (iso.selectionForestEquiv Lambda E F).1) ↔
      edge ∈ penroseAllowedPrime E F.1
        (source.forbiddenSet E (source.selectionForestRegime Lambda E two_le F))
        (source.discardedInternalEdges E F.1) := by
  rw [iso.selectionForestRegime_eq_map]
  exact iso.mem_penroseAllowedPrime_iff E
    (source.selectionForestRegime Lambda E two_le F) edge

/-- The full ACTUAL selected-forest AL-prime finsets commute with the same
literal edge map even though their range witnesses were chosen independently. -/
theorem penroseAllowedPrime_selectionForestRegime_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda E) :
    penroseAllowedPrime (iso.mapEdges E) (iso.selectionForestEquiv Lambda E F).1
        (target.forbiddenSet (iso.mapEdges E)
          (target.selectionForestRegime Lambda (iso.mapEdges E) two_le
            (iso.selectionForestEquiv Lambda E F)))
        (target.discardedInternalEdges (iso.mapEdges E)
          (iso.selectionForestEquiv Lambda E F).1) =
      iso.mapEdges (penroseAllowedPrime E F.1
        (source.forbiddenSet E (source.selectionForestRegime Lambda E two_le F))
        (source.discardedInternalEdges E F.1)) := by
  rw [iso.selectionForestRegime_eq_map]
  exact iso.penroseAllowedPrime_eq_map E (source.selectionForestRegime Lambda E two_le F)

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
