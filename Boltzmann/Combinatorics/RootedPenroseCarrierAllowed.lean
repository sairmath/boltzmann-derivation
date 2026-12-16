module

public import Boltzmann.Combinatorics.RootedPenroseCarrierForbidden
public import Boltzmann.Combinatorics.RootedPenroseCarrierDiscarded

/-!
# Exact AL and AL-prime carriers under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially equations (5.21)--(5.22) and (5.27)--(5.29). The target
allowed sets are recomputed from the existing target forbiddenSet and
discardedInternalEdges definitions. Their exact equality is a theorem,
not an alignment input and not a replacement by the source image.

The regime here is transported from the supplied actual source regime.
Identifying independently chosen selectionForestRegime witnesses remains
separate. Full-carrier renaming does not delete an earlier root component
and does not establish a physical indicator, multiplier or operator law.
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

/-- AL membership is computed using the actual mapped forbidden regime. -/
theorem mem_penroseAllowedSet_iff (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) (edge : Edge) :
    iso.edgeOrderIso edge ∈ penroseAllowedSet (iso.mapEdges E) (iso.mapEdges F)
        (target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime)) ↔
      edge ∈ penroseAllowedSet E F (source.forbiddenSet E regime) := by
  simp only [penroseAllowedSet, Finset.mem_sdiff, Finset.mem_union,
    iso.mem_mapEdges_iff, iso.mem_forbiddenSet_iff]

/-- The entire existing target AL set is the literal mapped source AL set. -/
theorem penroseAllowedSet_eq_map (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) :
    penroseAllowedSet (iso.mapEdges E) (iso.mapEdges F)
        (target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime)) =
      iso.mapEdges (penroseAllowedSet E F (source.forbiddenSet E regime)) := by
  apply Finset.ext
  intro edge
  obtain ⟨original, rfl⟩ := iso.edgeOrderIso.surjective edge
  rw [iso.mem_mapEdges_iff]
  exact iso.mem_penroseAllowedSet_iff E regime original

/-- AL-prime membership removes the independently computed ACTUAL target
discarded-internal set, not a residual carrier supplied as a hypothesis. -/
theorem mem_penroseAllowedPrime_iff (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) (edge : Edge) :
    iso.edgeOrderIso edge ∈ penroseAllowedPrime (iso.mapEdges E) (iso.mapEdges F)
        (target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime))
        (target.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F)) ↔
      edge ∈ penroseAllowedPrime E F (source.forbiddenSet E regime)
        (source.discardedInternalEdges E F) := by
  rw [penroseAllowedPrime, penroseAllowedPrime, Finset.mem_sdiff, Finset.mem_sdiff,
    iso.mem_penroseAllowedSet_iff, iso.mem_discardedInternalEdges_iff]

/-- Exact finite AL-prime carrier equality under the same actual edge map. -/
theorem penroseAllowedPrime_eq_map (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) :
    penroseAllowedPrime (iso.mapEdges E) (iso.mapEdges F)
        (target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime))
        (target.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F)) =
      iso.mapEdges (penroseAllowedPrime E F (source.forbiddenSet E regime)
        (source.discardedInternalEdges E F)) := by
  apply Finset.ext
  intro edge
  obtain ⟨original, rfl⟩ := iso.edgeOrderIso.surjective edge
  rw [iso.mem_mapEdges_iff]
  exact iso.mem_penroseAllowedPrime_iff E regime original

/-- A literal AL-prime element equivalence, not just equal finite sizes. -/
noncomputable def penroseAllowedPrimeEquiv (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) :
    {edge : Edge // edge ∈ penroseAllowedPrime E F (source.forbiddenSet E regime)
      (source.discardedInternalEdges E F)} ≃
    {edge : Edge' // edge ∈ penroseAllowedPrime (iso.mapEdges E) (iso.mapEdges F)
      (target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime))
      (target.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F))} :=
  iso.edgeOrderIso.toEquiv.subtypeEquiv fun edge =>
    (iso.mem_penroseAllowedPrime_iff E regime edge).symm

/-- The carrier bridge retains the supplied literal ordered edge identity. -/
@[simp] theorem penroseAllowedPrimeEquiv_val (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F)
    (edge : {edge : Edge // edge ∈ penroseAllowedPrime E F (source.forbiddenSet E regime)
      (source.discardedInternalEdges E F)}) :
    (iso.penroseAllowedPrimeEquiv E regime edge).1 = iso.edgeOrderIso edge.1 := rfl

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
