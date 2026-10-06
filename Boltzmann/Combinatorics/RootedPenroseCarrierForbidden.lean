module

public import Boltzmann.Combinatorics.RootedPenroseCarrierForbiddenClauses
public import Boltzmann.Combinatorics.RootedPenroseCarrierCase2

/-!
# The six actual forbidden clauses under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially all six clauses defining FB(F) on page 47. Case-1
smallness and the complete Case-2 boundary are transported by previously
proved primitive-carrier results. No forbidden-set identity or artificial
target predicate is supplied as an input.

The resulting set equality compares the existing source forbiddenSet and
the existing target forbiddenSet at the transported regime. It does not
identify independently chosen selectionForestRegime witnesses, delete an
earlier root component, or assert a physical multiplier/operator identity.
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

/-- Clause (5) uses the actual transported operated region in all three
of its disjuncts, not an arbitrary supplied target region. -/
theorem forbiddenClause5_iff (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F)
    (edge : Edge) :
    target.ForbiddenClause5 (iso.mapForbiddenCase2Data boundary) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause5 boundary edge := by
  simp only [ForbiddenClause5, iso.mapForbiddenCase2Data_r0,
    iso.componentsThrough_eq_map, iso.forbiddenClause1Within_iff,
    iso.forbiddenClause2Within_iff, iso.forbiddenClause3Within_iff]

/-- Map the existing regime using proved smallness or all actual boundary
fields. No predicate or forbidden-set transport is stored in this data. -/
def mapForbiddenRegime (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (regime : ForbiddenRegime source Lambda F) :
    ForbiddenRegime target Lambda (iso.mapEdges F) :=
  match regime with
  | .case1 small => .case1 ((iso.allRootComponentsSmall_iff Lambda F).mpr small)
  | .case2 boundary => .case2 (iso.mapForbiddenCase2Data boundary)

/-- All SIX original clauses are preserved and reflected for the mapped
regime and the SAME literal edge, including both source cases. -/
theorem isForbidden_iff (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (regime : ForbiddenRegime source Lambda F)
    (edge : Edge) :
    target.IsForbidden (iso.mapForbiddenRegime regime) (iso.edgeOrderIso edge) ↔
      source.IsForbidden regime edge := by
  cases regime with
  | case1 small =>
      simp only [IsForbidden, mapForbiddenRegime, iso.rootedComponentUnion_eq_map,
        iso.forbiddenClause1Within_iff, iso.forbiddenClause2Within_iff,
        iso.forbiddenClause3Within_iff, iso.forbiddenClause4_iff]
  | case2 boundary =>
      simp only [IsForbidden, mapForbiddenRegime,
        iso.forbiddenClause5_iff, iso.forbiddenClause6_iff]

/-- Restricting to the same mapped ambient possible-edge set preserves
actual forbidden-set membership. -/
theorem mem_forbiddenSet_iff (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) (edge : Edge) :
    iso.edgeOrderIso edge ∈
        target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime) ↔
      edge ∈ source.forbiddenSet E regime := by
  rw [target.mem_forbiddenSet_iff, source.mem_forbiddenSet_iff,
    iso.mem_mapEdges_iff, iso.isForbidden_iff]

/-- The independently defined finite forbidden sets commute with literal
edge renaming, not merely through equal cardinalities. -/
theorem forbiddenSet_eq_map (iso : CarrierIso source target)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime source Lambda F) :
    target.forbiddenSet (iso.mapEdges E) (iso.mapForbiddenRegime regime) =
      iso.mapEdges (source.forbiddenSet E regime) := by
  apply Finset.ext
  intro edge
  obtain ⟨original, rfl⟩ := iso.edgeOrderIso.surjective edge
  rw [iso.mem_mapEdges_iff]
  exact iso.mem_forbiddenSet_iff E regime original

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
