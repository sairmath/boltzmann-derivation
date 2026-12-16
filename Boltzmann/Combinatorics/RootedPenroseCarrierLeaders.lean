module

public import Boltzmann.Combinatorics.RootedPenroseCarrierIso

/-!
# Root leaders and the stopping-root predicate under literal carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially proof part 4 on page 46. The first root in a component,
the components processed fully, and the first oversized root are determined
by the original root order, actual graph connectivity, and actual component
sizes. Distinct root particles may have the same cluster owner.

The existing source and target predicates are compared through the SAME
CarrierIso. Target-root quantifiers are transported using the surjectivity
of its root order isomorphism, not an assumed root-coverage condition.
Component sizes come from the exact vertex-fiber equivalence in C1491.

This file does not transport graph distances, discovery order or indices,
truncated reached sets, parent choices, selection, forbidden/AL-prime sets,
or physical multipliers/operators. No such conclusion is a premise. The
statements concern the existing predicates for every natural capacity;
they do not assert source-algorithm validity at capacity zero.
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
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

/-- All target roots below a mapped root are reached by the primitive
root order isomorphism. No component or leader condition is assumed. -/
private theorem forall_roots_before_iff (iso : CarrierIso source target)
    (root : Root) (predicate : Root' → Prop) :
    (∀ earlier : Root', earlier < iso.rootOrderIso root → predicate earlier) ↔
      ∀ earlier : Root, earlier < root → predicate (iso.rootOrderIso earlier) := by
  constructor
  · intro allEarlier earlier hearlier
    exact allEarlier (iso.rootOrderIso earlier)
      (iso.rootOrderIso.lt_iff_lt.mpr hearlier)
  · intro allEarlier earlier hearlier
    obtain ⟨original, rfl⟩ := iso.rootOrderIso.surjective earlier
    exact allEarlier original (iso.rootOrderIso.lt_iff_lt.mp hearlier)

/-- The actual earliest-root predicate for a component is preserved and
reflected, including multiple root particles in one component. -/
theorem isComponentLeader_iff (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) :
    target.IsComponentLeader (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsComponentLeader G root := by
  unfold IsComponentLeader
  rw [iso.forall_roots_before_iff root]
  simp only [iso.rootCluster_map, iso.sameComponentAt_iff]

/-- The oversized-leader test commutes because both its leader condition
and the cardinality of its literal root-component fiber commute. -/
theorem isOversizedLeader_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    target.IsOversizedLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsOversizedLeader Lambda G root := by
  simp only [IsOversizedLeader, iso.isComponentLeader_iff,
    iso.rootComponentVertices_card_eq]

/-- Absence of an earlier oversized root is checked against EVERY actual
target root, not merely roots already known to occur in a selected set. -/
theorem noEarlierOversizedLeader_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    (∀ earlier : Root', earlier < iso.rootOrderIso root →
      ¬ target.IsOversizedLeader Lambda (iso.mapEdges G) earlier) ↔
      ∀ earlier : Root, earlier < root →
        ¬ source.IsOversizedLeader Lambda G earlier := by
  rw [iso.forall_roots_before_iff root]
  simp only [iso.isOversizedLeader_iff]

/-- Exactly the same small root components are processed fully before the
first oversized one. This transports the existing active-leader predicate. -/
theorem isActiveFullLeader_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    target.IsActiveFullLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsActiveFullLeader Lambda G root := by
  simp only [IsActiveFullLeader, iso.isComponentLeader_iff,
    iso.rootComponentVertices_card_eq, iso.noEarlierOversizedLeader_iff]

/-- The first stopping-root predicate is preserved and reflected. This
does not yet identify the distance-ordered vertices reached before stopping. -/
theorem isFirstOversizedLeader_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    target.IsFirstOversizedLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsFirstOversizedLeader Lambda G root := by
  simp only [IsFirstOversizedLeader, iso.isOversizedLeader_iff,
    iso.noEarlierOversizedLeader_iff]

/-- The independently defined finite oversized-leader set is exactly the
image under the SAME root order isomorphism. -/
theorem oversizedLeaders_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) :
    target.oversizedLeaders Lambda (iso.mapEdges G) =
      (source.oversizedLeaders Lambda G).map iso.rootOrderIso.toEquiv.toEmbedding := by
  apply Finset.ext
  intro targetRoot
  obtain ⟨root, rfl⟩ := iso.rootOrderIso.surjective targetRoot
  rw [target.mem_oversizedLeaders_iff]
  constructor
  · intro oversized
    exact Finset.mem_map.mpr ⟨root,
      (source.mem_oversizedLeaders_iff Lambda G root).mpr
        ((iso.isOversizedLeader_iff Lambda G root).mp oversized), rfl⟩
  · intro member
    obtain ⟨original, originalMember, same⟩ := Finset.mem_map.mp member
    have sameRoot : original = root := iso.rootOrderIso.injective same
    subst original
    exact (iso.isOversizedLeader_iff Lambda G root).mpr
      ((source.mem_oversizedLeaders_iff Lambda G root).mp originalMember)

/-- The regular all-small-root-components condition is transported using
the exact component-size theorem and surjectivity over actual root carriers. -/
theorem allRootComponentsSmall_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) :
    target.AllRootComponentsSmall Lambda (iso.mapEdges G) ↔
      source.AllRootComponentsSmall Lambda G := by
  constructor
  · intro allSmall root
    have small := allSmall (iso.rootOrderIso root)
    rwa [iso.rootComponentVertices_card_eq] at small
  · intro allSmall root
    obtain ⟨original, rfl⟩ := iso.rootOrderIso.surjective root
    simpa only [iso.rootComponentVertices_card_eq] using allSmall original

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
