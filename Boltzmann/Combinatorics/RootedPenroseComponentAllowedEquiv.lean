module

public import Boltzmann.Combinatorics.RootedPenroseInducedAllowed
public import Mathlib.Data.Fintype.BigOperators

/-!
# Actual local Penrose AL-prime carriers over all original components

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially (5.22), (5.29), and the component product used
for Definition 5.7(2b) on page 45. The local allowed sets below are
RECOMPUTED on each literal Cl_F component, keeping every internal possible
edge and every original root with inherited orders and unchanged capacity.

The sigma-equivalence forgets only the component and endpoint-membership
proofs: its decoder is the original edge identity. Existence of a component
comes from the proved equation (5.22); uniqueness uses a genuine endpoint
of the same edge. No local range, component bijection or factorization is
assumed. The original F is an actual SelectionForest. When 2 <= Lambda,
the existing inducedSelectionForest additionally supplies actual local
range witnesses, but that bound is not needed for this carrier identity.

All Cl_F components remain in the index, including rootless components;
their recomputed local AL-prime carrier is proved empty. The empty ambient
cluster case is also retained. No Case-2 statement, physical molecule
adapter, collision-order bridge or complete operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

open scoped BigOperators

universe u v w z

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

/-- AL-prime recomputed on one literal ORIGINAL Cl_F component, rather
than an assumed or freely chosen local allowed carrier. -/
def componentPenroseAllowedPrime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (component : (data.graphAt F).Component) :
    Finset {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.componentRegion F {component}} := by
  classical
  let kept := data.componentRegion F {component}
  exact penroseAllowedPrime (data.inducedEdges kept E) (data.inducedEdges kept F)
    ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
      (.case1 (data.allRootComponentsSmall_inducedOn kept F
        (data.componentRegion_closed F {component}) small)))
    ((data.inducedOn kept).discardedInternalEdges
      (data.inducedEdges kept E) (data.inducedEdges kept F))

/-- Membership in the recomputed local set is EXACT original AL-prime
membership on the original internal-edge subtype. -/
theorem mem_componentPenroseAllowedPrime_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (component : (data.graphAt F).Component)
    (edge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.componentRegion F {component}}) :
    edge ∈ data.componentPenroseAllowedPrime E F small component ↔
      edge.1 ∈ penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F) := by
  classical
  exact data.mem_penroseAllowedPrime_case1_inducedOn_iff
    (data.componentRegion F {component}) F
    (data.componentRegion_closed F {component}) E small edge

/-- The disjoint sum of ACTUAL recomputed local AL-prime carriers is
equivalent to the original AL-prime. The forward map is literally edge.val. -/
def componentPenroseAllowedPrimeEquiv
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1) :
    (Σ component : (data.graphAt F.1).Component,
      {edge // edge ∈ data.componentPenroseAllowedPrime E F.1 small component}) ≃
      {edge // edge ∈ penroseAllowedPrime E F.1
        (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)} := by
  classical
  let decode :
      (Σ component : (data.graphAt F.1).Component,
        {edge // edge ∈ data.componentPenroseAllowedPrime E F.1 small component}) →
        {edge // edge ∈ penroseAllowedPrime E F.1
          (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)} :=
    fun item => ⟨item.2.1.1,
      (data.mem_componentPenroseAllowedPrime_iff E F.1 small item.1 item.2.1).mp item.2.2⟩
  apply Equiv.ofBijective decode
  constructor
  · rintro ⟨firstComponent, firstEdge⟩ ⟨secondComponent, secondEdge⟩ equal
    have edgeEqual : firstEdge.1.1 = secondEdge.1.1 := congrArg Subtype.val equal
    obtain ⟨first, second, joins⟩ := data.exists_edgeJoins firstEdge.1.1
    have firstEndpoint : first ∈ data.clusterGraph.endpoints firstEdge.1.1 := by
      change data.clusterGraph.endpoints firstEdge.1.1 = Sym2.mk first second at joins
      rw [joins]
      exact Sym2.mem_mk_left _ _
    have firstKept := firstEdge.1.2 first firstEndpoint
    have secondKept := secondEdge.1.2 first (by rwa [← edgeEqual])
    have firstComponentEq : (data.graphAt F.1).componentOf first = firstComponent := by
      simpa only [data.mem_componentRegion_iff, Finset.mem_singleton] using firstKept
    have secondComponentEq : (data.graphAt F.1).componentOf first = secondComponent := by
      simpa only [data.mem_componentRegion_iff, Finset.mem_singleton] using secondKept
    have componentsEqual : firstComponent = secondComponent :=
      firstComponentEq.symm.trans secondComponentEq
    cases componentsEqual
    have localEdgesEqual : firstEdge = secondEdge :=
      Subtype.ext (Subtype.ext edgeEqual)
    cases localEdgesEqual
    rfl
  · intro edge
    obtain ⟨root, first, firstRooted, second, secondRooted, joins⟩ :=
      data.equation522_penroseAllowedPrime_internal F small edge.2
    let component := (data.graphAt F.1).componentOf first
    have connected : data.SameComponentAt F.1 first second :=
      Relation.EqvGen.trans first (data.rootCluster root) second
        ((data.mem_rootComponentVertices_iff F.1 root first).mp firstRooted).symm
        ((data.mem_rootComponentVertices_iff F.1 root second).mp secondRooted)
    have secondComponent : (data.graphAt F.1).componentOf second = component :=
      ((data.graphAt F.1).componentOf_eq_iff first second).mpr connected |>.symm
    have internal : ∀ cluster ∈ data.clusterGraph.endpoints edge.1,
        cluster ∈ data.componentRegion F.1 {component} := by
      intro cluster member
      change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
      rw [joins, Sym2.mem_iff] at member
      rw [data.mem_componentRegion_iff, Finset.mem_singleton]
      rcases member with rfl | rfl
      · rfl
      · exact secondComponent
    let localEdge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.componentRegion F.1 {component}} := ⟨edge.1, internal⟩
    refine ⟨⟨component, localEdge, ?_⟩, ?_⟩
    · exact (data.mem_componentPenroseAllowedPrime_iff E F.1 small component localEdge).mpr
        edge.2
    · exact Subtype.ext rfl

/-- The equivalence decodes to the same original edge, not a graph-edge
quotient or a relabelled copy. -/
@[simp] theorem componentPenroseAllowedPrimeEquiv_apply_val
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (item : Σ component : (data.graphAt F.1).Component,
      {edge // edge ∈ data.componentPenroseAllowedPrime E F.1 small component}) :
    (data.componentPenroseAllowedPrimeEquiv E F small item).1 = item.2.1.1 := rfl

/-- A rootless original component contributes the empty ACTUAL local
AL-prime carrier; such components are not silently deleted from the index. -/
theorem componentPenroseAllowedPrime_eq_empty_of_no_root
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (component : (data.graphAt F.1).Component)
    (noRoot : ∀ root : Root,
      (data.graphAt F.1).componentOf (data.rootCluster root) ≠ component) :
    data.componentPenroseAllowedPrime E F.1 small component = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge member
  have originalMember :=
    (data.mem_componentPenroseAllowedPrime_iff E F.1 small component edge).mp member
  obtain ⟨root, first, firstRooted, second, _, joins⟩ :=
    data.equation522_penroseAllowedPrime_internal F small originalMember
  have firstKept := edge.2 first (by
    change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
    rw [joins]
    exact Sym2.mem_mk_left _ _)
  have firstComponent : (data.graphAt F.1).componentOf first = component := by
    simpa only [data.mem_componentRegion_iff, Finset.mem_singleton] using firstKept
  apply noRoot root
  exact (((data.graphAt F.1).componentOf_eq_iff (data.rootCluster root) first).mpr
    ((data.mem_rootComponentVertices_iff F.1 root first).mp firstRooted)).trans firstComponent

/-- The product of local recomputed AL-prime factors equals the original
factor for EVERY commutative monoid weight, with literal original-edge
pullback. This is the finite combinatorial part of Definition 5.7(2b). -/
theorem prod_componentPenroseAllowedPrime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    {Weight : Type z} [CommMonoid Weight] (weight : Edge → Weight) :
    (∏ component : (data.graphAt F.1).Component,
      ∏ edge ∈ data.componentPenroseAllowedPrime E F.1 small component, weight edge.1) =
      ∏ edge ∈ penroseAllowedPrime E F.1 (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F.1), weight edge := by
  classical
  have transported := (data.componentPenroseAllowedPrimeEquiv E F small).prod_comp
    (fun edge => weight edge.1)
  rw [Fintype.prod_sigma] at transported
  calc
    _ = ∏ component : (data.graphAt F.1).Component,
        ∏ edge : {edge // edge ∈ data.componentPenroseAllowedPrime E F.1 small component},
          weight edge.1.1 := by
      apply Finset.prod_congr rfl
      intro component _
      exact (Finset.prod_coe_sort _ _).symm
    _ = ∏ edge : {edge // edge ∈ penroseAllowedPrime E F.1
        (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)},
          weight edge.1 := by
      simpa only [data.componentPenroseAllowedPrimeEquiv_apply_val] using transported
    _ = _ := Finset.prod_coe_sort _ _

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
