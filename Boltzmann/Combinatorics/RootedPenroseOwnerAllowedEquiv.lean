module

public import Boltzmann.Combinatorics.RootedPenroseInducedAllowed
public import Mathlib.Data.Fintype.BigOperators

/-!
# Recomputed local Penrose AL-prime for arbitrary component owners

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially (5.22), (5.29), and the disconnected-part
product in Definition 5.7(2b). An owner assigns each ORIGINAL Cl_F
component to a slot. A slot may contain several disconnected components
or no component at all; no surjectivity or nonempty-slot premise is used.

Each slot's region is constructed as the complete-component union and
its F-connectivity closure is proved. Its AL-prime is RECOMPUTED on the
literal induced data, including every possible edge within the whole
region, even edges between different F-components assigned to that slot.
Original root multiplicities, root/edge orders and capacity are unchanged.

The sigma-equivalence uses the original edge identity. An actual endpoint
determines its unique owner, and the proved (5.22) supplies an owner for
every original AL-prime edge. Thus the result does not merely regroup
original indices or assume a local carrier correspondence. For finite
slots it gives the genuine finite product of these recomputed local sets.
No Case-2, physical molecule/order adapter or operator identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

open scoped BigOperators

universe u v w z y

variable {Cluster : Type u} {Edge : Type v} {Root : Type w} {Part : Type z}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

/-- The complete ORIGINAL F-components assigned to one owner slot. -/
def ownedComponentRegion
    (data : RootedTruncatedPenroseData Cluster Edge Root) (F : Finset Edge)
    (owner : (data.graphAt F).Component → Part) (part : Part) : Finset Cluster := by
  classical
  exact data.componentRegion F (Finset.univ.filter fun component => owner component = part)

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
/-- Literal membership is precisely the owner of the original F-component. -/
@[simp] theorem mem_ownedComponentRegion_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root) (F : Finset Edge)
    (owner : (data.graphAt F).Component → Part) (part : Part) (cluster : Cluster) :
    cluster ∈ data.ownedComponentRegion F owner part ↔
      owner ((data.graphAt F).componentOf cluster) = part := by
  classical
  simp only [ownedComponentRegion, data.mem_componentRegion_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
/-- Closure follows from the actual original component map; it is not an input. -/
theorem ownedComponentRegion_closed
    (data : RootedTruncatedPenroseData Cluster Edge Root) (F : Finset Edge)
    (owner : (data.graphAt F).Component → Part) (part : Part)
    {first second : Cluster} (member : first ∈ data.ownedComponentRegion F owner part)
    (connected : data.SameComponentAt F first second) :
    second ∈ data.ownedComponentRegion F owner part := by
  rw [data.mem_ownedComponentRegion_iff] at member ⊢
  have same := ((data.graphAt F).componentOf_eq_iff first second).mpr connected
  rwa [← same]

/-- The ACTUAL local AL-prime on the full, possibly disconnected owner region. -/
def ownerPenroseAllowedPrime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (owner : (data.graphAt F).Component → Part) (part : Part) :
    Finset {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.ownedComponentRegion F owner part} := by
  classical
  let kept := data.ownedComponentRegion F owner part
  exact penroseAllowedPrime (data.inducedEdges kept E) (data.inducedEdges kept F)
    ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
      (.case1 (data.allRootComponentsSmall_inducedOn kept F
        (data.ownedComponentRegion_closed F owner part) small)))
    ((data.inducedOn kept).discardedInternalEdges
      (data.inducedEdges kept E) (data.inducedEdges kept F))

/-- Recomputed local AL-prime membership equals original membership on the
literal internal-edge subtype, by the proved four-clause restriction bridge. -/
theorem mem_ownerPenroseAllowedPrime_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (owner : (data.graphAt F).Component → Part) (part : Part)
    (edge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.ownedComponentRegion F owner part}) :
    edge ∈ data.ownerPenroseAllowedPrime E F small owner part ↔
      edge.1 ∈ penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F) := by
  classical
  exact data.mem_penroseAllowedPrime_case1_inducedOn_iff
    (data.ownedComponentRegion F owner part) F
    (data.ownedComponentRegion_closed F owner part) E small edge

/-- The disjoint sum over arbitrary owner slots is equivalent to original
AL-prime. Its decoder is the SAME original edge, without changing its order. -/
def ownerPenroseAllowedPrimeEquiv
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge) (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (owner : (data.graphAt F.1).Component → Part) :
    (Σ part : Part, {edge // edge ∈ data.ownerPenroseAllowedPrime E F.1 small owner part}) ≃
      {edge // edge ∈ penroseAllowedPrime E F.1
        (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)} := by
  classical
  let decode :
      (Σ part : Part, {edge // edge ∈ data.ownerPenroseAllowedPrime E F.1 small owner part}) →
        {edge // edge ∈ penroseAllowedPrime E F.1
          (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)} :=
    fun item => ⟨item.2.1.1,
      (data.mem_ownerPenroseAllowedPrime_iff E F.1 small owner item.1 item.2.1).mp item.2.2⟩
  apply Equiv.ofBijective decode
  constructor
  · rintro ⟨firstPart, firstEdge⟩ ⟨secondPart, secondEdge⟩ equal
    have edgeEqual : firstEdge.1.1 = secondEdge.1.1 := congrArg Subtype.val equal
    obtain ⟨first, second, joins⟩ := data.exists_edgeJoins firstEdge.1.1
    have firstEndpoint : first ∈ data.clusterGraph.endpoints firstEdge.1.1 := by
      change data.clusterGraph.endpoints firstEdge.1.1 = Sym2.mk first second at joins
      rw [joins]
      exact Sym2.mem_mk_left _ _
    have firstKept := firstEdge.1.2 first firstEndpoint
    have secondKept := secondEdge.1.2 first (by rwa [← edgeEqual])
    have firstOwner := (data.mem_ownedComponentRegion_iff F.1 owner firstPart first).mp firstKept
    have secondOwner := (data.mem_ownedComponentRegion_iff F.1 owner secondPart first).mp secondKept
    have partsEqual : firstPart = secondPart := firstOwner.symm.trans secondOwner
    cases partsEqual
    have localEdgesEqual : firstEdge = secondEdge := Subtype.ext (Subtype.ext edgeEqual)
    cases localEdgesEqual
    rfl
  · intro edge
    obtain ⟨root, first, firstRooted, second, secondRooted, joins⟩ :=
      data.equation522_penroseAllowedPrime_internal F small edge.2
    let part := owner ((data.graphAt F.1).componentOf first)
    have connected : data.SameComponentAt F.1 first second :=
      Relation.EqvGen.trans first (data.rootCluster root) second
        ((data.mem_rootComponentVertices_iff F.1 root first).mp firstRooted).symm
        ((data.mem_rootComponentVertices_iff F.1 root second).mp secondRooted)
    have sameComponent := ((data.graphAt F.1).componentOf_eq_iff first second).mpr connected
    have internal : ∀ cluster ∈ data.clusterGraph.endpoints edge.1,
        cluster ∈ data.ownedComponentRegion F.1 owner part := by
      intro cluster member
      change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
      rw [joins, Sym2.mem_iff] at member
      rw [data.mem_ownedComponentRegion_iff]
      rcases member with rfl | rfl
      · rfl
      · exact congrArg owner sameComponent.symm
    let localEdge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge,
      cluster ∈ data.ownedComponentRegion F.1 owner part} := ⟨edge.1, internal⟩
    refine ⟨⟨part, localEdge, ?_⟩, ?_⟩
    · exact (data.mem_ownerPenroseAllowedPrime_iff E F.1 small owner part localEdge).mpr edge.2
    · exact Subtype.ext rfl

/-- The forward map retains the original edge identity literally. -/
@[simp] theorem ownerPenroseAllowedPrimeEquiv_apply_val
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge) (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (owner : (data.graphAt F.1).Component → Part)
    (item : Σ part : Part,
      {edge // edge ∈ data.ownerPenroseAllowedPrime E F.1 small owner part}) :
    (data.ownerPenroseAllowedPrimeEquiv E F small owner item).1 = item.2.1.1 := rfl

/-- The inverse also retains that SAME edge; only owner/membership proofs are added. -/
theorem ownerPenroseAllowedPrimeEquiv_symm_apply_val
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge) (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (owner : (data.graphAt F.1).Component → Part)
    (edge : {edge // edge ∈ penroseAllowedPrime E F.1
      (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)}) :
    ((data.ownerPenroseAllowedPrimeEquiv E F small owner).symm edge).2.1.1 = edge.1 := by
  simpa only [data.ownerPenroseAllowedPrimeEquiv_apply_val] using
    congrArg Subtype.val ((data.ownerPenroseAllowedPrimeEquiv E F small owner).apply_symm_apply edge)

/-- An unused owner slot contributes an empty ACTUAL local carrier, not an
extra coverage or surjectivity assumption. -/
theorem ownerPenroseAllowedPrime_eq_empty_of_no_component
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F)
    (owner : (data.graphAt F).Component → Part) (part : Part)
    (noComponent : ∀ component, owner component ≠ part) :
    data.ownerPenroseAllowedPrime E F small owner part = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge _
  obtain ⟨first, second, joins⟩ := data.exists_edgeJoins edge.1
  have firstKept := edge.2 first (by
    change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
    rw [joins]
    exact Sym2.mem_mk_left _ _)
  exact noComponent ((data.graphAt F).componentOf first)
    ((data.mem_ownedComponentRegion_iff F owner part first).mp firstKept)

/-- Genuine finite product over RECOMPUTED local AL-prime sets for every
commutative monoid weight, retaining all slots and original edge values. -/
theorem prod_ownerPenroseAllowedPrime [Fintype Part]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge) (F : data.SelectionForest Lambda E)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (owner : (data.graphAt F.1).Component → Part)
    {Weight : Type y} [CommMonoid Weight] (weight : Edge → Weight) :
    (∏ part : Part,
      ∏ edge ∈ data.ownerPenroseAllowedPrime E F.1 small owner part, weight edge.1) =
      ∏ edge ∈ penroseAllowedPrime E F.1 (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F.1), weight edge := by
  classical
  have transported := (data.ownerPenroseAllowedPrimeEquiv E F small owner).prod_comp
    (fun edge => weight edge.1)
  rw [Fintype.prod_sigma] at transported
  calc
    _ = ∏ part : Part,
        ∏ edge : {edge // edge ∈ data.ownerPenroseAllowedPrime E F.1 small owner part},
          weight edge.1.1 := by
      apply Finset.prod_congr rfl
      intro part _
      exact (Finset.prod_coe_sort _ _).symm
    _ = ∏ edge : {edge // edge ∈ penroseAllowedPrime E F.1
        (data.forbiddenSet E (.case1 small)) (data.discardedInternalEdges E F.1)},
          weight edge.1 := by
      simpa only [data.ownerPenroseAllowedPrimeEquiv_apply_val] using transported
    _ = _ := Finset.prod_coe_sort _ _

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
