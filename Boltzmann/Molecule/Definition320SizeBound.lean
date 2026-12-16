module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Boltzmann.Molecule.Definition320

/-!
# The multiplicative step of Proposition 7.2's size bound

Proposition 7.2's proof opens (page 63) by bounding the size of an admissible
molecule:

> "each cluster of `M_ell'` has at most `Lambda_ell'` particle lines and at most
> `Lambda_ell' + Gamma` collisions ... Then each component has at most
> `Lambda^2_ell'` particle lines ... (as each component has at most `Lambda_ell`
> clusters).  Then each `M_ell'` has at most `A_ell' Lambda^2_ell'` particle
> lines"

Definition 3.20(1a) already supplies the per-cluster caps, and this development
already carries them: `Definition320ClauseAAt` bounds the particle number of
each cluster by `clusterCap`, the recollision number by `recollisionCap`, and
the number of clusters in a component by `clusterCap`.

What the source compresses into "as each component has at most `Lambda` clusters"
is a counting step, and it is what this file supplies: a family of lines covered
by finitely many clusters, each of bounded size, is itself bounded by the
product.  The source performs that step twice, once to pass from clusters to
components and once from components to the whole layer, so it is stated once and
applied at whichever level a caller needs.

## What is a hypothesis here, and why

That the lines of a component are covered by the lines of the clusters meeting
it is *not* assumed silently.  It is a structural relation between the
`LayerComponent` and `LayerCluster` decompositions, and whether the development's
definitions have it is a separate question from the counting.  So the covering
is an explicit hypothesis, and a caller must supply it at the level being
counted.

This file therefore proves the arithmetic of Part 1, not Part 1.  Nothing here
bounds `atomCount`, and nothing claims Proposition 7.2.

## Why this matters beyond Section 7

`Proposition325ClassEnumerations` is inconsistent as stated, and the recorded
diagnosis is that it asks for a finite enumeration of the whole Definition-3.20
quotient where the source only ever needs the fibre over a fixed root carrier.
Proving those fibres finite needs exactly the size bound this step feeds:
bounded counts make the underlying incidence data range over finitely many
possibilities.
-/

@[expose] public section

namespace Boltzmann.Molecule

open MoleculeData

variable {data : MoleculeData}

/-- A finite family of lines covered by the lines of finitely many clusters has
at most the total number of lines of those clusters. -/
theorem card_le_sum_layerClusterParticleNumber (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (clusters : Finset (data.LayerCluster h layer))
    (lines : Finset data.incidence.Line)
    (hcover : ∀ line ∈ lines, ∃ cluster ∈ clusters,
      line ∈ data.layerClusterLines h layer cluster) :
    lines.card ≤
      ∑ cluster ∈ clusters,
        data.layerClusterParticleNumber h layer cluster := by
  classical
  have hsub : lines ⊆ clusters.biUnion
      (fun cluster => data.layerClusterLines h layer cluster) := by
    intro line hline
    obtain ⟨cluster, hcl, hmem⟩ := hcover line hline
    exact Finset.mem_biUnion.mpr ⟨cluster, hcl, hmem⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  simpa [layerClusterParticleNumber] using
    Finset.card_biUnion_le (s := clusters)
      (t := fun cluster => data.layerClusterLines h layer cluster)

/-- **The multiplicative step.**

If every cluster in the family has at most `cap` lines, a family of lines
covered by them has at most `clusters.card * cap` members.

This is what the source's "as each component has at most `Lambda` clusters" does,
and it is applied at two levels: clusters inside a component, and components
inside a layer. -/
theorem card_le_card_mul_of_covered (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (clusters : Finset (data.LayerCluster h layer))
    (lines : Finset data.incidence.Line) (cap : ℕ)
    (hcap : ∀ cluster ∈ clusters,
      data.layerClusterParticleNumber h layer cluster ≤ cap)
    (hcover : ∀ line ∈ lines, ∃ cluster ∈ clusters,
      line ∈ data.layerClusterLines h layer cluster) :
    lines.card ≤ clusters.card * cap := by
  classical
  refine le_trans
    (card_le_sum_layerClusterParticleNumber h layer clusters lines hcover) ?_
  have hsum := Finset.sum_le_card_nsmul clusters
    (fun cluster => data.layerClusterParticleNumber h layer cluster) cap hcap
  simpa [smul_eq_mul] using hsum

/-- The form the source uses at the component level: with at most `clusterCap`
clusters, each carrying at most `clusterCap` lines, a covered family of lines
has at most `clusterCap^2` members. -/
theorem card_le_sq_of_covered (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (clusters : Finset (data.LayerCluster h layer))
    (lines : Finset data.incidence.Line) (cap : ℕ)
    (hcard : clusters.card ≤ cap)
    (hcap : ∀ cluster ∈ clusters,
      data.layerClusterParticleNumber h layer cluster ≤ cap)
    (hcover : ∀ line ∈ lines, ∃ cluster ∈ clusters,
      line ∈ data.layerClusterLines h layer cluster) :
    lines.card ≤ cap ^ 2 := by
  refine le_trans
    (card_le_card_mul_of_covered h layer clusters lines cap hcap hcover) ?_
  calc clusters.card * cap ≤ cap * cap := Nat.mul_le_mul_right _ hcard
    _ = cap ^ 2 := (sq cap).symm

/-! ## Discharging the covering hypothesis -/

/-- A line carrying a layer `C`-atom belongs to that atom's cluster.

`layerClusterOf` is total: it is the component map of the layer `C`-skeleton, so
every layer `C`-atom lies in exactly one cluster.  The line therefore lands in
that cluster's line set by definition. -/
theorem mem_layerClusterLines_layerClusterOf (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerCAtom layer) (line : data.incidence.Line)
    (hon : data.incidence.AtomOnLine atom.1.1 line) :
    line ∈ data.layerClusterLines h layer
      (data.layerClusterOf h layer atom) := by
  classical
  simp only [layerClusterLines, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, atom,
    (data.mem_layerClusterCAtoms h layer _ atom).mpr rfl, hon⟩

/-- **The covering hypothesis, reduced to a more primitive one.**

The earlier counting lemmas take as a hypothesis that each line of the family is
covered by some cluster.  That is now derivable from the more primitive
condition that each line carries a `C`-atom of the layer -- which is a statement
about the incidence data alone, with no reference to the cluster decomposition.

This is a genuine weakening of what a caller must supply, not a renaming: the
cluster decomposition no longer appears in the hypothesis. -/
theorem covered_of_hasLayerCAtom (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lines : Finset data.incidence.Line)
    (hlines : ∀ line ∈ lines, ∃ atom : data.LayerCAtom layer,
      data.incidence.AtomOnLine atom.1.1 line) :
    ∀ line ∈ lines, ∃ cluster ∈ data.layerClusterFinset h layer,
      line ∈ data.layerClusterLines h layer cluster := by
  intro line hline
  obtain ⟨atom, hon⟩ := hlines line hline
  exact ⟨data.layerClusterOf h layer atom,
    Finset.mem_univ _,
    mem_layerClusterLines_layerClusterOf h layer atom line hon⟩

/-- The multiplicative step with the primitive hypothesis in place.

Every cluster of the layer is available, so the count is against the total
number of clusters. -/
theorem card_le_card_layerClusterFinset_mul (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lines : Finset data.incidence.Line) (cap : ℕ)
    (hcap : ∀ cluster : data.LayerCluster h layer,
      data.layerClusterParticleNumber h layer cluster ≤ cap)
    (hlines : ∀ line ∈ lines, ∃ atom : data.LayerCAtom layer,
      data.incidence.AtomOnLine atom.1.1 line) :
    lines.card ≤ (data.layerClusterFinset h layer).card * cap :=
  card_le_card_mul_of_covered h layer _ lines cap
    (fun cluster _ => hcap cluster)
    (covered_of_hasLayerCAtom h layer lines hlines)

/-! ## Counting the components of a layer -/

/-- A line meets at most one component of the layer.

This is stated rather than proved, and it is the single structural fact the
component count below needs.  It is not automatic: `LayerComponent` is a
component of the *bond* graph on the layer's atoms, while a particle line may
carry several atoms, and nothing in `BondComponent` makes the atoms of one line
bond-connected.  Whether the development's `WellFormed` conditions force it is a
separate question, not settled here. -/
def MoleculeData.LineMeetsAtMostOneLayerComponent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : Prop :=
  ∀ (line : data.incidence.Line) (first second : data.LayerComponent layer),
    data.LineMeetsLayerComponent layer first line →
    data.LineMeetsLayerComponent layer second line → first = second

/-- **The component count of a layer.**

Definition 3.20(1b) says every component of the layer is met by some line
crossing that layer.  With the uniqueness above, choosing such a line is
injective, so there are at most as many components as crossing lines -- and
Definition 3.20(1a) bounds the crossing lines by `particleCap`.

This is the step the source states as "each component must contain a root
particle line, and there are `s_ell' <= A_ell'` of them". -/
theorem card_layerComponent_le_card_linesCrossingAt
    (layer : AtomLayer data.layers.bounds)
    (hmeets : ∀ component : data.LayerComponent layer,
      ∃ rootLine ∈ data.layers.linesCrossingAt layer,
        data.LineMeetsLayerComponent layer component rootLine)
    (huniq : data.LineMeetsAtMostOneLayerComponent layer) :
    Fintype.card (data.LayerComponent layer) ≤
      (data.layers.linesCrossingAt layer).card := by
  classical
  choose rootLine hmem hmeet using hmeets
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn rootLine (fun c _ => hmem c) ?_
  intro first _ second _ hEq
  exact huniq (rootLine first) first second (hmeet first)
    (by rw [hEq]; exact hmeet second)

/-! ## Collisions inside a cluster -/

/-- A cluster has at most one more collision than it has bonds.

This is Definition 3.13's excess identity read through nonnegativity of the
circuit rank, which Remark 3.14 supplies.  It holds with no cap hypothesis. -/
theorem card_layerClusterCAtoms_le_card_layerClusterBonds
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    (data.layerClusterCAtoms h layer cluster).card ≤
      (data.layerClusterBonds h layer cluster).card + 1 := by
  have hid := data.layerClusterRecollisionNumber_eq_card_excess h layer cluster
  have hnn := data.layerClusterRecollisionNumber_nonneg h layer cluster
  rw [hid] at hnn
  omega

/-- Under the Definition 3.20(1a) recollision cap, a cluster has at most
`recollisionCap` more bonds than collisions, less one. -/
theorem card_layerClusterBonds_le_of_recollisionCap
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) (recollisionCap : ℕ)
    (hcap : data.layerClusterRecollisionNumber h layer cluster ≤
      (recollisionCap : ℤ)) :
    (data.layerClusterBonds h layer cluster).card + 1 ≤
      (data.layerClusterCAtoms h layer cluster).card + recollisionCap := by
  have hid := data.layerClusterRecollisionNumber_eq_card_excess h layer cluster
  rw [hid] at hcap
  omega

end Boltzmann.Molecule
