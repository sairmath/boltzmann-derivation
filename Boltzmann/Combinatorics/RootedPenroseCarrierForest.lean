module

public import Boltzmann.Combinatorics.RootedPenroseCarrierSelection
public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge

/-!
# Actual selection-range forests under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the actual map pi on subsets of the possible-edge set E.
Both source and target retain their independently defined selection and
selectionRange = image of selection over E.powerset. The target range is
not defined as an image of source outputs, and no range inhabitant,
algorithm-alignment, closure, or capacity premise is assumed.

The literal ordered edge equivalence first gives an inverse on ALL finite
edge sets. Every target input subset is decoded to an actual source input
subset; the proved selection theorem then identifies their actual outputs.
This yields the exact SelectionForest equivalence and the rootedPi square
on its paper domain, with both forward and inverse raw-edge readers.

This is bijective carrier renaming, retaining all roots of the two given
data values. It is not deletion of an earlier oversized component, and it
does not prove Case-2 restriction locality or any forbidden/AL-prime or
physical multiplier/operator identity. The statements concern the existing
definitions for every natural capacity, without a source-algorithm claim
at capacity zero.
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

noncomputable section

/-- All finite edge sets are renamed through the same literal edge map.
This equivalence is independent of either selection algorithm. -/
def edgeFinsetEquiv (iso : CarrierIso source target) : Finset Edge ≃ Finset Edge' :=
  iso.edgeOrderIso.toEquiv.finsetCongr

/-- The finite-set equivalence is exactly the existing mapped-edge set. -/
@[simp] theorem edgeFinsetEquiv_apply (iso : CarrierIso source target)
    (G : Finset Edge) : iso.edgeFinsetEquiv G = iso.mapEdges G := rfl

/-- Decode an arbitrary actual target finite edge set through the inverse
of the primitive edge equivalence. -/
def unmapEdges (iso : CarrierIso source target) (G : Finset Edge') : Finset Edge :=
  G.map iso.edgeOrderIso.toEquiv.symm.toEmbedding

/-- Exact inverse-edge membership, including arbitrary target finite sets. -/
@[simp] theorem mem_unmapEdges_iff (iso : CarrierIso source target)
    (G : Finset Edge') (edge : Edge) :
    edge ∈ iso.unmapEdges G ↔ iso.edgeOrderIso edge ∈ G := by
  exact Finset.mem_map_equiv

@[simp] theorem unmapEdges_mapEdges (iso : CarrierIso source target)
    (G : Finset Edge) : iso.unmapEdges (iso.mapEdges G) = G :=
  iso.edgeFinsetEquiv.symm_apply_apply G

@[simp] theorem mapEdges_unmapEdges (iso : CarrierIso source target)
    (G : Finset Edge') : iso.mapEdges (iso.unmapEdges G) = G :=
  iso.edgeFinsetEquiv.apply_symm_apply G

/-- The actual powerset domain is preserved and reflected by edge renaming. -/
theorem mapEdges_subset_iff (iso : CarrierIso source target)
    (G E : Finset Edge) :
    iso.mapEdges G ⊆ iso.mapEdges E ↔ G ⊆ E := by
  exact Finset.map_subset_map

/-- Membership in the two independently specified powersets agrees. -/
theorem mem_powerset_mapEdges_iff (iso : CarrierIso source target)
    (G E : Finset Edge) :
    iso.mapEdges G ∈ (iso.mapEdges E).powerset ↔ G ∈ E.powerset := by
  rw [Finset.mem_powerset, Finset.mem_powerset, iso.mapEdges_subset_iff]

variable [DecidableEq Cluster] [DecidableEq Cluster']

/-- The EXISTING target selection range consists exactly of the mapped
source outputs. Every target input witness is decoded, not assumed aligned. -/
theorem mem_selectionRange_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (E F : Finset Edge) :
    iso.mapEdges F ∈ target.selectionRange Lambda (iso.mapEdges E) ↔
      F ∈ source.selectionRange Lambda E := by
  classical
  unfold RootedTruncatedPenroseData.selectionRange
  constructor
  · intro member
    obtain ⟨targetInput, inputMember, outputEq⟩ := Finset.mem_image.mp member
    have sourceInputSubset : iso.unmapEdges targetInput ⊆ E := by
      apply (iso.mapEdges_subset_iff (iso.unmapEdges targetInput) E).mp
      simpa only [iso.mapEdges_unmapEdges] using
        (Finset.mem_powerset.mp inputMember)
    have sourceOutputEq :
        source.selection Lambda (iso.unmapEdges targetInput) = F := by
      apply iso.edgeFinsetEquiv.injective
      change iso.mapEdges (source.selection Lambda (iso.unmapEdges targetInput)) =
        iso.mapEdges F
      rw [← iso.selection_eq_map Lambda (iso.unmapEdges targetInput),
        iso.mapEdges_unmapEdges]
      exact outputEq
    exact Finset.mem_image.mpr
      ⟨iso.unmapEdges targetInput, Finset.mem_powerset.mpr sourceInputSubset,
        sourceOutputEq⟩
  · intro member
    obtain ⟨input, inputMember, outputEq⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr
      ⟨iso.mapEdges input, (iso.mem_powerset_mapEdges_iff input E).mpr inputMember, ?_⟩
    exact (iso.selection_eq_map Lambda input).trans (congrArg iso.mapEdges outputEq)

/-- Decoder form for every target output candidate, rather than only
candidates already presented as mapped source finite sets. -/
theorem mem_selectionRange_iff_source (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (F : Finset Edge') :
    F ∈ target.selectionRange Lambda (iso.mapEdges E) ↔
      iso.unmapEdges F ∈ source.selectionRange Lambda E := by
  simpa only [iso.mapEdges_unmapEdges] using
    iso.mem_selectionRange_iff Lambda E (iso.unmapEdges F)

/-- The exact finite range of the independently computed target selection
is the literal image of the original range. -/
theorem selectionRange_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) :
    target.selectionRange Lambda (iso.mapEdges E) =
      (source.selectionRange Lambda E).map iso.edgeFinsetEquiv.toEmbedding := by
  classical
  ext targetForest
  rw [Finset.mem_map_equiv]
  exact iso.mem_selectionRange_iff_source Lambda E targetForest

/-- Actual source and target SelectionForest carriers are equivalent.
Their memberships refer to the independently computed selection ranges. -/
def selectionForestEquiv (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) :
    source.SelectionForest Lambda E ≃
      target.SelectionForest Lambda (iso.mapEdges E) :=
  iso.edgeFinsetEquiv.subtypeEquiv fun F =>
    (iso.mem_selectionRange_iff Lambda E F).symm

/-- The forward forest reader is the same original finite raw-edge map. -/
@[simp] theorem selectionForestEquiv_val (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (F : source.SelectionForest Lambda E) :
    (iso.selectionForestEquiv Lambda E F).1 = iso.mapEdges F.1 := rfl

/-- The inverse forest reader decodes precisely the target's actual raw
edge identities, not a chosen range witness or a cardinality substitute. -/
@[simp] theorem selectionForestEquiv_symm_val (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge)
    (F : target.SelectionForest Lambda (iso.mapEdges E)) :
    ((iso.selectionForestEquiv Lambda E).symm F).1 = iso.unmapEdges F.1 := rfl

/-- Each mapped selected forest contains exactly the mapped original edges. -/
theorem selectionForestEquiv_mem_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (E : Finset Edge) (F : source.SelectionForest Lambda E)
    (edge : Edge) :
    iso.edgeOrderIso edge ∈ (iso.selectionForestEquiv Lambda E F).1 ↔
      edge ∈ F.1 :=
  iso.mem_mapEdges_iff F.1 edge

/-- The actual Penrose maps commute on their paper domain `G ∈ E.powerset`.
The two values are computed by the existing rootedPi definitions. -/
theorem selectionForestEquiv_rootedPi_of_mem (iso : CarrierIso source target)
    (Lambda : ℕ) (E G : Finset Edge) (member : G ∈ E.powerset) :
    iso.selectionForestEquiv Lambda E (source.rootedPi Lambda E G) =
      target.rootedPi Lambda (iso.mapEdges E) (iso.mapEdges G) := by
  apply Subtype.ext
  rw [iso.selectionForestEquiv_val,
    source.rootedPi_val_of_mem Lambda E member,
    target.rootedPi_val_of_mem Lambda (iso.mapEdges E)
      ((iso.mem_powerset_mapEdges_iff G E).mpr member)]
  exact (iso.selection_eq_map Lambda G).symm

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
