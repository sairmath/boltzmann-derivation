module

public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds

/-!
# The per-layer raw carrier bounds, separated from clause (1a)

Locked source: arXiv:2408.07818v3, Definition 3.20(1a), printed page 31, and
Proposition 7.2, proof part 1, printed page 63.

Every raw carrier bound proved for a corrected regular-`F` representative
consumes exactly three numerical facts about one layer: a cap on the crossing
particle lines, a cap on the number of clusters of each component, and the
per-cluster particle and recollision caps.  The existing proofs read those
facts off `ExactDefinition320ClauseAAt`, and they use the component cluster
cap only through `Nat.le_of_lt`.

This file isolates the three facts as `ExactLayerCarrierBounded` with the
component cluster cap stated non-strictly, reproves the layer line, C-atom,
O-atom and atom bounds from it, and records that clause (1a) implies it.
Definition 3.20(2) caps the top-layer component cluster numbers non-strictly,
with a unique maximizer, so the error family cannot use the strict clause;
this predicate is what both families share.

No representative predicate, whole-molecule bound, finiteness statement,
enumeration, or Proposition 3.25 statement is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The shared per-layer hypothesis -/

/-- The three numerical facts about one layer that every raw carrier bound
consumes.  The component cluster cap is non-strict. -/
def ExactLayerCarrierBounded (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (rootCap clusterCap recollisionCap : ℕ) : Prop :=
  (data.layers.linesCrossingAt layer).card ≤ rootCap ∧
    (∀ component : data.ExactLayerComponent layer,
      data.exactLayerComponentClusterNumber layer component ≤ clusterCap) ∧
    ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤ clusterCap ∧
        data.exactLayerClusterRecollisionNumber h layer cluster ≤ (recollisionCap : ℤ)

/-- The corrected clause (1a) supplies the shared per-layer hypothesis. -/
theorem exactLayerCarrierBounded_of_clauseA
    (parameters : MoleculeData.Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters data h layer) :
    ExactLayerCarrierBounded data h layer (parameters.particleCap layer.1)
      (parameters.clusterCap layer.1) parameters.recollisionCap :=
  ⟨clauseA.1, fun component => Nat.le_of_lt (clauseA.2.1 component), clauseA.2.2⟩

/-! ## Lines -/

/-- A complete component has at most `clusterCap ^ 2` occurring lines under the
non-strict component cluster cap. -/
theorem card_exactLayerComponentLines_le_sq_of_le (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) (cap : ℕ)
    (hcomponent : data.exactLayerComponentClusterNumber layer component ≤ cap)
    (hcluster : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤ cap) :
    (data.exactLayerComponentLines layer component).card ≤ cap ^ 2 := by
  refine le_trans
    (data.card_exactLayerComponentLines_le_clusterNumber_mul layer component cap hcluster) ?_
  calc
    data.exactLayerComponentClusterNumber layer component * cap ≤ cap * cap :=
      Nat.mul_le_mul_right cap hcomponent
    _ = cap ^ 2 := (sq cap).symm

/-- The layer line bound of Proposition 7.2, proof part 1, from the shared
per-layer hypothesis and clause (1b). -/
theorem card_linesOccurringAt_le_of_bounded (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded data h layer rootCap clusterCap recollisionCap)
    (clauseB : data.Definition320ClauseBAt h layer) :
    (data.layers.linesOccurringAt layer).card ≤ rootCap * clusterCap ^ 2 := by
  classical
  calc
    (data.layers.linesOccurringAt layer).card
        ≤ ∑ component : data.ExactLayerComponent layer,
            (data.exactLayerComponentLines layer component).card :=
          data.card_linesOccurringAt_le_sum_card_exactLayerComponentLines layer
    _ ≤ ∑ _component : data.ExactLayerComponent layer, clusterCap ^ 2 :=
          Finset.sum_le_sum fun component _ =>
            card_exactLayerComponentLines_le_sq_of_le data layer component clusterCap
              (hb.2.1 component) (fun cluster => (hb.2.2 cluster).1)
    _ = Fintype.card (data.ExactLayerComponent layer) * clusterCap ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ ≤ (data.layers.linesCrossingAt layer).card * clusterCap ^ 2 :=
          Nat.mul_le_mul_right _
            (data.card_exactLayerComponent_le_card_linesCrossingAt h layer clauseB)
    _ ≤ rootCap * clusterCap ^ 2 := Nat.mul_le_mul_right _ hb.1

/-! ## Clusters and O-atoms -/

/-- The exact layer clusters are bounded by the root and cluster caps. -/
theorem card_exactLayerCluster_le_of_bounded (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded data h layer rootCap clusterCap recollisionCap)
    (clauseB : data.Definition320ClauseBAt h layer) :
    Fintype.card (data.ExactLayerCluster layer) ≤ rootCap * clusterCap := by
  classical
  calc
    Fintype.card (data.ExactLayerCluster layer)
        ≤ ∑ component : data.ExactLayerComponent layer,
            data.exactLayerComponentClusterNumber layer component :=
          data.card_exactLayerCluster_le_sum_exactLayerComponentClusterNumber layer
    _ ≤ ∑ _component : data.ExactLayerComponent layer, clusterCap :=
          Finset.sum_le_sum fun component _ => hb.2.1 component
    _ = Fintype.card (data.ExactLayerComponent layer) * clusterCap := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ ≤ (data.layers.linesCrossingAt layer).card * clusterCap :=
          Nat.mul_le_mul_right _
            (data.card_exactLayerComponent_le_card_linesCrossingAt h layer clauseB)
    _ ≤ rootCap * clusterCap := Nat.mul_le_mul_right _ hb.1

/-- The layer O-atoms are bounded by the root and cluster caps through the
forest clause (1c). -/
theorem card_layerOAtom_le_of_bounded (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded data h layer rootCap clusterCap recollisionCap)
    (clauseB : data.Definition320ClauseBAt h layer)
    (hforest : data.ExactLayerClusterGraphIsForest h layer) :
    Fintype.card (data.LayerOAtom layer) ≤ rootCap * clusterCap :=
  le_trans (data.card_layerOAtom_le_card_exactLayerCluster h layer hforest)
    (card_exactLayerCluster_le_of_bounded data h layer hb clauseB)

/-! ## C-atoms -/

/-- The Definition-5.7 parameters carrying the two caps of the shared
hypothesis. -/
def carrierDefinition57Parameters (clusterCap recollisionCap : ℕ) : Definition57Parameters where
  Lambda := clusterCap
  Gamma := recollisionCap

@[simp] theorem carrierDefinition57Parameters_lambda (clusterCap recollisionCap : ℕ) :
    (carrierDefinition57Parameters clusterCap recollisionCap).Lambda = clusterCap := rfl

@[simp] theorem carrierDefinition57Parameters_gamma (clusterCap recollisionCap : ℕ) :
    (carrierDefinition57Parameters clusterCap recollisionCap).Gamma = recollisionCap := rfl

/-- The per-cluster half of the shared hypothesis, on its own.  The C-atom
bound needs only this much. -/
def ExactLayerClusterCapped (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (clusterCap recollisionCap : ℕ) : Prop :=
  ∀ cluster : data.ExactLayerCluster layer,
    data.exactLayerClusterParticleNumber layer cluster ≤ clusterCap ∧
      data.exactLayerClusterRecollisionNumber h layer cluster ≤ (recollisionCap : ℤ)

theorem ExactLayerCarrierBounded.clusterCapped {data : MoleculeData} {h : data.WellFormed}
    {layer : AtomLayer data.layers.bounds} {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded data h layer rootCap clusterCap recollisionCap) :
    ExactLayerClusterCapped data h layer clusterCap recollisionCap := hb.2.2

/-- The per-cluster caps transport to the actual one-layer cut. -/
theorem layerCut_clusterBounds_of_capped (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) {clusterCap recollisionCap : ℕ}
    (hc : ExactLayerClusterCapped M.data M.wellFormed layer clusterCap recollisionCap) :
    Definition57ExactEveryClusterWithinBounds
      (carrierDefinition57Parameters clusterCap recollisionCap) (M.layerCut layer) := by
  intro cluster
  obtain ⟨original, rfl⟩ := (layerCutDefinition57ClusterEquiv M layer).surjective cluster
  change definition57ExactClusterParticleNumber (M.layerCut layer)
      (layerCutDefinition57ClusterEquiv M layer original) ≤ clusterCap ∧
    definition57ExactClusterRecollisionNumber (M.layerCut layer)
      (layerCutDefinition57ClusterEquiv M layer original) ≤ (recollisionCap : ℤ)
  rw [← layerCutDefinition57ClusterParticleNumber_map,
    ← layerCutDefinition57ClusterRecollisionNumber_map]
  exact hc original

/-- The layer C-atoms are at most the occurring lines times `1 + recollisionCap`,
from the per-cluster caps alone. -/
theorem card_layerCAtom_le_of_capped (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) {clusterCap recollisionCap : ℕ}
    (hc : ExactLayerClusterCapped M.data M.wellFormed layer clusterCap recollisionCap) :
    Fintype.card (M.data.LayerCAtom layer) ≤
      (M.data.layers.linesOccurringAt layer).card * (1 + recollisionCap) := by
  have hbound := card_cAtom_le_of_definition57ExactEveryClusterWithinBounds
    (carrierDefinition57Parameters clusterCap recollisionCap) (M.layerCut layer)
    (layerCut_clusterBounds_of_capped M layer hc)
  rw [carrierDefinition57Parameters_gamma, ← M.card_layerCAtom_eq_card_layerCut_cAtom,
    M.card_layerCut_line_eq_card_linesOccurringAt] at hbound
  exact_mod_cast hbound

/-- The layer C-atoms are at most the occurring lines times `1 + recollisionCap`. -/
theorem card_layerCAtom_le_of_bounded (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded M.data M.wellFormed layer rootCap clusterCap recollisionCap) :
    Fintype.card (M.data.LayerCAtom layer) ≤
      (M.data.layers.linesOccurringAt layer).card * (1 + recollisionCap) :=
  card_layerCAtom_le_of_capped M layer hb.clusterCapped

/-- A layer all of whose atoms are C-atoms has no O-atoms. -/
theorem card_layerOAtom_eq_zero_of_isCAtomSet (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (hC : data.incidence.IsCAtomSet (data.layers.atomsAt layer)) :
    Fintype.card (data.LayerOAtom layer) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun atom => ?_⟩
  have hmem : atom.1.1 ∈ data.layers.atomsAt layer :=
    (data.layers.mem_atomsAt layer atom.1.1).mpr atom.2
  have hcollision := hC atom.1.1 hmem
  have hopen := atom.1.2
  rw [hcollision] at hopen
  exact AtomKind.noConfusion hopen

/-- An all-C layer has at most the occurring lines times `1 + recollisionCap`
atoms. -/
theorem card_atomsAt_le_of_capped_of_isCAtomSet (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) {clusterCap recollisionCap : ℕ}
    (hc : ExactLayerClusterCapped M.data M.wellFormed layer clusterCap recollisionCap)
    (hC : M.data.incidence.IsCAtomSet (M.data.layers.atomsAt layer)) :
    (M.data.layers.atomsAt layer).card ≤
      (M.data.layers.linesOccurringAt layer).card * (1 + recollisionCap) := by
  rw [M.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom layer,
    card_layerOAtom_eq_zero_of_isCAtomSet M.data layer hC, Nat.add_zero]
  exact card_layerCAtom_le_of_capped M layer hc

/-! ## All atoms of one layer -/

/-- The complete atom carrier of one layer, from the shared hypothesis, clause
(1b) and the forest clause (1c). -/
theorem card_atomsAt_le_of_bounded (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    {rootCap clusterCap recollisionCap : ℕ}
    (hb : ExactLayerCarrierBounded M.data M.wellFormed layer rootCap clusterCap recollisionCap)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed layer)
    (hforest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    (M.data.layers.atomsAt layer).card ≤
      rootCap * clusterCap ^ 2 * (1 + recollisionCap) + rootCap * clusterCap := by
  rw [M.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom layer]
  refine Nat.add_le_add ?_
    (card_layerOAtom_le_of_bounded M.data M.wellFormed layer hb clauseB hforest)
  exact le_trans (card_layerCAtom_le_of_bounded M layer hb)
    (Nat.mul_le_mul_right _
      (card_linesOccurringAt_le_of_bounded M.data M.wellFormed layer hb clauseB))

end

end Boltzmann.HardSphere
