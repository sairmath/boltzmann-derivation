module

public import Boltzmann.Molecule.ExactDefinition320SizeBound
public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.ClusterBondGraphComparison

/-!
# Track B, gate B2.1: parameter-only bounds on every raw carrier count

Locked source: arXiv:2408.07818v3, Proposition 7.2, proof part 1 (printed
page 63): "each cluster of `M_ell'` has at most `Lambda_ell'` particle lines
and at most `Lambda_ell' + Gamma` collisions ... each `M_ell'` has at most
`A_ell' Lambda_ell'^2` particle lines and `2 A_ell' Lambda_ell'^2` collisions",
and its conclusion "|M| <= |log eps|^{C*}".  Definition 3.20(1c) (page 31)
makes each layer's auxiliary cluster graph a forest, so the layer O-atoms,
which are exactly its edges, are at most its clusters.  The initial-link
graph on `p(M_1)` is also a forest, so the initial links are at most `|M_1|_p`.
Definition 3.1(5a) (page 26) gives every atom four ports.

All bounds below depend only on the displayed parameters and the corrected
predicate `MoleculeData.ExactIsFRepresentative`.  The per-layer collision
bound reuses the committed single-layer Definition-5.7 collision bound through
the committed actual temporal cut and its complete cluster-carrier bridges; it
is coarser than the paper's `Lambda + Gamma` per cluster but has the same
polynomial character.  No finiteness, enumeration or Proposition 7.2 claim
is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

/-! ## Raw incidence counting identities under the arity certificates -/

namespace RawIncidence

/-- Definition 3.1(5a): the ports are exactly four per atom. -/
theorem portCount_eq_four_mul_atomCount (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.portCount = 4 * M.atomCount := by
  classical
  rw [← M.card_portFinset, ← M.card_atomFinset,
    Finset.card_eq_sum_card_fiberwise (f := M.portAtom) (s := M.portFinset)
      (t := M.atomFinset) (fun _ _ => by simp)]
  have hfiber : ∀ atom ∈ M.atomFinset,
      (M.portFinset.filter fun port => M.portAtom port = atom).card = 4 :=
    fun atom _ => M.card_portsAtAtom htop hbottom atom
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- An edge without any port is an empty end. -/
theorem edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (edge : M.Edge)
    (hempty : M.portsOfEdge edge = ∅) : M.edgeForm edge = .emptyEnd := by
  cases hform : M.edgeForm edge with
  | bond =>
      exfalso
      have hcard := hpath.bondOrientation.bottomPort_card edge hform
      obtain ⟨port, hport⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
      have hmem : port ∈ M.portsOfEdge edge := by
        rw [M.mem_portsOfEdge]
        exact ((M.mem_portsOfEdgeOnSide edge .bottom port).mp hport).1
      rw [hempty] at hmem
      exact Finset.notMem_empty port hmem
  | nonemptyEnd status =>
      exfalso
      have hcard := hpath.nonemptyEndArity edge status hform
      obtain ⟨port, hport⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
      rw [hempty] at hport
      exact Finset.notMem_empty port hport
  | emptyEnd => rfl

/-- Two portless edges of one particle line coincide: each is the unique
bottom end of that line. -/
theorem eq_of_portsOfEdge_eq_empty_of_lineOfEdge_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.Edge}
    (hfirst : M.portsOfEdge first = ∅) (hsecond : M.portsOfEdge second = ∅)
    (hline : M.lineOfEdge first = M.lineOfEdge second) :
    first = second := by
  have hunique := hpath.lineEnds.existsUnique_bottomEnd (M.lineOfEdge first)
  exact hunique.unique
    ⟨M.emptyEnd_mem_bottomEndEdges
      (M.edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty hpath first hfirst), rfl⟩
    ⟨M.emptyEnd_mem_bottomEndEdges
      (M.edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty hpath second hsecond),
      hline.symm⟩

/-- Every edge either carries a port or is the empty end of its own line, so
the edges are at most the ports plus the lines. -/
theorem edgeCount_le_portCount_add_lineCount (M : RawIncidence)
    (hpath : M.LinePathWellFormed) :
    M.edgeCount ≤ M.portCount + M.lineCount := by
  classical
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := M.edgeFinset) (fun edge => (M.portsOfEdge edge).Nonempty)
  have hported : (M.edgeFinset.filter fun edge => (M.portsOfEdge edge).Nonempty).card ≤
      M.portCount := by
    rw [← M.card_portFinset]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := M.portEdge))
    intro edge hedge
    obtain ⟨port, hport⟩ := (Finset.mem_filter.mp hedge).2
    exact Finset.mem_image.mpr ⟨port, M.mem_portFinset port,
      (M.mem_portsOfEdge edge port).mp hport⟩
  have hportless :
      (M.edgeFinset.filter fun edge => ¬ (M.portsOfEdge edge).Nonempty).card ≤
        M.lineCount := by
    rw [← M.card_lineFinset]
    refine Finset.card_le_card_of_injOn M.lineOfEdge
      (fun edge _ => M.mem_lineFinset _) ?_
    intro first hfirst second hsecond hline
    exact M.eq_of_portsOfEdge_eq_empty_of_lineOfEdge_eq hpath
      (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hfirst).2)
      (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hsecond).2) hline
  rw [← M.card_edgeFinset, ← hsplit]
  omega

end RawIncidence

namespace MoleculeData

/-! ## Layer atoms split into retained C-atoms and deleted O-atoms -/

/-- The C-atoms of a layer, counted inside the layer atom finset. -/
theorem card_layerCAtom_eq_card_filter (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.LayerCAtom layer) =
      ((data.layers.atomsAt layer).filter fun atom =>
        data.incidence.atomKind atom = .C).card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun atom : data.incidence.Atom => data.incidence.atomKind atom = .C)
    (fun atom => data.layers.atomLayer atom = layer))]
  apply Fintype.card_of_subtype
  intro atom
  simp only [Finset.mem_filter, LayerData.mem_atomsAt]
  exact and_comm

/-- The O-atoms of a layer, counted inside the layer atom finset. -/
theorem card_layerOAtom_eq_card_filter (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.LayerOAtom layer) =
      ((data.layers.atomsAt layer).filter fun atom =>
        data.incidence.atomKind atom = .O).card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun atom : data.incidence.Atom => data.incidence.atomKind atom = .O)
    (fun atom => data.layers.atomLayer atom = layer))]
  apply Fintype.card_of_subtype
  intro atom
  simp only [Finset.mem_filter, LayerData.mem_atomsAt]
  exact and_comm

/-- Every layer atom is a C-atom or an O-atom. -/
theorem card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    (data.layers.atomsAt layer).card =
      Fintype.card (data.LayerCAtom layer) + Fintype.card (data.LayerOAtom layer) := by
  classical
  rw [data.card_layerCAtom_eq_card_filter, data.card_layerOAtom_eq_card_filter]
  have hneg : ((data.layers.atomsAt layer).filter fun atom =>
      data.incidence.atomKind atom = .O) =
      (data.layers.atomsAt layer).filter fun atom =>
        ¬ data.incidence.atomKind atom = .C := by
    apply Finset.filter_congr
    intro atom _
    cases data.incidence.atomKind atom <;> simp
  rw [hneg]
  exact (Finset.card_filter_add_card_filter_not
    (s := data.layers.atomsAt layer) fun atom => data.incidence.atomKind atom = .C).symm

/-- The atoms are exactly partitioned by their unique physical layer. -/
theorem atomCount_eq_sum_card_atomsAt (data : MoleculeData) :
    data.incidence.atomCount =
      ∑ layer : AtomLayer data.layers.bounds, (data.layers.atomsAt layer).card := by
  classical
  rw [← data.incidence.card_atomFinset,
    Finset.card_eq_sum_card_fiberwise (f := data.layers.atomLayer)
      (s := data.incidence.atomFinset) (t := Finset.univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun layer _ => ?_
  congr 1

/-! ## Layer O-atoms through the forest clause (1c) -/

/-- Definition 3.20(1c): the layer O-atoms are the edges of a forest on the
exact clusters, hence at most the number of exact clusters. -/
theorem card_layerOAtom_le_card_exactLayerCluster (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (hforest : data.ExactLayerClusterGraphIsForest h layer) :
    Fintype.card (data.LayerOAtom layer) ≤
      Fintype.card (data.ExactLayerCluster layer) := by
  have hzero := (data.exactLayerClusterGraphCircuitRank_eq_zero_iff_isForest
    h layer).mpr hforest
  unfold exactLayerClusterGraphCircuitRank
    Boltzmann.Combinatorics.FiniteUndirectedMultigraph.circuitRank at hzero
  have hcomponent := Int.natCast_nonneg
    (Fintype.card (data.exactLayerAuxiliaryClusterMultigraph h layer).Component)
  omega

/-- The exact clusters of a layer are covered by the clusters of its complete
components. -/
theorem card_exactLayerCluster_le_sum_exactLayerComponentClusterNumber
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.ExactLayerCluster layer) ≤
      ∑ component : data.ExactLayerComponent layer,
        data.exactLayerComponentClusterNumber layer component := by
  classical
  have hcover : (Finset.univ : Finset (data.ExactLayerCluster layer)) ⊆
      Finset.univ.biUnion (data.exactLayerClustersInComponent layer) := by
    intro cluster _
    exact Finset.mem_biUnion.mpr
      ⟨data.exactLayerClusterToComponent layer cluster, Finset.mem_univ _, by simp⟩
  calc
    Fintype.card (data.ExactLayerCluster layer)
        = (Finset.univ : Finset (data.ExactLayerCluster layer)).card :=
          Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion (data.exactLayerClustersInComponent layer)).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ component : data.ExactLayerComponent layer,
          data.exactLayerComponentClusterNumber layer component :=
          Finset.card_biUnion_le

/-- Under the corrected clause (1a) and the first conjunct of clause (1b), a
layer has at most `A_ell' Lambda_ell'` exact clusters. -/
theorem card_exactLayerCluster_le_particleCap_mul_clusterCap
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseA : ExactDefinition320ClauseAAt parameters data h layer)
    (clauseB : data.Definition320ClauseBAt h layer) :
    Fintype.card (data.ExactLayerCluster layer) ≤
      parameters.particleCap layer.1 * parameters.clusterCap layer.1 := by
  classical
  calc
    Fintype.card (data.ExactLayerCluster layer)
        ≤ ∑ component : data.ExactLayerComponent layer,
            data.exactLayerComponentClusterNumber layer component :=
          data.card_exactLayerCluster_le_sum_exactLayerComponentClusterNumber layer
    _ ≤ ∑ _component : data.ExactLayerComponent layer,
          parameters.clusterCap layer.1 :=
          Finset.sum_le_sum fun component _ => Nat.le_of_lt (clauseA.2.1 component)
    _ = Fintype.card (data.ExactLayerComponent layer) * parameters.clusterCap layer.1 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ ≤ (data.layers.linesCrossingAt layer).card * parameters.clusterCap layer.1 :=
          Nat.mul_le_mul_right _
            (data.card_exactLayerComponent_le_card_linesCrossingAt h layer clauseB)
    _ ≤ parameters.particleCap layer.1 * parameters.clusterCap layer.1 :=
          Nat.mul_le_mul_right _ clauseA.1

/-- Layer O-atoms are bounded by `A_ell' Lambda_ell'` from clauses (1a)--(1c). -/
theorem card_layerOAtom_le_particleCap_mul_clusterCap
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseA : ExactDefinition320ClauseAAt parameters data h layer)
    (clauseB : data.Definition320ClauseBAt h layer)
    (hforest : data.ExactLayerClusterGraphIsForest h layer) :
    Fintype.card (data.LayerOAtom layer) ≤
      parameters.particleCap layer.1 * parameters.clusterCap layer.1 :=
  le_trans (data.card_layerOAtom_le_card_exactLayerCluster h layer hforest)
    (data.card_exactLayerCluster_le_particleCap_mul_clusterCap
      parameters h layer clauseA clauseB)

/-! ## Initial links through the forest clause (1c) -/

/-- With lowest layer `1`, the initial links are the edges of a forest on
`p(M_1)`, hence at most `|M_1|_p`. -/
theorem linkCount_le_card_linesOccurringAt_bottom (data : MoleculeData)
    (h : data.WellFormed) (hLo : data.layers.bounds.ellLo = 1)
    (hforest : data.BottomInitialLinkGraphIsForest h) :
    data.incidence.linkCount ≤
      (data.layers.linesOccurringAt data.layers.bounds.bottom).card := by
  have hzero := (data.bottomInitialLinkCircuitRank_eq_zero_iff_isForest h).mpr hforest
  rw [data.bottomInitialLinkCircuitRank_eq_card_formula,
    data.bottomInitialLinkEdgeFinset_eq_linkFinset_of_ellLo_eq_one h hLo,
    data.incidence.card_linkFinset] at hzero
  have hcomponent := Int.natCast_nonneg
    (Fintype.card (data.BottomInitialLinkComponent h))
  omega

end MoleculeData

/-! ## Layer C-atoms through the committed actual temporal cut -/

namespace LabeledMolecule

open Boltzmann.HardSphere

/-- Every atom of the actual one-layer cut lies in its sole physical layer. -/
theorem layerCut_atomLayer_eq_soleLayer (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : (M.layerCut layer).data.incidence.Atom) :
    (M.layerCut layer).data.layers.atomLayer atom =
      M.data.layerCutSoleLayer layer := by
  apply Subtype.ext
  rw [definition57320_atomLayer_eq_top (layerCut_isSingleLayerAt M layer) atom]
  exact (layerCut_isSingleLayerAt M layer).2

/-- The original layer C-atoms are in bijection with all C-atoms of the actual
one-layer cut. -/
theorem card_layerCAtom_eq_card_layerCut_cAtom (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fintype.card (M.data.LayerCAtom layer) =
      Fintype.card (M.layerCut layer).data.incidence.CAtom := by
  rw [Fintype.card_congr (M.data.layerCutLayerCAtomEquiv M.wellFormed layer)]
  exact Fintype.card_congr
    (Equiv.subtypeUnivEquiv fun atom => M.layerCut_atomLayer_eq_soleLayer layer atom.1)

/-- The actual cut has exactly the occurring lines of the selected layer. -/
theorem card_layerCut_line_eq_card_linesOccurringAt (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fintype.card (M.layerCut layer).data.incidence.Line =
      (M.data.layers.linesOccurringAt layer).card := by
  rw [Identity.card]
  exact Fintype.card_coe (M.data.layers.linesOccurringAt layer)

/-- Proposition 7.2, proof part 1, collision count at one layer through the
committed single-layer Definition-5.7 bound: the layer C-atoms are at most
`|M_ell'|_p (1 + Gamma)`. -/
theorem card_layerCAtom_le_card_linesOccurringAt_mul_succ_recollisionCap
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) :
    Fintype.card (M.data.LayerCAtom layer) ≤
      (M.data.layers.linesOccurringAt layer).card * (1 + parameters.recollisionCap) := by
  have hbound := card_cAtom_le_of_definition57ExactEveryClusterWithinBounds
    (layerCutDefinition57Parameters parameters layer.1) (M.layerCut layer)
    (layerCut_clusterBounds_of_clauseA parameters M layer clauseA)
  rw [layerCutDefinition57Parameters_gamma, ← M.card_layerCAtom_eq_card_layerCut_cAtom,
    M.card_layerCut_line_eq_card_linesOccurringAt] at hbound
  exact_mod_cast hbound

/-- Layer C-atoms are bounded by `A_ell' Lambda_ell'^2 (1 + Gamma)` from the
corrected clause (1a) and the first conjunct of clause (1b). -/
theorem card_layerCAtom_le_particleCap_mul_clusterCap_sq_mul_succ_recollisionCap
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed layer) :
    Fintype.card (M.data.LayerCAtom layer) ≤
      parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
        (1 + parameters.recollisionCap) :=
  le_trans (M.card_layerCAtom_le_card_linesOccurringAt_mul_succ_recollisionCap
      parameters layer clauseA)
    (Nat.mul_le_mul_right _
      (MoleculeData.card_linesOccurringAt_le_particleCap_mul_clusterCap_sq
        parameters M.data M.wellFormed layer clauseA clauseB))

end LabeledMolecule

/-! ## Whole-molecule raw carrier bounds of a corrected regular-F representative -/

namespace MoleculeData

/-- The displayed all-line bound of gate B1. -/
def Definition320Parameters.exactFLineBound (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell,
    parameters.particleCap k * parameters.clusterCap k ^ 2

/-- The per-layer atom bound `A_k Lambda_k^2 (1 + Gamma) + A_k Lambda_k`,
summed over the literal layer interval. -/
def Definition320Parameters.exactFAtomBound (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell,
    (parameters.particleCap k * parameters.clusterCap k ^ 2 *
        (1 + parameters.recollisionCap) +
      parameters.particleCap k * parameters.clusterCap k)

theorem ExactIsFRepresentative.lineCount_le_exactFLineBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactFLineBound :=
  hF.lineCount_le_sum_particleCap_mul_clusterCap_sq

/-- Every layer of a corrected regular-`F` representative has at most
`A_k Lambda_k^2 (1 + Gamma) + A_k Lambda_k` atoms. -/
theorem ExactIsFRepresentative.card_atomsAt_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.layers.atomsAt layer).card ≤
      parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
          (1 + parameters.recollisionCap) +
        parameters.particleCap layer.1 * parameters.clusterCap layer.1 := by
  rw [M.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom layer]
  exact Nat.add_le_add
    (M.card_layerCAtom_le_particleCap_mul_clusterCap_sq_mul_succ_recollisionCap
      parameters layer (hF.2.2.2.1 layer) (hF.2.2.2.2.1 layer))
    (M.data.card_layerOAtom_le_particleCap_mul_clusterCap parameters M.wellFormed layer
      (hF.2.2.2.1 layer) (hF.2.2.2.2.1 layer) (hF.2.2.2.2.2.1.1 layer))

/-- **B2.1 (atoms).**  The complete raw atom carrier of a corrected regular-`F`
representative is bounded by the displayed parameters. -/
theorem ExactIsFRepresentative.atomCount_le_exactFAtomBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.atomCount ≤ parameters.exactFAtomBound := by
  classical
  calc
    M.data.incidence.atomCount
        = ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
          M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          (parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
              (1 + parameters.recollisionCap) +
            parameters.particleCap layer.1 * parameters.clusterCap layer.1) :=
          Finset.sum_le_sum fun layer _ => hF.card_atomsAt_le layer
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          (parameters.particleCap k * parameters.clusterCap k ^ 2 *
              (1 + parameters.recollisionCap) +
            parameters.particleCap k * parameters.clusterCap k) :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2 *
                (1 + parameters.recollisionCap) +
              parameters.particleCap k * parameters.clusterCap k)
    _ = parameters.exactFAtomBound := by
          unfold Definition320Parameters.exactFAtomBound
          rw [hF.1, hF.2.1]

/-- **B2.1 (ports).**  Exactly four ports per atom. -/
theorem ExactIsFRepresentative.portCount_eq_four_mul_atomCount
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (_hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.portCount = 4 * M.data.incidence.atomCount :=
  M.data.incidence.portCount_eq_four_mul_atomCount
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts

theorem ExactIsFRepresentative.portCount_le_four_mul_exactFAtomBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.portCount ≤ 4 * parameters.exactFAtomBound := by
  rw [hF.portCount_eq_four_mul_atomCount]
  exact Nat.mul_le_mul_left 4 hF.atomCount_le_exactFAtomBound

/-- **B2.1 (edges).**  Edges are at most ports plus lines. -/
theorem ExactIsFRepresentative.edgeCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.edgeCount ≤
      4 * parameters.exactFAtomBound + parameters.exactFLineBound :=
  le_trans (M.data.incidence.edgeCount_le_portCount_add_lineCount
      M.wellFormed.linePathWellFormed)
    (Nat.add_le_add hF.portCount_le_four_mul_exactFAtomBound
      hF.lineCount_le_exactFLineBound)

/-- **B2.1 (initial links).**  The initial links are at most `|M_1|_p`, which
the layer-`1` instance of gate B1 bounds by `A_1 Lambda_1^2`. -/
theorem ExactIsFRepresentative.linkCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.linkCount ≤
      parameters.particleCap 1 * parameters.clusterCap 1 ^ 2 := by
  have hbottom : (M.data.layers.bounds.bottom).1 = 1 := hF.1
  refine le_trans (M.data.linkCount_le_card_linesOccurringAt_bottom M.wellFormed hF.1
    hF.2.2.2.2.2.1.2) ?_
  have hlayer := card_linesOccurringAt_le_particleCap_mul_clusterCap_sq parameters
    M.data M.wellFormed M.data.layers.bounds.bottom
    (hF.2.2.2.1 _) (hF.2.2.2.2.1 _)
  rw [hbottom] at hlayer
  exact hlayer

end MoleculeData

end Boltzmann.Molecule
