module

public import Boltzmann.Molecule.ExactDefinition320
public import Boltzmann.HardSphere.LayerCutRootConditions

/-!
# Track B, gate B1: corrected-F bound on ALL raw particle lines

Locked source: arXiv:2408.07818v3, Proposition 7.2, proof part 1 (printed
page 63), particle-line half only: "each cluster of `M_ell'` has at most
`Lambda_ell'` particle lines ... Then each component has at most
`Lambda_ell'^2` particle lines ... (as each component has at most `Lambda_ell`
clusters).  Then each `M_ell'` has at most `A_ell' Lambda_ell'^2` particle
lines ... (as each component must contain a root particle line, and there are
`s_ell' <= A_ell'` of them)".  The printed parenthetical writes the cluster
cap with the unprimed subscript `Lambda_ell`; the proof text cites
Definition 3.20(1a)-(1b), and (1a) on printed page 31 bounds the clusters of
each component of `M_ell'` by the per-layer `Lambda_ell'`, which is what the
formal proof uses through `ExactDefinition320ClauseAAt`.  The printed
subscript is recorded, not corrected, in the Track-B handoff.  The collision
half of proof part 1 is not proved here.  Proposition 10.4(5) (printed page
96, first sentence, "each particle line p must belong to some p(M_ell')") is
the third conjunct of the corrected predicate, the named all-line lifespan
boundary; it is what makes the final bound cover the complete raw carrier
`lineCount` and not only the occurring lines of each layer.

Everything below is proved from the corrected predicate
`MoleculeData.ExactIsFRepresentative` alone.  The exact line-based cluster
and component carriers of `ExactDefinition320` are used, so C-empty clusters
and atom-free components are counted, not assumed away.  The single bridge
between bond connectivity through the layer atom set and equality of exact
component owners is the already committed
`Boltzmann.HardSphere.exactLayerComponentOfLine_eq_of_linesConnectedVia`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

namespace LayerBounds

/-- Sum over the dependent physical-layer carrier written as a sum over the
literal index interval `[ellLo : ellHi]`. -/
theorem sum_atomLayer_eq_sum_Icc (bounds : LayerBounds) (f : ℕ → ℕ) :
    ∑ layer : AtomLayer bounds, f layer.1 =
      ∑ k ∈ Finset.Icc bounds.ellLo bounds.ellHi, f k :=
  (Finset.sum_subtype (Finset.Icc bounds.ellLo bounds.ellHi)
    (fun _ => Iff.rfl) f).symm

end LayerBounds

namespace MoleculeData

/-! ## Step 1: every exact complete component is owned by a crossing line -/

/-- The first conjunct of Definition 3.20(1b) gives every complete exact layer
component an owner in `r(M_ell')`.  The component may be an atom-free line
component: then its representative line is itself crossing. -/
theorem exists_crossing_exactLayerComponentOfLine_eq (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer)
    (component : data.ExactLayerComponent layer) :
    ∃ line : data.ExactLayerLine layer,
      line.1 ∈ data.layers.linesCrossingAt layer ∧
        data.exactLayerComponentOfLine layer line = component := by
  refine Quotient.inductionOn component ?_
  intro line
  rcases clauseB.1 line.1 line.2 with ⟨root, rootMember, connected⟩ | crossing
  · let rootLine : data.ExactLayerLine layer :=
      ⟨root, data.layers.linesCrossingAt_subset_linesOccurringAt layer rootMember⟩
    exact ⟨rootLine, rootMember,
      (Boltzmann.HardSphere.exactLayerComponentOfLine_eq_of_linesConnectedVia
        data h layer line rootLine connected).symm⟩
  · exact ⟨line, crossing, rfl⟩

/-! ## Step 2: components are bounded by crossing lines -/

/-- Distinct complete exact components have distinct crossing owners, so the
number of complete components of `M_ell'` is at most `|r(M_ell')|`. -/
theorem card_exactLayerComponent_le_card_linesCrossingAt (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer) :
    Fintype.card (data.ExactLayerComponent layer) ≤
      (data.layers.linesCrossingAt layer).card := by
  classical
  choose owner ownerCrossing ownerComponent using
    data.exists_crossing_exactLayerComponentOfLine_eq h layer clauseB
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun component => (owner component).1)
    (fun component _ => ownerCrossing component) ?_
  intro first _ second _ hEq
  have hOwner : owner first = owner second := Subtype.ext hEq
  rw [← ownerComponent first, ← ownerComponent second, hOwner]

/-! ## Step 3: lines of a component through its exact clusters -/

/-- The occurring lines of a complete component are covered by the lines of
the exact deleted clusters it contains.  A C-empty line is covered by its own
singleton cluster. -/
theorem exactLayerComponentLines_subset_biUnion_clusterLines (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) :
    data.exactLayerComponentLines layer component ⊆
      (data.exactLayerClustersInComponent layer component).biUnion
        (data.exactLayerClusterLines layer) := by
  intro line hline
  rw [data.mem_exactLayerComponentLines] at hline
  refine Finset.mem_biUnion.mpr ⟨data.exactLayerClusterOfLine layer line, ?_, ?_⟩
  · rw [data.mem_exactLayerClustersInComponent,
      data.exactLayerClusterToComponent_clusterOfLine]
    exact hline
  · rw [data.mem_exactLayerClusterLines]

/-- A complete component has at most (number of its exact clusters) times the
per-cluster particle cap many occurring lines. -/
theorem card_exactLayerComponentLines_le_clusterNumber_mul (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) (cap : ℕ)
    (hcluster : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤ cap) :
    (data.exactLayerComponentLines layer component).card ≤
      data.exactLayerComponentClusterNumber layer component * cap := by
  classical
  calc
    (data.exactLayerComponentLines layer component).card
        ≤ ((data.exactLayerClustersInComponent layer component).biUnion
            (data.exactLayerClusterLines layer)).card :=
          Finset.card_le_card
            (data.exactLayerComponentLines_subset_biUnion_clusterLines layer component)
    _ ≤ ∑ cluster ∈ data.exactLayerClustersInComponent layer component,
          (data.exactLayerClusterLines layer cluster).card := Finset.card_biUnion_le
    _ ≤ ∑ _cluster ∈ data.exactLayerClustersInComponent layer component, cap :=
          Finset.sum_le_sum fun cluster _ => hcluster cluster
    _ = data.exactLayerComponentClusterNumber layer component * cap := by
          rw [Finset.sum_const, smul_eq_mul]
          rfl

/-- Under the two component/cluster clauses of the corrected (1a), each complete
component of `M_ell'` has at most `Lambda_ell'^2` occurring particle lines. -/
theorem card_exactLayerComponentLines_le_sq (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) (cap : ℕ)
    (hcomponent : data.exactLayerComponentClusterNumber layer component < cap)
    (hcluster : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤ cap) :
    (data.exactLayerComponentLines layer component).card ≤ cap ^ 2 := by
  refine le_trans
    (data.card_exactLayerComponentLines_le_clusterNumber_mul
      layer component cap hcluster) ?_
  calc
    data.exactLayerComponentClusterNumber layer component * cap ≤ cap * cap :=
      Nat.mul_le_mul_right cap (Nat.le_of_lt hcomponent)
    _ = cap ^ 2 := (sq cap).symm

/-! ## Step 4: the layer bound `|M_ell'|_p <= A_ell' Lambda_ell'^2` -/

/-- The occurring lines of a layer are covered by the lines of its complete
components. -/
theorem card_linesOccurringAt_le_sum_card_exactLayerComponentLines
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds) :
    (data.layers.linesOccurringAt layer).card ≤
      ∑ component : data.ExactLayerComponent layer,
        (data.exactLayerComponentLines layer component).card := by
  classical
  have hcover : (Finset.univ : Finset (data.ExactLayerLine layer)) ⊆
      Finset.univ.biUnion (data.exactLayerComponentLines layer) := by
    intro line _
    exact Finset.mem_biUnion.mpr
      ⟨data.exactLayerComponentOfLine layer line, Finset.mem_univ _, by simp⟩
  calc
    (data.layers.linesOccurringAt layer).card
        = Fintype.card (data.ExactLayerLine layer) :=
          (Fintype.card_coe (data.layers.linesOccurringAt layer)).symm
    _ = (Finset.univ : Finset (data.ExactLayerLine layer)).card :=
          Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion (data.exactLayerComponentLines layer)).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ component : data.ExactLayerComponent layer,
          (data.exactLayerComponentLines layer component).card :=
          Finset.card_biUnion_le

/-- The particle-line half of Proposition 7.2, proof part 1, at one layer: from
the corrected clause (1a) and the first conjunct of clause (1b),
`|M_ell'|_p <= A_ell' Lambda_ell'^2`.  The collision-count half is not proved
here. -/
theorem card_linesOccurringAt_le_particleCap_mul_clusterCap_sq
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseA : ExactDefinition320ClauseAAt parameters data h layer)
    (clauseB : data.Definition320ClauseBAt h layer) :
    (data.layers.linesOccurringAt layer).card ≤
      parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 := by
  classical
  calc
    (data.layers.linesOccurringAt layer).card
        ≤ ∑ component : data.ExactLayerComponent layer,
            (data.exactLayerComponentLines layer component).card :=
          data.card_linesOccurringAt_le_sum_card_exactLayerComponentLines layer
    _ ≤ ∑ _component : data.ExactLayerComponent layer,
          parameters.clusterCap layer.1 ^ 2 :=
          Finset.sum_le_sum fun component _ =>
            data.card_exactLayerComponentLines_le_sq layer component
              (parameters.clusterCap layer.1) (clauseA.2.1 component)
              (fun cluster => (clauseA.2.2 cluster).1)
    _ = Fintype.card (data.ExactLayerComponent layer) *
          parameters.clusterCap layer.1 ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ ≤ (data.layers.linesCrossingAt layer).card *
          parameters.clusterCap layer.1 ^ 2 :=
          Nat.mul_le_mul_right _
            (data.card_exactLayerComponent_le_card_linesCrossingAt h layer clauseB)
    _ ≤ parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 :=
          Nat.mul_le_mul_right _ clauseA.1

/-! ## Step 5: all raw particle lines of a corrected regular-F representative -/

/-- **B1.**  A corrected regular-`F` representative has at most
`sum_{k=1}^{ell} A_k Lambda_k^2` raw particle lines.  The complete raw carrier
`lineCount` is bounded, not merely the atom-bearing or occurring lines, using
only the displayed parameters and the corrected predicate. -/
theorem ExactIsFRepresentative.lineCount_le_sum_particleCap_mul_clusterCap_sq
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.incidence.lineCount ≤
      ∑ k ∈ Finset.Icc 1 parameters.ell,
        parameters.particleCap k * parameters.clusterCap k ^ 2 := by
  classical
  calc
    M.data.incidence.lineCount
        ≤ ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
          M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
            hF.allParticleLinesHaveNonemptyLifespan
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 :=
          Finset.sum_le_sum fun layer _ =>
            card_linesOccurringAt_le_particleCap_mul_clusterCap_sq parameters
              M.data M.wellFormed layer (hF.2.2.2.1 layer) (hF.2.2.2.2.1 layer)
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.particleCap k * parameters.clusterCap k ^ 2 :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2)
    _ = ∑ k ∈ Finset.Icc 1 parameters.ell,
          parameters.particleCap k * parameters.clusterCap k ^ 2 := by
          rw [hF.1, hF.2.1]

end MoleculeData

end Boltzmann.Molecule
