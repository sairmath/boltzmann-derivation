module

public import Boltzmann.HardSphere.Proposition72ActualLayerExtraBonds
public import Boltzmann.Estimates.ActualCrossLayerBondCount
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# The original whole bond rank is paid by the original bare rho

Keep the literal spanning forest in each original layer. Their union is a
forest on all original atoms: a kept edge's child determines its layer,
and the ranked certificate is the certificate in that same layer. Every
dropped bond has its original identity in either the cross-layer carrier
or the complement of exactly one layer forest. No source-family budget or
target graph condition is supplied. Empty lines introduce no bond edges;
the zero-atom case uses the same finite carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open Boltzmann.Molecule.ActualLayerBoundaryCopyCount
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private abbrev WholeBond (M : LabeledMolecule) :=
  M.data.incidence.BondIn M.wellFormed.bondOrientation Finset.univ

private abbrev WholeVertex (M : LabeledMolecule) :=
  M.data.incidence.AtomIn Finset.univ

private abbrev LayerBond (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)

private abbrev wholeGraph (M : LabeledMolecule) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation Finset.univ

private abbrev layerGraph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)

private abbrev LayerKept (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  {bond : LayerBond M layer // bond ∈ (layerGraph M layer).spanningForestEdges}

private abbrev ForestCode (M : LabeledMolecule) :=
  Σ layer : AtomLayer M.data.layers.bounds, LayerKept M layer

private def wholeName (M : LabeledMolecule) {layer : AtomLayer M.data.layers.bounds}
    (bond : LayerBond M layer) : WholeBond M :=
  ⟨bond.1, (M.data.incidence.mem_bondsWithin M.wellFormed.bondOrientation Finset.univ _).mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

private def forestName (M : LabeledMolecule) (code : ForestCode M) : WholeBond M :=
  wholeName M code.2.1

private def keptBonds (M : LabeledMolecule) : Finset (WholeBond M) :=
  Finset.univ.filter fun bond => ∃ code : ForestCode M, forestName M code = bond

private theorem mem_keptBonds (M : LabeledMolecule) (bond : WholeBond M) :
    bond ∈ keptBonds M ↔ ∃ code : ForestCode M, forestName M code = bond := by
  simp only [keptBonds, Finset.mem_filter, Finset.mem_univ, true_and]

private abbrev KeptBond (M : LabeledMolecule) := {bond : WholeBond M // bond ∈ keptBonds M}

private def keptCode (M : LabeledMolecule) (bond : KeptBond M) : ForestCode M :=
  Classical.choose ((mem_keptBonds M bond.1).mp bond.2)

private theorem keptCode_read (M : LabeledMolecule) (bond : KeptBond M) :
    forestName M (keptCode M bond) = bond.1 :=
  Classical.choose_spec ((mem_keptBonds M bond.1).mp bond.2)

private theorem keptCode_injective (M : LabeledMolecule) : Function.Injective (keptCode M) := by
  intro first second equal
  apply Subtype.ext
  have names := congrArg (forestName M) equal
  simpa only [keptCode_read] using names

private def layerCertificate (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    ((layerGraph M layer).edgeSubgraph (layerGraph M layer).spanningForestEdges).RankedForestCertificate :=
  FiniteUndirectedMultigraph.rankedForestCertificateOfForest _
    (proposition72ActualLayerSpanningForest M layer)

private def liftedParent (M : LabeledMolecule) (code : ForestCode M) : WholeVertex M :=
  ⟨((layerCertificate M code.1).edgeParent code.2).1, Finset.mem_univ _⟩

private def liftedChild (M : LabeledMolecule) (code : ForestCode M) : WholeVertex M :=
  ⟨((layerCertificate M code.1).edgeChild code.2).1, Finset.mem_univ _⟩

private theorem liftedChild_layer (M : LabeledMolecule) (code : ForestCode M) :
    M.data.layers.atomLayer (liftedChild M code).1 = code.1 :=
  (M.data.layers.mem_atomsAt code.1 _).mp ((layerCertificate M code.1).edgeChild code.2).2

private theorem liftedChild_injective (M : LabeledMolecule) : Function.Injective (liftedChild M) := by
  rintro ⟨firstLayer, first⟩ ⟨secondLayer, second⟩ equal
  have layers : firstLayer = secondLayer :=
    (liftedChild_layer M ⟨firstLayer, first⟩).symm.trans
      ((congrArg (fun vertex : WholeVertex M => M.data.layers.atomLayer vertex.1) equal).trans
        (liftedChild_layer M ⟨secondLayer, second⟩))
  subst secondLayer
  have children : (layerCertificate M firstLayer).edgeChild first =
      (layerCertificate M firstLayer).edgeChild second :=
    Subtype.ext (congrArg (fun vertex : WholeVertex M => vertex.val) equal)
  have edges := (layerCertificate M firstLayer).edgeChild_injective children
  cases edges
  rfl

private def wholeRank (M : LabeledMolecule) (vertex : WholeVertex M) : ℕ :=
  (layerCertificate M (M.data.layers.atomLayer vertex.1)).rank
    ⟨vertex.1, (M.data.layers.mem_atomsAt _ _).mpr rfl⟩

private theorem wholeRank_atLayer (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (vertex : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    wholeRank M ⟨vertex.val, Finset.mem_univ _⟩ = (layerCertificate M layer).rank vertex := by
  rcases vertex with ⟨atom, inLayer⟩
  have layerRead : M.data.layers.atomLayer atom = layer :=
    (M.data.layers.mem_atomsAt layer atom).mp inLayer
  subst layer
  rfl

private theorem wholeRank_parent (M : LabeledMolecule) (code : ForestCode M) :
    wholeRank M (liftedParent M code) =
      (layerCertificate M code.1).rank ((layerCertificate M code.1).edgeParent code.2) := by
  exact wholeRank_atLayer M code.1 ((layerCertificate M code.1).edgeParent code.2)

private theorem wholeRank_child (M : LabeledMolecule) (code : ForestCode M) :
    wholeRank M (liftedChild M code) =
      (layerCertificate M code.1).rank ((layerCertificate M code.1).edgeChild code.2) := by
  exact wholeRank_atLayer M code.1 ((layerCertificate M code.1).edgeChild code.2)

private theorem lifted_connects (M : LabeledMolecule) (code : ForestCode M) :
    (wholeGraph M).Connects (forestName M code) (liftedParent M code) (liftedChild M code) := by
  have localConnection := (layerCertificate M code.1).connects code.2
  change (layerGraph M code.1).endpoints code.2.1 = _ at localConnection
  have lifted := congrArg
    (Sym2.map (fun atom : M.data.incidence.AtomIn (M.data.layers.atomsAt code.1) =>
      (⟨atom.1, Finset.mem_univ _⟩ : WholeVertex M))) localConnection
  exact lifted

private theorem kept_isForest (M : LabeledMolecule) :
    ((wholeGraph M).edgeSubgraph (keptBonds M)).IsForest := by
  apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  refine {
    rank := wholeRank M
    edgeParent := fun bond => liftedParent M (keptCode M bond)
    edgeChild := fun bond => liftedChild M (keptCode M bond)
    connects := ?_
    rank_decreases := ?_
    edgeChild_injective := (liftedChild_injective M).comp (keptCode_injective M) }
  · intro bond
    have connected := lifted_connects M (keptCode M bond)
    change (wholeGraph M).Connects bond.val
      (liftedParent M (keptCode M bond)) (liftedChild M (keptCode M bond))
    simpa only [keptCode_read] using connected
  · intro bond
    rw [wholeRank_parent, wholeRank_child]
    exact (layerCertificate M (keptCode M bond).1).rank_decreases (keptCode M bond).2

private abbrev DroppedBond (M : LabeledMolecule) :=
  {bond : WholeBond M // bond ∈ Finset.univ \ keptBonds M}

private abbrev LayerExtra (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  {bond : LayerBond M layer // bond ∈ Finset.univ \ (layerGraph M layer).spanningForestEdges}

private abbrev DroppedCode (M : LabeledMolecule) :=
  CrossLayerBond M.data ⊕ (Σ layer : AtomLayer M.data.layers.bounds, LayerExtra M layer)

private def parentLayer (M : LabeledMolecule) (bond : WholeBond M) :=
  M.data.layers.atomLayer (M.wellFormed.bondOrientation.parentAtom bond.1)

private def childLayer (M : LabeledMolecule) (bond : WholeBond M) :=
  M.data.layers.atomLayer (M.wellFormed.bondOrientation.childAtom bond.1)

private def sameLayerBond (M : LabeledMolecule) (bond : WholeBond M)
    (same : childLayer M bond = parentLayer M bond) : LayerBond M (parentLayer M bond) :=
  ⟨bond.1, (M.data.incidence.mem_bondsWithin M.wellFormed.bondOrientation _ _).mpr
    ⟨(M.data.layers.mem_atomsAt _ _).mpr rfl, (M.data.layers.mem_atomsAt _ _).mpr same⟩⟩

private theorem sameLayerBond_not_kept (M : LabeledMolecule) (bond : DroppedBond M)
    (same : childLayer M bond.1 = parentLayer M bond.1) :
    sameLayerBond M bond.1 same ∉ (layerGraph M (parentLayer M bond.1)).spanningForestEdges := by
  intro kept
  apply (Finset.mem_sdiff.mp bond.2).2
  apply (mem_keptBonds M bond.1).mpr
  exact ⟨⟨parentLayer M bond.1, sameLayerBond M bond.1 same, kept⟩, Subtype.ext rfl⟩

private def crossLayerName (M : LabeledMolecule) (bond : WholeBond M)
    (different : childLayer M bond ≠ parentLayer M bond) : CrossLayerBond M.data := by
  let h := M.wellFormed.bondOrientation
  have via := h.parentVia_endpoints bond.1
  have weak := M.wellFormed.parentLayersMonotone ⟨bond.1.1, via⟩
  have strict : (childLayer M bond).1 < (parentLayer M bond).1 := by
    have valuesDifferent : (childLayer M bond).1 ≠ (parentLayer M bond).1 :=
      fun equal => different (Subtype.ext equal)
    change (childLayer M bond).1 ≤ (parentLayer M bond).1 at weak
    omega
  exact ⟨bond.1.1, h.parentAtom bond.1, h.childAtom bond.1, via, strict⟩

private def droppedCode (M : LabeledMolecule) (bond : DroppedBond M) : DroppedCode M :=
  if same : childLayer M bond.1 = parentLayer M bond.1 then
    Sum.inr ⟨parentLayer M bond.1, sameLayerBond M bond.1 same,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, sameLayerBond_not_kept M bond same⟩⟩
  else Sum.inl (crossLayerName M bond.1 same)

private theorem crossLayer_isBond (M : LabeledMolecule) (bond : CrossLayerBond M.data) :
    M.data.incidence.edgeForm bond.1 = .bond := by
  obtain ⟨_parent, _child, via, _strict⟩ := bond.2
  exact via.1

private def recoverDropped (M : LabeledMolecule) : DroppedCode M → WholeBond M
  | .inl bond =>
      ⟨⟨bond.1, crossLayer_isBond M bond⟩,
        (M.data.incidence.mem_bondsWithin M.wellFormed.bondOrientation Finset.univ _).mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  | .inr code => wholeName M code.2.1

private theorem recover_droppedCode (M : LabeledMolecule) (bond : DroppedBond M) :
    recoverDropped M (droppedCode M bond) = bond.1 := by
  by_cases same : childLayer M bond.1 = parentLayer M bond.1
  · simp only [droppedCode, dite_eq_left same, recoverDropped, wholeName, sameLayerBond]
  · simp only [droppedCode, dite_eq_right same, recoverDropped, crossLayerName]

private theorem droppedCode_injective (M : LabeledMolecule) : Function.Injective (droppedCode M) := by
  intro first second equal
  apply Subtype.ext
  have names := congrArg (recoverDropped M) equal
  simpa only [recover_droppedCode] using names

private theorem dropped_card_le (M : LabeledMolecule) :
    Fintype.card (DroppedBond M) ≤ Fintype.card (CrossLayerBond M.data) +
      ∑ layer : AtomLayer M.data.layers.bounds, (M.layerRecollisionNumber layer).toNat := by
  have injected := Fintype.card_le_of_injective (droppedCode M) (droppedCode_injective M)
  have codeCard : Fintype.card (DroppedCode M) = Fintype.card (CrossLayerBond M.data) +
      ∑ layer : AtomLayer M.data.layers.bounds, (M.layerRecollisionNumber layer).toNat := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    congr 1
    apply Finset.sum_congr rfl
    intro layer _member
    rw [Fintype.card_coe]
    exact proposition72ActualLayerExtraBonds_card M layer
  exact injected.trans_eq codeCard

/-- The SAME original whole recollision number is bounded by Definition
7.1's original bare rho. Every removed edge has its literal original bond
identity in the layer-extra or cross-layer carrier; no corrected-gain or
source-budget premise is needed. -/
theorem q97_actual_whole_recollision_le_bare_rho (M : LabeledMolecule) :
    (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ).toNat ≤
      M.definition71Rho := by
  have forestRank : ((wholeGraph M).edgeSubgraph (keptBonds M)).circuitRank = 0 :=
    (FiniteUndirectedMultigraph.circuitRank_eq_zero_iff_isForest _).mpr (kept_isForest M)
  have rankBound := (wholeGraph M).circuitRank_le_edgeSubgraph_add (keptBonds M)
  rw [forestRank, zero_add] at rankBound
  change (wholeGraph M).circuitRank ≤
    (Fintype.card (WholeBond M) : ℤ) - ((keptBonds M).card : ℤ) at rankBound
  have counted := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (keptBonds M))
  rw [Finset.card_univ] at counted
  have dropCard : Fintype.card (DroppedBond M) = (Finset.univ \ keptBonds M).card :=
    Fintype.card_coe _
  have rankNatural : (wholeGraph M).circuitRank.toNat ≤ Fintype.card (DroppedBond M) := by
    omega
  rw [M.data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at rankNatural
  have dropped := dropped_card_le M
  have crossing := ActualCrossLayerBondCount.card_crossLayerBond_le_sum_linesCrossingAt
    M.data M.wellFormed
  unfold LabeledMolecule.definition71Rho LabeledMolecule.layerCrossingNumber
  omega

end
end Boltzmann.HardSphere.Proposition97Qualified
