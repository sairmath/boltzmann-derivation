module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoSupport
public import Boltzmann.Estimates.ActualLayerPrefixPreservation
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Molecule.ActualPrefixClusterCap
public import Boltzmann.Molecule.ActualPrefixClusterRank

/-!
# The Case A region of Choice 2 on the recLarge target (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11, first case (printed
pp. 140-141): "Consider all the components of `M_{ℓ1}` [...] that contain at
least one cyclic cluster, let them be `X_j` (`1 ≤ j ≤ N`) [...] to cut `X`
into elementary molecules, we argue as Choice 2 in the proof of
Proposition 12.5; however instead of the `Q_j` [...] we consider all the
clusters forming each component of `X`."

On the target `N` of the actual upper-only deletion prefix, layer `ℓ1` is
read through the existing prefix cluster equivalence.  A family of roots of
the positive original clusters (one per complete owner: `roots ⊆ positive`,
the owner map injective on `roots` with the same image as on `positive`, as
supplied by the actual bottom owner-root ledger) gives one Choice 2 setup per
owner, rooted at that positive cluster (`rootSetup`):

* the forest, rank and C-atom of the root are transported by the prefix;
* the setups are pairwise separated in the same layer and untouched at the
  start (`rootSetups_pairwise`);
* their certified cyclic clusters are exactly the non-root positive clusters
  (`rootSetups_cyclic_sum`), and there are `|roots|` of them;
* their union is the Case A region `caseARegion`: the layer atoms whose
  complete component carries a positive original cluster.

`caseA_chain`: on the physical support of the prefix, one original Choice 2
chain from all atoms to the complement of the Case A region, with
`#{4} ≤ |roots|` and `|positive \ roots|` certified blocks.

Nonclaims: no complement run, no root ledger, no Word, no payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-! ## The complete component of a layer atom -/

section Component

variable (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)

/-- The complete layer component of a layer atom (that of its C-cluster, or
of its O-atom), independent of any rooted order. -/
def atomComponent (a : data.incidence.Atom) (h : data.layers.atomLayer a = layer) :
    data.ExactLayerComponent layer :=
  if hc : data.incidence.atomKind a = .C then
    data.exactLayerClusterToComponent layer (data.exactLayerClusterOfCAtom wf layer ⟨⟨a, hc⟩, h⟩)
  else oComponent data wf layer ⟨⟨a, Setup.kind_O_of_not_C hc⟩, h⟩

end Component

/-- The atoms of a setup are the layer atoms of its complete component. -/
theorem Setup.mem_atoms_iff {data : MoleculeData} (X : Setup data) {a : data.incidence.Atom} :
    a ∈ X.atoms ↔ ∃ h : data.layers.atomLayer a = X.layer,
      atomComponent data X.wf X.layer a h = X.component := by
  rw [X.mem_atoms]
  refine exists_congr fun h => ?_
  by_cases hc : data.incidence.atomKind a = .C
  · rw [X.ownerOf_C h hc]
    simp only [atomComponent, dite_eq_left hc]
  · have ho : data.incidence.atomKind a = .O := Setup.kind_O_of_not_C hc
    rw [X.ownerOf_O h ho]
    simp only [atomComponent, dite_eq_right hc]
    rcases X.owner_eq_side ⟨⟨a, ho⟩, h⟩ with eq | eq
    · rw [eq]
      rfl
    · rw [eq, component_sideTwo]

/-- Membership in the union of the atoms of several setups. -/
theorem mem_unionAtoms {data : MoleculeData} (Xs : List (Setup data)) (x : data.incidence.Atom) :
    x ∈ unionAtoms Xs ↔ ∃ X ∈ Xs, x ∈ X.atoms := by
  induction Xs with
  | nil => simp [unionAtoms]
  | cons X rest ih =>
      change x ∈ X.atoms ∪ unionAtoms rest ↔ _
      rw [Finset.mem_union, ih]
      simp only [List.mem_cons, exists_eq_or_imp]

/-! ## The Case A region -/

section Region

variable (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
  (one : AtomLayer M.data.layers.bounds)

/-- The physical layer of the target corresponding to `one`. -/
abbrev targetLayer : AtomLayer N.data.layers.bounds := AtomLayer.cast trace.bounds_eq one

/-- The complete owner, on the target, of an original exact cluster. -/
def clusterOwner (cluster : M.data.ExactLayerCluster one) :
    N.data.ExactLayerComponent (targetLayer M N trace one) :=
  N.data.exactLayerClusterToComponent (targetLayer M N trace one)
    (trace.exactLayerClusterEquiv one cluster)

/-- The original positive-rank exact clusters of `one`. -/
def positiveClusters : Finset (M.data.ExactLayerCluster one) :=
  Finset.univ.filter fun cluster =>
    0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster

/-- The transported rank of an original cluster. -/
theorem target_rank (cluster : M.data.ExactLayerCluster one) :
    N.data.exactLayerClusterRecollisionNumber N.wellFormed (targetLayer M N trace one)
        (trace.exactLayerClusterEquiv one cluster) =
      M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster :=
  ODeletionPrefix.exactLayerClusterRecollisionNumber_map_any trace one cluster

/-- A positive original cluster is, on the target, a cluster with a C-atom. -/
theorem positive_has_cAtom (cluster : M.data.ExactLayerCluster one)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) :
    ∃ a : N.data.LayerCAtom (targetLayer M N trace one),
      N.data.exactLayerClusterOfCAtom N.wellFormed (targetLayer M N trace one) a =
        trace.exactLayerClusterEquiv one cluster := by
  rcases N.data.exactLayerCluster_exists_cAtom_or_cEmptyLine N.wellFormed (targetLayer M N trace one)
      (trace.exactLayerClusterEquiv one cluster) with found | ⟨line, empty, same⟩
  · exact found
  · exfalso
    have rank := target_rank M N trace one cluster
    rw [← same, N.data.exactLayerClusterRecollisionNumber_of_cEmpty _ _ line empty] at rank
    rw [← rank] at positive
    exact lt_irrefl _ positive

/-- **The Choice 2 setup of the owner of a positive original cluster**, rooted
at that cluster. -/
def rootSetup (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (cluster : M.data.ExactLayerCluster one)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) :
    Setup N.data where
  wf := N.wellFormed
  layer := targetLayer M N trace one
  forest := ODeletionPrefix.exactLayerClusterGraphIsForest_target trace one forest
  component := clusterOwner M N trace one cluster
  root := trace.exactLayerClusterEquiv one cluster
  rootMember := (N.data.mem_exactLayerClustersInComponent _ _ _).mpr rfl
  rootC := positive_has_cAtom M N trace one cluster positive

/-- The certified cyclic clusters of a root setup are the other positive
original clusters with the same owner. -/
theorem card_cyclic_rootSetup (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (cluster : M.data.ExactLayerCluster one)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) :
    Fintype.card (rootSetup M N trace one forest cluster positive).Cyclic =
      ((positiveClusters M one).filter fun other =>
        clusterOwner M N trace one other = clusterOwner M N trace one cluster ∧
          other ≠ cluster).card := by
  let e := trace.exactLayerClusterEquiv one
  have key : ∀ c : N.data.ExactLayerCluster (targetLayer M N trace one),
      c ∈ (N.data.exactLayerClustersInComponent (targetLayer M N trace one)
          (clusterOwner M N trace one cluster)).filter (fun c =>
            c ≠ trace.exactLayerClusterEquiv one cluster ∧
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                (targetLayer M N trace one) c) ↔
        c ∈ ((positiveClusters M one).filter fun other =>
          clusterOwner M N trace one other = clusterOwner M N trace one cluster ∧
            other ≠ cluster).map e.toEmbedding := by
    intro c
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_filter, N.data.mem_exactLayerClustersInComponent, positiveClusters,
      Finset.mem_univ, true_and]
    have back : e (e.symm c) = c := e.apply_symm_apply c
    have rank := target_rank M N trace one (e.symm c)
    have owner : clusterOwner M N trace one (e.symm c) =
        N.data.exactLayerClusterToComponent (targetLayer M N trace one) c := by
      change N.data.exactLayerClusterToComponent _ (e (e.symm c)) = _
      rw [back]
    rw [owner, ← rank]
    change _ ↔ 0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
        (targetLayer M N trace one) (e (e.symm c)) ∧ _ ∧ _
    rw [back]
    constructor
    · rintro ⟨component, ne, pos⟩
      exact ⟨pos, component, fun eq => ne (by rw [← eq, back])⟩
    · rintro ⟨pos, component, ne⟩
      refine ⟨component, fun eq => ne ?_, pos⟩
      rw [eq]
      exact e.symm_apply_apply cluster
  have same : (rootSetup M N trace one forest cluster positive).cyclicClusters =
      ((positiveClusters M one).filter fun other =>
        clusterOwner M N trace one other = clusterOwner M N trace one cluster ∧
          other ≠ cluster).map e.toEmbedding :=
    Finset.ext key
  calc
    _ = (rootSetup M N trace one forest cluster positive).cyclicClusters.card := Fintype.card_coe _
    _ = _ := congrArg Finset.card same
    _ = _ := Finset.card_map _

/-- The setups of a family of roots. -/
def rootSetups (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (roots : Finset (M.data.ExactLayerCluster one)) (subset : roots ⊆ positiveClusters M one) :
    List (Setup N.data) :=
  roots.attach.toList.map fun ρ =>
    rootSetup M N trace one forest ρ.1 (Finset.mem_filter.mp (subset ρ.2)).2

theorem rootSetups_length (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (roots : Finset (M.data.ExactLayerCluster one)) (subset : roots ⊆ positiveClusters M one) :
    (rootSetups M N trace one forest roots subset).length = roots.card := by
  simp [rootSetups]

/-- The positive clusters off the roots are the disjoint union of the fibres
of the owners of the roots. -/
theorem fiber_sum (roots : Finset (M.data.ExactLayerCluster one))
    (injective : Set.InjOn (clusterOwner M N trace one) roots)
    (image : roots.image (clusterOwner M N trace one) =
      (positiveClusters M one).image (clusterOwner M N trace one)) :
    ∑ ρ ∈ roots, ((positiveClusters M one).filter fun other =>
        clusterOwner M N trace one other = clusterOwner M N trace one ρ ∧ other ≠ ρ).card =
      ((positiveClusters M one) \ roots).card := by
  have disjoint : ∀ ρ ∈ roots, ∀ ρ' ∈ roots, ρ ≠ ρ' →
      Disjoint ((positiveClusters M one).filter fun other =>
          clusterOwner M N trace one other = clusterOwner M N trace one ρ ∧ other ≠ ρ)
        ((positiveClusters M one).filter fun other =>
          clusterOwner M N trace one other = clusterOwner M N trace one ρ' ∧ other ≠ ρ') := by
    intro ρ ρIn ρ' ρ'In ne
    rw [Finset.disjoint_left]
    intro σ first second
    obtain ⟨-, firstOwner, -⟩ := Finset.mem_filter.mp first
    obtain ⟨-, secondOwner, -⟩ := Finset.mem_filter.mp second
    exact ne (injective ρIn ρ'In (firstOwner.symm.trans secondOwner))
  rw [← Finset.card_biUnion disjoint]
  congr 1
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨ρ, ρIn, σPos, same, ne⟩
    exact ⟨σPos, fun σIn => ne (injective σIn ρIn same)⟩
  · rintro ⟨σPos, σNot⟩
    have member : clusterOwner M N trace one σ ∈ roots.image (clusterOwner M N trace one) := by
      rw [image]
      exact Finset.mem_image_of_mem _ σPos
    obtain ⟨ρ, ρIn, same⟩ := Finset.mem_image.mp member
    exact ⟨ρ, ρIn, σPos, same.symm, fun eq => σNot (eq ▸ ρIn)⟩

/-- **The certified clusters of the root setups are the non-root positive
clusters.** -/
theorem rootSetups_cyclic_sum (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (roots : Finset (M.data.ExactLayerCluster one)) (subset : roots ⊆ positiveClusters M one)
    (injective : Set.InjOn (clusterOwner M N trace one) roots)
    (image : roots.image (clusterOwner M N trace one) =
      (positiveClusters M one).image (clusterOwner M N trace one)) :
    ((rootSetups M N trace one forest roots subset).map fun X => Fintype.card X.Cyclic).sum =
      ((positiveClusters M one) \ roots).card := by
  unfold rootSetups
  rw [List.map_map, Finset.sum_map_toList]
  rw [Finset.sum_congr rfl fun ρ _ => card_cyclic_rootSetup M N trace one forest ρ.1
    (Finset.mem_filter.mp (subset ρ.2)).2]
  rw [Finset.sum_attach roots (fun ρ => ((positiveClusters M one).filter fun other =>
    clusterOwner M N trace one other = clusterOwner M N trace one ρ ∧ other ≠ ρ).card)]
  exact fiber_sum M N trace one roots injective image

/-- **The root setups are pairwise separated in the same layer.** -/
theorem rootSetups_pairwise (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (roots : Finset (M.data.ExactLayerCluster one)) (subset : roots ⊆ positiveClusters M one)
    (injective : Set.InjOn (clusterOwner M N trace one) roots) :
    (rootSetups M N trace one forest roots subset).Pairwise
      (fun X Y => ∀ x ∈ X.atoms, N.data.layers.atomLayer x = Y.layer ∧ x ∉ Y.atoms) := by
  unfold rootSetups
  rw [List.pairwise_map]
  refine (Finset.nodup_toList roots.attach).imp ?_
  intro ρ ρ' ne x xIn
  obtain ⟨h, component⟩ := (Setup.mem_atoms_iff _).mp xIn
  refine ⟨h, fun xIn' => ?_⟩
  obtain ⟨_, component'⟩ := (Setup.mem_atoms_iff _).mp xIn'
  exact ne (Subtype.ext (injective ρ.2 ρ'.2 (component.symm.trans component')))

/-- The Case A region: the layer atoms whose complete component carries a
positive original cluster. -/
def caseARegion : Finset N.data.incidence.Atom :=
  Finset.univ.filter fun x => ∃ h : N.data.layers.atomLayer x = targetLayer M N trace one,
    atomComponent N.data N.wellFormed (targetLayer M N trace one) x h ∈
      (positiveClusters M one).image (clusterOwner M N trace one)

/-- **The root setups cover exactly the Case A region.** -/
theorem unionAtoms_rootSetups (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (roots : Finset (M.data.ExactLayerCluster one)) (subset : roots ⊆ positiveClusters M one)
    (image : roots.image (clusterOwner M N trace one) =
      (positiveClusters M one).image (clusterOwner M N trace one)) :
    unionAtoms (rootSetups M N trace one forest roots subset) = caseARegion M N trace one := by
  ext x
  rw [mem_unionAtoms]
  simp only [caseARegion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨X, XIn, xIn⟩
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp XIn
    obtain ⟨h, component⟩ := (Setup.mem_atoms_iff _).mp xIn
    refine ⟨h, ?_⟩
    rw [← image]
    exact Finset.mem_image.mpr ⟨ρ.1, ρ.2, component.symm⟩
  · rintro ⟨h, member⟩
    rw [← image] at member
    obtain ⟨ρ, ρIn, same⟩ := Finset.mem_image.mp member
    refine ⟨rootSetup M N trace one forest ρ (Finset.mem_filter.mp (subset ρIn)).2,
      List.mem_map.mpr ⟨⟨ρ, ρIn⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
    exact (Setup.mem_atoms_iff _).mpr ⟨h, same.symm⟩

end Region

/-- **The Case A Choice 2 chain** on the deletion target, on the physical
support of the prefix: from all atoms to the complement of the Case A region,
with at most `|roots|` `{4}` pieces and the non-root positive clusters as its
certified blocks. -/
theorem caseA_chain {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed one)
    (roots : Finset (source.molecule.data.ExactLayerCluster one))
    (subset : roots ⊆ positiveClusters source.molecule one)
    (injective : Set.InjOn (clusterOwner source.molecule N trace one) roots)
    (image : roots.image (clusterOwner source.molecule N trace one) =
      (positiveClusters source.molecule one).image (clusterOwner source.molecule N trace one)) :
    ∃ C : Chain N.data epsilon (physicalSupport input trace) Finset.univ
        (Finset.univ \ caseARegion source.molecule N trace one),
      C.fourTotal ≤ roots.card ∧
        Fintype.card C.Q = (positiveClusters source.molecule one \ roots).card := by
  let Xs := rootSetups source.molecule N trace one forest roots subset
  obtain ⟨C, four, card⟩ := exists_physical_multi_chain input trace
    (q1218_actual_prefix_noTwo trace sourceNoTwo) Xs Finset.univ
    (fun _ _ => ⟨fun _ _ _ _ x _ => Finset.mem_univ x, Finset.subset_univ _⟩)
    (rootSetups_pairwise source.molecule N trace one forest roots subset injective)
  have target : Finset.univ \ unionAtoms Xs =
      Finset.univ \ caseARegion source.molecule N trace one := by
    rw [unionAtoms_rootSetups source.molecule N trace one forest roots subset image]
  refine ⟨C.castTarget target, ?_, ?_⟩
  · change C.fourTotal ≤ roots.card
    rw [← rootSetups_length source.molecule N trace one forest roots subset]
    exact four
  · change Fintype.card C.Q = _
    rw [card]
    exact rootSetups_cyclic_sum source.molecule N trace one forest roots subset injective image

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
