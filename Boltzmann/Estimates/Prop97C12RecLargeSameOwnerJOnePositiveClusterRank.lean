module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerSmallBottomChoiceTwoRootLedger
public import Boltzmann.Estimates.ActualComponentClusterRank
public import Boltzmann.Molecule.ActualLayerThinFiberTransport

/-!
The localized positive-cluster rank for the actual J1 component carrier.
Transport the same raw component through its literal temporal cut, apply the
existing per-component forest rank identity, and reindex the same arbitrary
prefix owner fiber. The original bounded-family Gamma caps pay that positive
fiber, including empty selections, empty positive fibers and Gamma = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

open Boltzmann.Molecule.ActualLayerThinFiberTransport

private theorem jOne_raw_component_recollision_eq_cut_owner
    (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer)) :
    N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
        (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component) =
      (N.layerCut layer).data.incidence.moleculeComponentRecollisionNumber
        (N.layerCut layer).wellFormed.bondOrientation
        (layerCutDefinition57ComponentEquiv N layer
          (c12_recLarge_same_owner_raw_component_owner N layer component)) := by
  classical
  let e := N.data.layerCutAtomEquivIdentity layer
  let B : Finset (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom :=
    (N.layerCut layer).data.incidence.moleculeComponentAtoms
      (layerCutDefinition57ComponentEquiv N layer
        (c12_recLarge_same_owner_raw_component_owner N layer component))
  let index : (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ :=
    fun atom => if atom ∈ B then 0 else 1
  have cutMem :=
    (c12_recLarge_same_owner_raw_component_owner_readback N layer).2.2.2
  have fiber : (Finset.univ.filter fun atom => index atom = 0) = B := by
    ext atom
    constructor
    · intro member
      have zero : (if atom ∈ B then (0 : ℕ) else 1) = 0 :=
        (Finset.mem_filter.mp member).2
      by_cases inB : atom ∈ B
      · exact inB
      · have impossible : (1 : ℕ) = 0 := (ite_eq_right inB).symm.trans zero
        omega
    · intro member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left member⟩
  have named : namedThinFiber N.data N.wellFormed layer index 0 =
      N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component := by
    change (Finset.univ.filter fun atom => index atom = 0).image
        (fun atom => (e.symm atom).val) = _
    refine (congrArg
      (fun selected : Finset (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom =>
        selected.image (fun atom => (e.symm atom).val)) fiber).trans ?_
    ext atom
    constructor
    · intro member
      obtain ⟨q, qMember, same⟩ := Finset.mem_image.mp member
      let original := e.symm q
      have namedMember : e original ∈ B := (e.apply_symm_apply q).symm ▸ qMember
      exact same ▸ (cutMem component original).mp namedMember
    · intro member
      let original : N.data.incidence.AtomIn (N.data.layers.atomsAt layer) :=
        ⟨atom, N.data.incidence.componentOfClass_subset
          (N.data.layers.atomsAt layer) component member⟩
      refine Finset.mem_image.mpr ⟨e original, ?_, ?_⟩
      · exact (cutMem component original).mpr member
      · exact congrArg Subtype.val (e.symm_apply_apply original)
  have rank := layerCutThinFiber_recollisionNumber_eq N.data N.wellFormed layer index 0
  have rawRead := congrArg
    (fun selected => N.data.incidence.recollisionNumber N.wellFormed.bondOrientation selected)
    named
  have cutRead := congrArg
    (fun selected : Finset (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom =>
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.recollisionNumber
        (N.data.layerCutMoleculeData_wellFormed N.wellFormed layer).bondOrientation selected)
    fiber
  exact rawRead.symm.trans (rank.trans cutRead)

/-- Reindex one actual owner fiber through the SAME arbitrary prefix.
Zero-rank clusters contribute zero even when their C-atom carrier is empty. -/
private theorem jOne_current_owner_sum_eq_original_positive
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (owner : N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq one)) :
    (∑ cluster ∈ N.data.exactLayerClustersInComponent
        (AtomLayer.cast trace.bounds_eq one) owner,
      N.data.exactLayerClusterRecollisionNumber N.wellFormed
        (AtomLayer.cast trace.bounds_eq one) cluster) =
      ∑ cluster ∈ (C12ChoiceTwo.positiveClusters M one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner M N trace one cluster = owner),
        M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster := by
  classical
  have transported :
      (∑ cluster ∈ N.data.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq one) owner,
        N.data.exactLayerClusterRecollisionNumber N.wellFormed
          (AtomLayer.cast trace.bounds_eq one) cluster) =
        ∑ cluster : M.data.ExactLayerCluster one,
          if C12ChoiceTwo.clusterOwner M N trace one cluster = owner then
            M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
          else 0 := by
    rw [MoleculeData.exactLayerClustersInComponent, Finset.sum_filter]
    calc
      _ = ∑ cluster : M.data.ExactLayerCluster one,
          if N.data.exactLayerClusterToComponent (AtomLayer.cast trace.bounds_eq one)
              (trace.exactLayerClusterEquiv one cluster) = owner then
            N.data.exactLayerClusterRecollisionNumber N.wellFormed
              (AtomLayer.cast trace.bounds_eq one)
              (trace.exactLayerClusterEquiv one cluster)
          else 0 :=
        ((trace.exactLayerClusterEquiv one).sum_comp
          (fun cluster =>
            if N.data.exactLayerClusterToComponent (AtomLayer.cast trace.bounds_eq one)
                cluster = owner then
              N.data.exactLayerClusterRecollisionNumber N.wellFormed
                (AtomLayer.cast trace.bounds_eq one) cluster
            else 0)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro cluster _
        change (if C12ChoiceTwo.clusterOwner M N trace one cluster = owner then
            N.data.exactLayerClusterRecollisionNumber N.wellFormed
              (AtomLayer.cast trace.bounds_eq one)
              (trace.exactLayerClusterEquiv one cluster)
          else 0) =
          (if C12ChoiceTwo.clusterOwner M N trace one cluster = owner then
            M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
          else 0)
        rw [C12ChoiceTwo.target_rank M N trace one cluster]
  have positiveIndicator :
      (∑ cluster ∈ (C12ChoiceTwo.positiveClusters M one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner M N trace one cluster = owner),
        M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) =
        ∑ cluster : M.data.ExactLayerCluster one,
          if C12ChoiceTwo.clusterOwner M N trace one cluster = owner then
            M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
          else 0 := by
    rw [Finset.sum_filter, C12ChoiceTwo.positiveClusters, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro cluster _
    by_cases positive :
        0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
    · simp only [ite_eq_left positive]
    · have nonnegative :=
        M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed one cluster
      have zero :
          M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster = 0 := by
        omega
      simp only [zero, ite_self]
  exact transported.trans positiveIndicator.symm

/-- Genuine bounded-family caps bound the same finite positive owner fiber.
No positive cardinality or Gamma positivity is used. -/
private theorem jOne_current_owner_sum_gamma_bound
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (owner : N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq one)) :
    let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
      (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner)
    (∑ cluster ∈ N.data.exactLayerClustersInComponent
        (AtomLayer.cast trace.bounds_eq one) owner,
      N.data.exactLayerClusterRecollisionNumber N.wellFormed
        (AtomLayer.cast trace.bounds_eq one) cluster) ≤
      (parameters.recollisionCap : ℤ) * (positive.card : ℤ) := by
  intro positive
  rw [jOne_current_owner_sum_eq_original_positive source.molecule N trace one owner]
  change (∑ cluster ∈ positive,
    source.molecule.data.exactLayerClusterRecollisionNumber
      source.molecule.wellFormed one cluster) ≤ _
  calc
    _ ≤ ∑ _cluster ∈ positive, (parameters.recollisionCap : ℤ) := by
      apply Finset.sum_le_sum
      intro cluster _
      exact caps cluster
    _ = (parameters.recollisionCap : ℤ) * (positive.card : ℤ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Both actual source families supply ClauseC, and the arbitrary SAME
prefix produces the target auxiliary forest without a new premise. -/
private theorem jOne_same_trace_target_forest
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (original : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one) :
    N.data.ExactLayerClusterGraphIsForest N.wellFormed
      (AtomLayer.cast trace.bounds_eq one) :=
  trace.exactLayerClusterGraphIsForest_target one original

/-- Ready to compose with the separate literal raw-carrier=cut-owner
rank bridge. The stock local singleton-component decomposition is used. -/
private theorem jOne_same_trace_cut_owner_positive_credit
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (originalForest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one)
    (owner : N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq one)) :
    let t := AtomLayer.cast trace.bounds_eq one
    let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
      (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner)
    (N.layerCut t).data.incidence.moleculeComponentRecollisionNumber
        (N.layerCut t).wellFormed.bondOrientation
        (layerCutDefinition57ComponentEquiv N t owner) =
        (∑ cluster ∈ positive,
          source.molecule.data.exactLayerClusterRecollisionNumber
            source.molecule.wellFormed one cluster) ∧
      (N.layerCut t).data.incidence.moleculeComponentRecollisionNumber
        (N.layerCut t).wellFormed.bondOrientation
        (layerCutDefinition57ComponentEquiv N t owner) ≤
          (parameters.recollisionCap : ℤ) * (positive.card : ℤ) := by
  intro t positive
  have forest := jOne_same_trace_target_forest source N trace one originalForest
  have localized := layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest
    N t forest owner
  have originalSum :=
    jOne_current_owner_sum_eq_original_positive source.molecule N trace one owner
  have cap := jOne_current_owner_sum_gamma_bound source N trace one caps owner
  refine ⟨localized.trans originalSum, ?_⟩
  calc
    _ = ∑ cluster ∈ N.data.exactLayerClustersInComponent t owner,
        N.data.exactLayerClusterRecollisionNumber N.wellFormed t cluster := localized
    _ ≤ (parameters.recollisionCap : ℤ) * (positive.card : ℤ) := cap


/-- The same rank from the source facts it reads: the cluster caps and forest of `one`. -/
theorem c12_recLarge_same_owner_jOne_selected_positive_cluster_rank_of_facts
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (originalForest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one) :
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ selected : Finset Component,
    ∃ owner : Component → N.data.ExactLayerComponent targetOne,
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      (∀ c ∈ selected,
        let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
        N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (carrier c) ≤
          ∑ cluster ∈ positive,
            source.molecule.data.exactLayerClusterRecollisionNumber
              source.molecule.wellFormed one cluster) ∧
      (∀ c ∈ selected,
        let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
        N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (carrier c) ≤
          (parameters.recollisionCap : ℤ) * (positive.card : ℤ)) := by
  classical
  intro targetOne Component carrier selected
  let owner := c12_recLarge_same_owner_raw_component_owner N targetOne
  have readback := c12_recLarge_same_owner_raw_component_owner_readback N targetOne
  refine ⟨owner, ?_, ?_, ?_, ?_⟩
  · intro first _ second _ same
    exact readback.1 same
  · intro component _ atom memberAtom line on
    exact readback.2.2.1 component ⟨atom, memberAtom⟩ line on
  · intro component _
    have rawRank := jOne_raw_component_recollision_eq_cut_owner N targetOne component
    have credit := jOne_same_trace_cut_owner_positive_credit
      source N trace one caps originalForest (owner component)
    exact le_of_eq (rawRank.trans credit.1)
  · intro component _
    have rawRank := jOne_raw_component_recollision_eq_cut_owner N targetOne component
    have credit := jOne_same_trace_cut_owner_positive_credit
      source N trace one caps originalForest (owner component)
    exact rawRank.le.trans credit.2


theorem c12_recLarge_same_owner_jOne_selected_positive_cluster_rank
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember parameters family source)
    (one : AtomLayer source.molecule.data.layers.bounds) :
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ selected : Finset Component,
    ∃ owner : Component → N.data.ExactLayerComponent targetOne,
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      (∀ c ∈ selected,
        let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
        N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (carrier c) ≤
          ∑ cluster ∈ positive,
            source.molecule.data.exactLayerClusterRecollisionNumber
              source.molecule.wellFormed one cluster) ∧
      (∀ c ∈ selected,
        let positive := (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
        N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (carrier c) ≤
          (parameters.recollisionCap : ℤ) * (positive.card : ℤ)) := by
  have originalForest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one := by
    have bounded := member.1
    cases family with
    | regular => exact bounded.2.2.2.2.2.1.1 one
    | error => exact bounded.1.2.2.2.2.2.2.1.1 one
  exact c12_recLarge_same_owner_jOne_selected_positive_cluster_rank_of_facts source N trace one
    (fun cluster => ((Boltzmann.HardSphere.Proposition97Blueprint.q97_bounded_member_layer_carrier
      parameters family source member.1 one).2.2 cluster).2) originalForest

end

end Boltzmann.HardSphere.Proposition97Qualified
