module

public import Boltzmann.Estimates.Prop1213ActualCompletedIntrinsicIndex
public import Boltzmann.Molecule.InitialGainRepresentative
public import Boltzmann.Estimates.Prop1213ActualZeroFiber
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Estimates.Prop1213InitialGainActualSource

/-!
# Actual selected prefix and canonical thin fibers from layer caps

The primitive source reads only the original selected auxiliary forests
and selected per-cluster recollision caps. Generate its completed target
once, choose its canonical local indices once, and retain both original
and current positive-fiber budgets. The corrected regular entry point
projects its own source facts into that same natural algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

noncomputable section

private theorem c2658_index_at (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (actualGlobalThinRefinement data wf indices).index atom.1 =
      indices layer (data.layerCutAtomEquivIdentity layer atom) := by
  rcases atom with ⟨atom, member⟩
  have same : data.layers.atomLayer atom = layer :=
    (data.layers.mem_atomsAt layer atom).mp member
  subst layer
  rfl

private theorem c2658_parent_order (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (ordered : ∀ layer, ∀ first second : (data.layerCutMoleculeData wf layer).incidence.Atom,
      (data.layerCutMoleculeData wf layer).incidence.Parent first second →
        ¬ indices layer first < indices layer second)
    {first second : data.incidence.Atom} (parent : data.incidence.Parent first second) :
    ((actualGlobalThinRefinement data wf indices).thinLayer second).Le
      ((actualGlobalThinRefinement data wf indices).thinLayer first) := by
  have monotone := wf.parentLayersMonotone parent
  by_cases same : (data.layers.atomLayer second).1 = (data.layers.atomLayer first).1
  · let layer := data.layers.atomLayer first
    let firstAtom : data.incidence.AtomIn (data.layers.atomsAt layer) :=
      ⟨first, (data.layers.mem_atomsAt layer first).mpr rfl⟩
    let secondAtom : data.incidence.AtomIn (data.layers.atomsAt layer) :=
      ⟨second, (data.layers.mem_atomsAt layer second).mpr (Subtype.ext same)⟩
    have namedParent := (data.layerCutRaw_parent_naming_iff wf layer firstAtom secondAtom).mpr parent
    have noUp := ordered layer _ _ namedParent
    have rawOrder : (actualGlobalThinRefinement data wf indices).index second ≤
        (actualGlobalThinRefinement data wf indices).index first := by
      rw [c2658_index_at data wf indices layer secondAtom,
        c2658_index_at data wf indices layer firstAtom]
      exact Nat.le_of_not_gt noUp
    exact Or.inr ⟨same, rawOrder⟩
  · apply Or.inl
    change (data.layers.atomLayer second).1 < (data.layers.atomLayer first).1
    omega

/-- Construct one actual selected thin source with both its original-M and current-N positive-fiber budgets. -/
private theorem intrinsic_thin_source_of_layer_caps
    (M : LabeledMolecule) (full : M.data.IsFull) (gamma : ℕ)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (selectedForests : ∀ layer ∈ chosen, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (clusterCaps : ∀ layer ∈ chosen, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (gamma : ℤ)) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
        let view := actualGlobalThinRefinement N.data N.wellFormed indices
        view.deleted = ∅ ∧
        (∀ atom, view.index atom ≤ gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (gamma + 2)).biUnion
            (fun k => view.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (view.atomsAtThin zeta) (view.atomsAtThin xi)) ∧
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) := by
  classical
  let layers := chosen.toList
  have nodup : layers.Nodup := Finset.nodup_toList _
  obtain ⟨target, trace, completed, targetFull, count⟩ :=
    M.data.exists_actualFiniteLayerRefinement_bounded M.wellFormed full layers nodup
      (fun layer listed => selectedForests layer (Finset.mem_toList.mp listed))
  let N : LabeledMolecule :=
    { data := target
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
  have labels (line : M.data.incidence.Line) : N.labels (trace.lineEquiv line) = M.labels line := by
    change M.labels (trace.lineEquiv.symm (trace.lineEquiv line)) = M.labels line
    rw [Equiv.symm_apply_apply]
  have sourceForests : ∀ layer ∈ layers,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer listed => selectedForests layer (Finset.mem_toList.mp listed)
  have localLaws := q1213_actual_completed_layers_intrinsic_indices M N trace layers completed nodup
    sourceForests gamma (fun layer listed cluster => clusterCaps layer (Finset.mem_toList.mp listed) cluster)
  have selectedTotal : (trace.stepCount : ℤ) ≤
      ∑ layer ∈ chosen, M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) := by
    simpa only [layers, Finset.sum_map_toList] using count
  have allLocal (query : AtomLayer N.data.layers.bounds) :
      ∃ index : (N.data.layerCutMoleculeData N.wellFormed query).incidence.Atom → ℕ,
        (∀ atom, index atom ≤ gamma + 1) ∧
        (∀ first second : (N.data.layerCutMoleculeData N.wellFormed query).incidence.Atom,
          (N.data.layerCutMoleculeData N.wellFormed query).incidence.Parent first second →
            ¬ index first < index second) ∧
        (AtomLayer.cast trace.bounds_eq.symm query ∉ chosen → ∀ atom, index atom = 0) ∧
        (AtomLayer.cast trace.bounds_eq.symm query ∈ chosen →
          (∀ k : ℕ, (N.data.layerCutMoleculeData N.wellFormed query).incidence.IsForestIn
            (N.data.layerCutMoleculeData_wellFormed N.wellFormed query).bondOrientation
            (Finset.univ.filter fun atom => index atom = k)) ∧
          (∀ k : ℕ, 1 ≤ k →
            ((N.data.layerCutMoleculeData N.wellFormed query).incidence.bondComponentNumber
              (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
                M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                  (M.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq.symm query))) ∧
          (∀ atom : (N.layerCut query).data.incidence.Atom, index atom = 0 ↔
            ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent query
                ((layerCutDefinition57ComponentEquiv N query).symm
                  ((N.layerCut query).data.incidence.moleculeComponentOfAtom
                    (N.layerCut query).wellFormed.atomsHaveTwoBottomPorts atom)),
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed query cluster) ∧
          (∀ k : ℕ, 1 ≤ k →
            ((N.data.layerCutMoleculeData N.wellFormed query).incidence.bondComponentNumber
              (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
                N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (N.data.layers.atomsAt query))) := by
    let original := AtomLayer.cast trace.bounds_eq.symm query
    by_cases present : original ∈ chosen
    · have listed : original ∈ layers := Finset.mem_toList.mpr present
      have same : AtomLayer.cast trace.bounds_eq original = query := by
        apply Subtype.ext
        simp only [original, AtomLayer.val_cast]
      have laws := localLaws original listed
      dsimp only at laws
      rw [same] at laws
      obtain ⟨index, bound, forest, counts, order, zero⟩ := laws
      refine ⟨index, bound, order, ?_, ?_⟩
      · intro absent
        exact False.elim (absent present)
      · intro _
        exact ⟨forest, fun k positive => (counts k positive).2, zero, fun k positive => (counts k positive).1⟩
    · refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro atom
        exact Nat.zero_le _
      · intro first second _
        exact Nat.lt_irrefl 0
      · intro _ atom
        rfl
      · intro selected
        exact False.elim (present selected)
  choose indices properties using allLocal
  let view := actualGlobalThinRefinement N.data N.wellFormed indices
  have indexBound (atom : N.data.incidence.Atom) :
      view.index atom ≤ gamma + 1 :=
    (properties (N.data.layers.atomLayer atom)).1 _
  have fibers (zeta : ThinLayer N.data.layers.bounds) :
      view.atomsAtThin zeta =
        namedThinFiber N.data N.wellFormed zeta.layer (indices zeta.layer) zeta.index :=
    actualGlobalThinRefinement_atomsAtThin_eq N.data N.wellFormed indices zeta
  have back (layer : AtomLayer M.data.layers.bounds) :
      AtomLayer.cast trace.bounds_eq.symm (AtomLayer.cast trace.bounds_eq layer) = layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  refine ⟨N, trace, completed, targetFull, selectedTotal, labels, indices, rfl,
    indexBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro layer
    ext atom
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, _, within⟩
      have same := (view.mem_atomsAtThin ⟨layer, k⟩ atom).mp within
      exact (N.data.layers.mem_atomsAt layer atom).mpr (congrArg ThinLayer.layer same.2)
    · intro within
      refine ⟨view.index atom, Finset.mem_range.mpr (by have := indexBound atom; omega), ?_⟩
      apply (view.mem_atomsAtThin ⟨layer, view.index atom⟩ atom).mpr
      refine ⟨Finset.notMem_empty _, ?_⟩
      apply (ThinLayer.ext_iff' _ _).mpr
      exact ⟨congrArg Subtype.val ((N.data.layers.mem_atomsAt layer atom).mp within), rfl⟩
  · intro zeta xi distinct
    apply Finset.disjoint_left.mpr
    intro atom first second
    exact distinct (((view.mem_atomsAtThin zeta atom).mp first).2.symm.trans
      ((view.mem_atomsAtThin xi atom).mp second).2)
  · intro first second parent
    exact c2658_parent_order N.data N.wellFormed indices
      (fun layer => (properties layer).2.1) parent
  · intro layer absent
    let finalLayer := AtomLayer.cast trace.bounds_eq layer
    have notChosen : AtomLayer.cast trace.bounds_eq.symm finalLayer ∉ chosen := by
      simpa only [finalLayer, back] using absent
    have zero := (properties finalLayer).2.2.1 notChosen
    have rawZero (atom : N.data.incidence.AtomIn (N.data.layers.atomsAt finalLayer)) :
        view.index atom.val = 0 :=
      (c2658_index_at N.data N.wellFormed indices finalLayer atom).trans (zero _)
    refine ⟨zero, ?_, ?_⟩
    · ext atom
      constructor
      · intro within
        have same := (view.mem_atomsAtThin ⟨finalLayer, 0⟩ atom).mp within
        exact (N.data.layers.mem_atomsAt finalLayer atom).mpr
          (congrArg ThinLayer.layer same.2)
      · intro within
        apply (view.mem_atomsAtThin ⟨finalLayer, 0⟩ atom).mpr
        refine ⟨Finset.notMem_empty _, ?_⟩
        apply (ThinLayer.ext_iff' _ _).mpr
        exact ⟨congrArg Subtype.val ((N.data.layers.mem_atomsAt finalLayer atom).mp within),
          rawZero ⟨atom, within⟩⟩
    · intro k positive
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro atom within
      have same := (view.mem_atomsAtThin ⟨finalLayer, k⟩ atom).mp within
      have inLayer : atom ∈ N.data.layers.atomsAt finalLayer :=
        (N.data.layers.mem_atomsAt finalLayer atom).mpr
          (congrArg ThinLayer.layer same.2)
      have indexEq : view.index atom = k := congrArg ThinLayer.index same.2
      have zeroEq := rawZero ⟨atom, inLayer⟩
      have kZero : k = 0 := indexEq.symm.trans zeroEq
      omega
  · intro layer present k
    have selected : AtomLayer.cast trace.bounds_eq.symm
        (AtomLayer.cast trace.bounds_eq layer) ∈ chosen := by
      simpa only [back] using present
    rw [fibers]
    exact (layerCutThinFiber_isForestIn_iff N.data N.wellFormed
      (AtomLayer.cast trace.bounds_eq layer) (indices (AtomLayer.cast trace.bounds_eq layer)) k).mpr
      (((properties (AtomLayer.cast trace.bounds_eq layer)).2.2.2 selected).1 k)
  · intro layer present k positive
    have selected : AtomLayer.cast trace.bounds_eq.symm
        (AtomLayer.cast trace.bounds_eq layer) ∈ chosen := by
      simpa only [back] using present
    rw [fibers, layerCutThinFiber_bondComponentNumber_eq]
    have bound :=
      ((properties (AtomLayer.cast trace.bounds_eq layer)).2.2.2 selected).2.1 k positive
    simpa only [back] using bound
  · intro layer present
    have selected : AtomLayer.cast trace.bounds_eq.symm
        (AtomLayer.cast trace.bounds_eq layer) ∈ chosen := by
      simpa only [back] using present
    exact ((properties (AtomLayer.cast trace.bounds_eq layer)).2.2.2 selected).2.2.1

  · intro layer present k positive
    have selected : AtomLayer.cast trace.bounds_eq.symm
        (AtomLayer.cast trace.bounds_eq layer) ∈ chosen := by
      simpa only [back] using present
    rw [fibers, layerCutThinFiber_bondComponentNumber_eq]
    exact ((properties (AtomLayer.cast trace.bounds_eq layer)).2.2.2 selected).2.2.2 k positive


/-- Selected original forests and per-cluster recollision caps construct
one actual source with both fiber budgets, zero-fiber closure and injection.
No family membership or support/count conclusion is an input. -/
theorem q1213_exists_actual_selected_component_source_of_layer_caps
    (M : LabeledMolecule) (full : M.data.IsFull) (gamma : ℕ)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (selectedForests : ∀ layer ∈ chosen, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (clusterCaps : ∀ layer ∈ chosen, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (gamma : ℤ)) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
        let view := actualGlobalThinRefinement N.data N.wellFormed indices
        view.deleted = ∅ ∧
        (∀ atom, view.index atom ≤ gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (gamma + 2)).biUnion
            (fun k => view.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (view.atomsAtThin zeta) (view.atomsAtThin xi)) ∧
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          view.survivors = Finset.univ ∧
          (view.atomsThinIcc lower upper)ᶜ = view.atomsThinIoi upper ∪ view.atomsThinIio lower ∧
          view.atomsThinIoi upper ⊆ (view.atomsThinIcc lower upper)ᶜ ∧
          (view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper = view.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (view.atomsThinIcc lower upper)ᶜ
            (view.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ view.atomsThinIcc lower upper, ∀ b ∈ view.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ view.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) := by
  classical
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion, current⟩ :=
    intrinsic_thin_source_of_layer_caps M full gamma chosen selectedForests clusterCaps
  refine ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion, ?_, ?_, ?_, current, ?_⟩
  · intro lower upper loHi
    obtain ⟨survivors, complement, inside, remainder⟩ :=
      RawIncidence.q1215_actual_thin_band_partition N.data.incidence
        (actualGlobalThinRefinement N.data N.wellFormed indices) empty lower upper loHi
    obtain ⟨noTop, noBottom⟩ := RawIncidence.q1215_actual_thin_band_no_fixed_sides
      N.data.incidence (actualGlobalThinRefinement N.data N.wellFormed indices)
      N.wellFormed.linePathWellFormed targetFull empty parentOrder lower upper loHi
    exact ⟨survivors, complement, inside, remainder, noTop, noBottom⟩
  · intro lower upper
    exact RawIncidence.q1215_actual_thin_band_parent_convex N.data.incidence
      (actualGlobalThinRefinement N.data N.wellFormed indices) empty parentOrder lower upper
  · intro layer
    let target := AtomLayer.cast trace.bounds_eq layer
    by_cases selected : layer ∈ chosen
    · let P := fun component : (N.data.layerCutMoleculeData N.wellFormed target).incidence.MoleculeComponent =>
        ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent target
            ((layerCutDefinition57ComponentEquiv N target).symm component),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed target cluster
      exact ⟨q1213_actual_zero_fiber_closed N.data N.wellFormed indices target P (criterion layer selected),
        q1213_actual_zero_fiber_component_bound N.data N.wellFormed indices target P (criterion layer selected)⟩
    · have whole := (unchosen layer selected).2.1
      rw [whole]
      exact ⟨fun _ _ _ within _ => within, Nat.le_refl _⟩
  · intro layer k positive
    let original := AtomLayer.cast trace.bounds_eq.symm layer
    have same : AtomLayer.cast trace.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    by_cases selected : original ∈ chosen
    · have bound := current original selected k positive
      rw [same] at bound
      have natBound := Int.toNat_le_toNat bound
      simpa only [RawIncidence.layerSelectionLayerRecollisions, Int.toNat_natCast] using natBound
    · have absent := (unchosen original selected).2.2 k positive
      rw [same] at absent
      rw [absent, N.data.incidence.b1213BondComponentNumber_empty]
      exact Nat.zero_le _




end
end Boltzmann.HardSphere
