module

public import Boltzmann.Estimates.Prop1213InitialGainActualSource
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpper
public import Boltzmann.Estimates.Prop1213OriginalHalfLower
public import Boltzmann.Estimates.Prop1218ActualRealizedEntry
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Molecule.InitialGainErrorRepresentative

/-!
# Genuine bounded-error selected physical source

Generate one completed original prefix, its canonical thin fibers, and
its original half stopping on the same labeled target. The input is the
actual decorated bounded-error qualification. Its full Clause C and
retained top exact-cluster cap supply the selected refinement; Clause B
supplies terminal avoidance. Corrected Clause D is retained only on the
strictly lower original boundary prefix, so the next layer may be top.

This is the source needed by the genuine bounded-error Choice13 consumer
and the later same-T/tree factor estimates. It does not consume an error
integral or change the original epsilon loss and Lambda-minus-one count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators NNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Both genuine error qualifications keep the original exact-cluster cap:
strictly lower Clause A and the literal retained top cap. -/
private theorem bounded_error_original_cluster_cap
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (layer : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      (parameters.recollisionCap : ℤ) := by
  have highest : M.data.layers.bounds.ellHi = parameters.ell := member.1.2.1
  have layerUpper : layer.val ≤ parameters.ell := by
    have bound := layer.le_upper
    omega
  by_cases low : layer.val < parameters.ell
  · exact ((member.1.2.2.2.1 layer low).2.2 cluster).2
  · have top : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      change layer.val = M.data.layers.bounds.ellHi
      omega
    subst layer
    exact (member.2.2 cluster).2

private theorem bounded_error_index_at (data : MoleculeData) (wf : data.WellFormed)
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

private theorem bounded_error_parent_order (data : MoleculeData) (wf : data.WellFormed)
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
      rw [bounded_error_index_at data wf indices layer secondAtom,
        bounded_error_index_at data wf indices layer firstAtom]
      exact Nat.le_of_not_gt noUp
    exact Or.inr ⟨same, rawOrder⟩
  · apply Or.inl
    change (data.layers.atomLayer second).1 < (data.layers.atomLayer first).1
    omega

/-- Construct one actual selected thin source with both its original-M and current-N positive-fiber budgets. -/
private theorem bounded_error_intrinsic_thin_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (full : M.data.IsFull) (chosen : Finset (AtomLayer M.data.layers.bounds)) :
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
        (∀ atom, view.index atom ≤ parameters.recollisionCap + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.recollisionCap + 2)).biUnion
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
      (fun layer _ => member.1.2.2.2.2.2.2.1.1 layer)
  let N : LabeledMolecule :=
    { data := target
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
  have labels (line : M.data.incidence.Line) : N.labels (trace.lineEquiv line) = M.labels line := by
    change M.labels (trace.lineEquiv.symm (trace.lineEquiv line)) = M.labels line
    rw [Equiv.symm_apply_apply]
  have sourceForests : ∀ layer ∈ layers,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer _ => member.1.2.2.2.2.2.2.1.1 layer
  have localLaws := q1213_actual_completed_layers_intrinsic_indices M N trace layers completed nodup
    sourceForests parameters.recollisionCap (fun layer _ cluster => bounded_error_original_cluster_cap M gain member layer cluster)
  have selectedTotal : (trace.stepCount : ℤ) ≤
      ∑ layer ∈ chosen, M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) := by
    simpa only [layers, Finset.sum_map_toList] using count
  have allLocal (query : AtomLayer N.data.layers.bounds) :
      ∃ index : (N.data.layerCutMoleculeData N.wellFormed query).incidence.Atom → ℕ,
        (∀ atom, index atom ≤ parameters.recollisionCap + 1) ∧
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
      view.index atom ≤ parameters.recollisionCap + 1 :=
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
    exact bounded_error_parent_order N.data N.wellFormed indices
      (fun layer => (properties layer).2.1) parent
  · intro layer absent
    let finalLayer := AtomLayer.cast trace.bounds_eq layer
    have notChosen : AtomLayer.cast trace.bounds_eq.symm finalLayer ∉ chosen := by
      simpa only [finalLayer, back] using absent
    have zero := (properties finalLayer).2.2.1 notChosen
    have rawZero (atom : N.data.incidence.AtomIn (N.data.layers.atomsAt finalLayer)) :
        view.index atom.val = 0 :=
      (bounded_error_index_at N.data N.wellFormed indices finalLayer atom).trans (zero _)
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


/-- The same actual selected thin source supplies zero-fiber closure and
component injection on its already constructed target, with all prior laws retained. -/
private theorem bounded_error_selected_component_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (full : M.data.IsFull) (chosen : Finset (AtomLayer M.data.layers.bounds)) :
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
        (∀ atom, view.index atom ≤ parameters.recollisionCap + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.recollisionCap + 2)).biUnion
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
    bounded_error_intrinsic_thin_source M gain member full chosen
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


private def bounded_error_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem bounded_error_q1213_actual_selected_steps_le_total_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    trace.stepCount ≤ layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  rw [q1213_actual_prefix_total_recollisions_eq M N trace
    (fun layer => member.1.2.2.2.2.2.2.1.1 layer)]
  have selected : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast budget.trans (selected.trans_eq total)

private theorem bounded_error_q1213_actual_prefix_rooted_count_ge_original
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (member.1.2.2.2.2.2.1 layer))
  have onto : Function.Surjective collapse := by
    intro component
    obtain ⟨line, crossing, owner⟩ := roots component
    let mapped := trace.exactLayerLineEquiv layer line
    have targetCrossing : N.data.layers.LineCrossesAt mapped.val target := by
      rw [ODeletionPrefix.exactLayerLineEquiv_val]
      exact (q1213_actual_prefix_line_crosses trace layer line.val).mpr crossing
    let current := N.data.exactLayerComponentOfLine target mapped
    have rooted : current ∈ q1213RootedPhysicalComponents N.data target :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mapped, targetCrossing, rfl⟩
    refine ⟨⟨current, rooted⟩, ?_⟩
    exact (q1213_actual_component_collapse_owner trace layer line).trans owner
  have bound := Nat.card_le_card_of_surjective collapse onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem bounded_error_q1213_actual_prefix_unrooted_count_add_original_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := bounded_error_q1213_actual_prefix_rooted_count_ge_original M N gain member trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem bounded_error_q1213_actual_prefix_total_unrooted_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => bounded_error_q1213_actual_prefix_unrooted_count_add_original_le M N gain member trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (bounded_error_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (bounded_error_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    (fun layer => member.1.2.2.2.2.2.2.1.1 layer)
  omega

private theorem bounded_error_q1213_actual_selected_total_unrooted_le_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
  (bounded_error_q1213_actual_prefix_total_unrooted_le_steps M N gain member trace).trans
    (bounded_error_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget)

private theorem bounded_error_terminal_subset (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (R : M.data.layers.Refinement) (gamma : ℕ)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryAvoiding M R boundary one (gamma + 2) ⊆
      M.data.layers.linesCrossingAt one ∪ M.data.incidence.tr129ClauseSevenExceptions R gamma one := by
  classical
  intro line member
  obtain ⟨initial, avoids⟩ := Finset.mem_filter.mp member
  by_cases crosses : M.data.layers.LineCrossesAt line one
  · exact Finset.mem_union_left _ ((M.data.layers.mem_linesCrossingAt one line).mpr crosses)
  · apply Finset.mem_union_right
    apply (M.data.incidence.tr129mem_clauseSevenExceptions R gamma one line).mpr
    refine ⟨q1213_boundary_occurs_next M lower boundary one adjacent line initial, ?_⟩
    rintro (zero | positive | crossing)
    · exact avoids 0 (by omega) zero
    · obtain ⟨k, _, bounded, meets⟩ := positive
      exact avoids k (by omega) meets
    · exact crosses crossing

private theorem bounded_error_q1213_actual_boundary_terminal_avoidance
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) ≤
      q1213BoundaryCount N (some one) +
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  have lower : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1.1
  have counts := (Finset.card_le_card (bounded_error_terminal_subset N lower R parameters.recollisionCap
    boundary one adjacent)).trans (Finset.card_union_le _ _)
  have exceptionBound := q1213_actual_line_exceptions_le_unrooted N.data R
    parameters.recollisionCap empty cap one
  have pointBound : (q1213UnrootedPhysicalComponents N.data one).card ≤
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Finset.single_le_sum
      (f := fun layer : AtomLayer N.data.layers.bounds => (q1213UnrootedPhysicalComponents N.data layer).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ one)
  have totalBound := bounded_error_q1213_actual_selected_total_unrooted_le_recollisions M N gain member trace chosen budget
  exact counts.trans (Nat.add_le_add_left (exceptionBound.trans (pointBound.trans totalBound)) _)

private theorem bounded_error_q1213_actual_prefix_original_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.1.2.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

private theorem bounded_error_q1213_actual_half_boundary_terminal
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((N.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount N boundary : ℝ) ∧
      (∀ later : q1213Boundary N.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount N later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((N.definition71Rho : ℝ) / 2)) ∧
      (N.definition71Rho : ℝ) ≤
        2 * K.cSeven ^ q1213BoundaryIndex boundary * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        K.cSix⁻¹ ^ (parameters.recollisionCap + 2) * (q1213BoundaryCount N boundary : ℝ) := by
  have lower : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1.1
  have currentReduction := bounded_error_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have currentPositive : 0 < N.definition71Rho := by
    rw [q1213_actual_prefix_original_rho M N trace (fun layer => member.1.2.2.2.2.2.2.1.1 layer)]
    exact positive
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  obtain ⟨boundary, one, adjacent, threshold, later, rhoBound, next⟩ :=
    q1213_original_half_boundary_choice N lower K currentReduction currentPositive seven ten L currentCap top
  have boundaryCap : q1213BoundaryIndex boundary ≤ L := by
    have high := AtomLayer.le_upper one
    omega
  have inverseNonnegative : 0 ≤ K.cTen⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
  have rhoGlobal : (N.definition71Rho : ℝ) ≤
      2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ) := by
    refine rhoBound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.one_le_cSeven boundaryCap) (by norm_num)
  have recollisions := currentReduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_left rhoGlobal inverseNonnegative)
  have terminal := bounded_error_q1213_actual_boundary_terminal_avoidance M N gain member trace chosen budget R empty
    indexCap boundary one adjacent
  have castTerminal : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast terminal
  have printedEnvelope : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    have nonnegative : (0 : ℝ) ≤
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := Nat.cast_nonneg _
    linarith only [castTerminal, nonnegative]
  have repaired : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
      (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) := by
    calc
      _ ≤ (q1213BoundaryCount N (some one) : ℝ) +
          2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := printedEnvelope
      _ < K.cSeven⁻¹ * (q1213BoundaryCount N boundary : ℝ) +
          2 * (K.cTen⁻¹ * (2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ))) :=
        add_lt_add_of_lt_of_le next (mul_le_mul_of_nonneg_left recollisions (by norm_num))
      _ = _ := by ring
  exact ⟨boundary, one, adjacent, threshold, later, rhoBound, repaired,
    repaired.trans_le (mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg _))⟩

/-- Construct the SAME original upper selector from the corrected actual source. -/
private theorem bounded_error_actual_original_half_upper_exists
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    Nonempty (q1213OriginalHalfUpper N R parameters.recollisionCap K) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _, _, terminal⟩ :=
    bounded_error_q1213_actual_half_boundary_terminal M N gain member trace chosen budget R empty indexCap K reduction
      positive seven ten L layerCap top thin
  obtain ⟨j, bounded, before, after⟩ :=
    q1213_original_boundary_thin_index N R boundary one parameters.recollisionCap K terminal
  exact ⟨{
    boundary := boundary
    layerOne := one
    adjacent := adjacent
    crossing_ge := crossing
    crossing_lt := later
    thinIndex := j
    thinIndex_le := bounded
    u_ge := before
    u_lt := after }⟩


private theorem bounded_error_boundary_index_map {a b : LayerBounds} (eq : a = b)
    (boundary : q1213Boundary a) :
    q1213BoundaryIndex (boundary.map (AtomLayer.cast eq)) = q1213BoundaryIndex boundary := by
  cases boundary <;> simp only [Option.map_none, Option.map_some, q1213BoundaryIndex, AtomLayer.val_cast]

private theorem bounded_error_boundary_count_prefix (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (boundary : q1213Boundary M.data.layers.bounds) :
    q1213BoundaryCount N (boundary.map (AtomLayer.cast trace.bounds_eq)) =
      q1213BoundaryCount M boundary := by
  unfold q1213BoundaryCount
  rw [← q1213_actual_prefix_boundary_lines M N trace boundary, Finset.card_map]

private theorem bounded_error_half_cutoff_preserved (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    {R : N.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val)
    (crossing : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ))
    (later : ∀ other : q1213Boundary M.data.layers.bounds,
      q1213BoundaryIndex boundary < q1213BoundaryIndex other →
      (q1213BoundaryCount M other : ℝ) <
        K.cSeven⁻¹ ^ q1213BoundaryIndex other * ((M.definition71Rho : ℝ) / 2))
    (sel : q1213OriginalHalfUpper N R gamma K) :
    sel.layerOne = AtomLayer.cast trace.bounds_eq one := by
  let target := boundary.map (AtomLayer.cast trace.bounds_eq)
  let original := sel.boundary.map (AtomLayer.cast trace.bounds_eq.symm)
  have originalBack : original.map (AtomLayer.cast trace.bounds_eq) = sel.boundary := by
    cases h : sel.boundary with
    | none => simp only [original, h, Option.map_none]
    | some layer =>
      simp only [original, h, Option.map_some]
      apply congrArg some
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
  have targetIndex : q1213BoundaryIndex target = q1213BoundaryIndex boundary :=
    bounded_error_boundary_index_map trace.bounds_eq boundary
  have originalIndex : q1213BoundaryIndex original = q1213BoundaryIndex sel.boundary :=
    bounded_error_boundary_index_map trace.bounds_eq.symm sel.boundary
  have targetCount : q1213BoundaryCount N target = q1213BoundaryCount M boundary :=
    bounded_error_boundary_count_prefix M N trace boundary
  have originalCount : q1213BoundaryCount N sel.boundary = q1213BoundaryCount M original := by
    rw [← originalBack]
    exact bounded_error_boundary_count_prefix M N trace original
  have rho := q1213_actual_prefix_original_rho M N trace forests
  have sameIndex : q1213BoundaryIndex sel.boundary = q1213BoundaryIndex boundary := by
    rcases lt_trichotomy (q1213BoundaryIndex sel.boundary) (q1213BoundaryIndex boundary) with h | h | h
    · have upper := sel.crossing_lt target (by simpa only [targetIndex] using h)
      rw [targetIndex, targetCount, rho] at upper
      exact False.elim ((not_lt_of_ge crossing) upper)
    · exact h
    · have upper := later original (by simpa only [originalIndex] using h)
      have lower := sel.crossing_ge
      rw [originalCount, rho] at lower
      rw [originalIndex] at upper
      exact False.elim ((not_lt_of_ge lower) upper)
  apply Subtype.ext
  have currentAdjacent := sel.adjacent
  rw [AtomLayer.val_cast]
  omega


/-- Produce the actual bounded-prefix selection and exact stopping from
one genuine bounded-error source. Every returned fiber, label and cutoff
belongs to the SAME completed target. The boundary-support clauses remain
strictly below the source top, including the empty prefix when ell is one. -/
theorem q1217_initialGain_bounded_error_exists_actual_selected_physical_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (full : M.data.IsFull)
    {dimension particles : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory dimension particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (originalPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomSecond))).1.particle ≠ 0)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
      q1213BoundaryIndex boundary < parameters.ell ∧
      (∀ layer : AtomLayer M.data.layers.bounds,
        layer.val ≤ q1213BoundaryIndex boundary →
          gain.Definition320ClauseDAt M.wellFormed layer) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    R.deleted = ∅ ∧
    (∀ atom, R.index atom ≤ parameters.recollisionCap + 1) ∧
    (∀ layer : AtomLayer N.data.layers.bounds,
      (Finset.range (parameters.recollisionCap + 2)).biUnion
        (fun k => R.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
    (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
      Disjoint (R.atomsAtThin zeta) (R.atomsAtThin xi)) ∧
    (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) ∧
    (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
      (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
        indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
      R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
        N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
      ∀ k : ℕ, 1 ≤ k →
        R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
    (∀ layer ∈ chosen, ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
    (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
      (N.data.incidence.bondComponentNumber
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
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
      R.survivors = Finset.univ ∧
      (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
      R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
      (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower ∧
      N.data.incidence.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ
        (R.atomsThinIoi upper) ∧
      N.data.incidence.NoCBottomFixedEndIn
        ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
        ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)) ∧
    (∀ lower upper : ThinLayer N.data.layers.bounds,
      ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
        Relation.TransGen N.data.incidence.Parent a c →
        Relation.TransGen N.data.incidence.Parent c b →
        c ∈ R.atomsThinIcc lower upper) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
    (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
      (N.data.incidence.bondComponentNumber
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
          N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
            (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
    (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
      (lower : q1213OriginalHalfLower sel),
      sel.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      (lower.zetaD = none ↔ sel.layerOne.val = 1 ∨
        (q1213HalfVStar sel (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
          K.cFive⁻¹ * (sel.rhoSecond : ℝ)) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _density, _next⟩ :=
    q1213_original_half_boundary_choice M member.1.1 K reduction positive seven ten L layerCap top
  have boundaryBelow : q1213BoundaryIndex boundary < parameters.ell := by
    have bound := one.le_upper
    have highest : M.data.layers.bounds.ellHi = parameters.ell := member.1.2.1
    omega
  have prefixD : ∀ layer : AtomLayer M.data.layers.bounds,
      layer.val ≤ q1213BoundaryIndex boundary → gain.Definition320ClauseDAt M.wellFormed layer := by
    intro layer prefixOrder
    exact member.1.2.2.2.2.2.2.2 layer (by omega)
  let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, ordered, unchosen, forests, components, criterion,
    bands, convex, zero, current, positiveFibers⟩ :=
    bounded_error_selected_component_source M gain member full chosen
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  obtain ⟨sel⟩ := bounded_error_actual_original_half_upper_exists M N gain member trace chosen count
    R empty cap K reduction positive seven ten L layerCap top thin
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1.1
  obtain ⟨lower⟩ := q1213_original_half_lower_exists lowest sel
  have sameCutoff := bounded_error_half_cutoff_preserved M N trace
    (fun layer => member.1.2.2.2.2.2.2.1.1 layer) boundary one adjacent crossing later sel
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull targetFull
  have noTwo := q1218_actual_prefix_noTwo trace
    (q1218_original_realized_regular_noTwo realization originalPresentations nongrazing).2
  exact ⟨boundary, one, adjacent, crossing, later, boundaryBelow, prefixD,
    N, trace, completed, targetFull, regular, noTwo, count, labels, indices,
    empty, cap, partition, disjoint, ordered, unchosen, forests, components,
    criterion, bands, convex, zero, current, positiveFibers, sel, lower, sameCutoff, lower.stopping⟩

end
end Boltzmann.HardSphere
