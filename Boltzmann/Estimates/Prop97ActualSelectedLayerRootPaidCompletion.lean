module

public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortGain
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop97ActualRawPairGoodFortyFour
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget
public import Boltzmann.Estimates.Prop1213ActualPLAscent
public import Boltzmann.Estimates.Prop1213ActualUpperRegions
public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets
public import Boltzmann.Molecule.LayerCutRegularClauses
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.Section14GoodCountConcatenation
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB

/-!
# Root-paid completion of the same selected physical-layer Run

Keep the supplied Choice13 prefix. The existing current UP/fixed-DOWN
executor removes the strict upper region first. Its remaining Four cost
therefore charges to original whole components. The upper cost is paid
by the actual thin ascent, using original Clause B, forests and the same
prefix's literal root defects. No regional or final budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def rootPaid_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem rootPaid_prefix_rooted_count
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (clauseB layer))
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

private theorem rootPaid_prefix_unrooted_count
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := rootPaid_prefix_rooted_count M N clauseB trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem rootPaid_total_unrooted_le_steps
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => rootPaid_prefix_unrooted_count M N clauseB trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (rootPaid_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (rootPaid_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    forests
  omega

private theorem rootPaid_line_zero_defects
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  apply le_trans (Finset.sum_le_sum fun layer _ => ?_)
    (rootPaid_total_unrooted_le_steps M N clauseB forests trace)
  exact q1213_actual_line_and_subset_defects_le_unrooted N.data N.wellFormed R gamma
    empty cap layer _ (N.data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer) (closed layer)

private theorem rootPaid_weighted_defects
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
        2 * q1213ZeroRootDefect N.data R layer)) ≤ 2 * trace.stepCount := by
  have defects := rootPaid_line_zero_defects M N clauseB forests gamma trace R empty cap closed
  calc
    _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
        2 * ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
          q1213ZeroRootDefect N.data R layer) := Finset.sum_le_sum fun _ _ => by omega
    _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
          q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 defects

private theorem rootPaid_inventory_bound
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (first : AtomLayer N.data.layers.bounds → ℕ) (firstPositive : ∀ layer, 1 ≤ first layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (gamma + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) ≤
      2 * trace.stepCount + 2 * ((gamma + 1) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
  have defects := rootPaid_weighted_defects M N clauseB forests gamma trace R empty cap closed
  have pos : (∑ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (gamma + 1)).biUnion
          fun k => R.atomsAtThin ⟨layer, k⟩)) ≤
      (gamma + 1) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
    unfold layerSelectionTotalRecollisions
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun layer _ => N.data.incidence.ascPosThinNumber_le N.wellFormed.bondOrientation
      R gamma layer (first layer) (firstPositive layer) (fun k hk _ => positive layer k hk)
  have split : (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (gamma + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) =
      (∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
          2 * q1213ZeroRootDefect N.data R layer)) +
      2 * (∑ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (gamma + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by omega
  rw [split]
  exact Nat.add_le_add defects (Nat.mul_le_mul_left 2 pos)

private theorem rootPaid_sum_layers_le (data : MoleculeData) (lo hi : AtomLayer data.layers.bounds)
    (f : AtomLayer data.layers.bounds → ℕ) :
    (∑ k ∈ Finset.Icc lo.val hi.val, f (ascLayerOf data.layers lo k)) ≤ ∑ layer, f layer := by
  classical
  have injective : ∀ first ∈ Finset.Icc lo.val hi.val, ∀ second ∈ Finset.Icc lo.val hi.val,
      ascLayerOf data.layers lo first = ascLayerOf data.layers lo second → first = second := by
    intro first firstIn second secondIn equal
    have firstBounds := Finset.mem_Icc.mp firstIn
    have secondBounds := Finset.mem_Icc.mp secondIn
    have firstValue := ascLayerOf_val lo (ascMemIcc lo hi firstBounds.1 firstBounds.2)
    have secondValue := ascLayerOf_val lo (ascMemIcc lo hi secondBounds.1 secondBounds.2)
    rw [← firstValue, ← secondValue, equal]
  rw [← Finset.sum_image injective]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem rootPaid_ascent_charge
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R gamma ground lo hi cut) :
    let C := q1213ActualAscentContext N.data R gamma ground lo hi cut cap region
    (∑ k ∈ Finset.Icc C.lo C.hi,
      ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤
      2 * trace.stepCount + 2 * ((gamma + 1) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
  classical
  let C := q1213ActualAscentContext N.data R gamma ground lo hi cut cap region
  let first := fun layer : AtomLayer N.data.layers.bounds => max (pabFloorIndex lo.val cut layer.val) 1
  let inventory := fun layer : AtomLayer N.data.layers.bounds =>
    (N.data.incidence.tr129ClauseSevenExceptions R gamma layer).card +
      2 * (N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (gamma + 1)).biUnion
          fun index => R.atomsAtThin ⟨layer, index⟩) + q1213ZeroRootDefect N.data R layer)
  have charged : ∀ k, N.data.incidence.bondComponentNumber (C.posThin k) ≤
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (max (pabFloorIndex lo.val cut k) 1) (gamma + 1)).biUnion
          fun index => R.atomsAtThin ⟨ascLayerOf N.data.layers lo k, index⟩) +
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
    intro k
    have defect : N.data.incidence.bondComponentNumber
        (if pabFloorIndex lo.val cut k = 0 then
          q1213UnrootedZeroAtoms N.data R (ascLayerOf N.data.layers lo k) else ∅) ≤
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
      split_ifs
      · exact q1213_unrooted_zero_count_le N.data R _
      · rw [N.data.incidence.b1213BondComponentNumber_empty]
        exact Nat.zero_le _
    exact (N.data.incidence.forestUnion_componentNumber_le_add _ _).trans (Nat.add_le_add_left defect _)
  have pointwise : ∀ k ∈ Finset.Icc lo.val hi.val,
      (C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k) ≤
        inventory (ascLayerOf N.data.layers lo k) := by
    intro k inRange
    have bounds := Finset.mem_Icc.mp inRange
    have value := ascLayerOf_val lo (ascMemIcc lo hi bounds.1 bounds.2)
    dsimp only [inventory, first]
    rw [value]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (charged k)) _
  change (∑ k ∈ Finset.Icc lo.val hi.val,
    ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤ _
  exact (Finset.sum_le_sum pointwise).trans ((rootPaid_sum_layers_le N.data lo hi inventory).trans
    (rootPaid_inventory_bound M N clauseB forests gamma trace R empty cap closed positive
      first (fun _ => le_max_right _ _)))

private theorem rootPaid_layer_path_connected
    (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {a b : data.incidence.Atom}
    (path : Relation.TransGen data.incidence.Parent a b) :
    ∀ ha : a ∈ data.layers.atomsAt layer, ∀ hb : b ∈ data.layers.atomsAt layer,
      data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path using Relation.TransGen.trans_induction_on with
  | single edge =>
    intro ha hb
    exact Relation.EqvGen.rel _ _ (Or.inl edge)
  | @trans a b c first last ih₁ ih₂ =>
    intro ha hc
    have above := wf.layerWellFormed.atomLayer_le_of_precedes first
    have below := wf.layerWellFormed.atomLayer_le_of_precedes last
    rw [(data.layers.mem_atomsAt layer a).mp ha] at above
    rw [(data.layers.mem_atomsAt layer c).mp hc] at below
    have hb : b ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer b).mpr (Subtype.ext (le_antisymm above below))
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

private theorem rootPaid_upper_components
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (layer : AtomLayer N.data.layers.bounds) :
    N.data.incidence.bondComponentNumber
      (Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)) ≤
      M.data.layers.rootLineNumber + 2 * trace.stepCount + 2 * ((gamma + 1) *
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation) := by
  let zeta : ThinLayer N.data.layers.bounds := ⟨layer, gamma + 1⟩
  let upper := Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)
  have region := q1213_actual_upper_tail_ascent_region N.data N.wellFormed R gamma empty parent zeta
  have upperSame : R.atomsThinIoi zeta = upper := by
    ext atom
    rw [R.mem_atomsThinIoi]
    simp only [empty, Finset.notMem_empty, not_false_eq_true,
      true_and, upper, Finset.mem_filter, Finset.mem_univ]
    change (layer.1 < (N.data.layers.atomLayer atom).1 ∨
      (layer.1 = (N.data.layers.atomLayer atom).1 ∧ gamma + 1 < R.index atom)) ↔
        layer.1 < (N.data.layers.atomLayer atom).1
    have bounded := cap atom
    omega
  rw [upperSame] at region
  let C := q1213ActualAscentContext N.data R gamma upper layer N.data.layers.bounds.top
    (gamma + 2) cap region
  have charge := rootPaid_ascent_charge M N clauseB forests gamma trace R empty cap closed positive
    upper layer N.data.layers.bounds.top (gamma + 2) region
  have result := (ascComponentNumber_le C).trans (Nat.add_le_add_left charge _)
  have top : C.rline C.hi = N.data.layers.rootLines := by
    change N.data.layers.linesCrossingAt
      (ascLayerOf N.data.layers layer N.data.layers.bounds.top.val) = _
    have same : ascLayerOf N.data.layers layer N.data.layers.bounds.top.val = N.data.layers.bounds.top :=
      Subtype.ext (ascLayerOf_val layer N.data.layers.bounds.top.property)
    rw [same, N.data.layers.linesCrossingAt_top_eq_rootLines]
  rw [top, q1213_actual_prefix_root_count trace,
    q1213_actual_prefix_total_recollisions_eq M N trace forests] at result
  change N.data.incidence.bondComponentNumber upper ≤ _ at result
  simpa only [LayerData.rootLineNumber, Nat.add_assoc] using result

private theorem rootPaid_upper_noTop
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))) :
    let C := (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (data.layers.atomLayer a).1)
    upper ⊆ S ∧ data.incidence.NoCTopFixedEndIn S upper := by
  intro C S upper
  have upperInside : upper ⊆ S := by
    intro a high
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro removed
    obtain ⟨B, selectedB, inB⟩ := Finset.mem_biUnion.mp removed
    obtain ⟨c, _selected, carrier⟩ := Finset.mem_image.mp selectedB
    have inComponent : a ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c := carrier.symm ▸ inB
    have same := (data.layers.mem_atomsAt layer a).mp
      (data.incidence.componentOfClass_subset _ _ inComponent)
    exact (Nat.lt_irrefl layer.1) (same ▸ (Finset.mem_filter.mp high).2)
  refine ⟨upperInside, ?_⟩
  intro p member kind side fixed
  have original : data.incidence.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [data.incidence.portForm_univ]
    exact data.incidence.isFull_iff_no_fixedEnd.mp full _
  obtain ⟨b, _, absent, parent, _, _, _⟩ :=
    data.incidence.exists_cut_ovParent_of_newlyFixed_top wf.linePathWellFormed
      (Finset.subset_univ _) kind side (upperInside member) original fixed
  have removed : b ∈ C := by
    by_contra outside
    exact absent (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩)
  obtain ⟨B, selectedB, inB⟩ := Finset.mem_biUnion.mp removed
  obtain ⟨c, _selected, carrier⟩ := Finset.mem_image.mp selectedB
  have inComponent : b ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c := carrier.symm ▸ inB
  have bLayer := (data.layers.mem_atomsAt layer b).mp
    (data.incidence.componentOfClass_subset _ _ inComponent)
  have path := data.incidence.precedes_of_ovParent wf.linePathWellFormed
    (data.incidence.ovParent_of_ovParentIn parent)
  have order := wf.layerWellFormed.atomLayer_le_of_precedes path
  rw [bLayer] at order
  exact (Nat.not_lt_of_ge order) (Finset.mem_filter.mp member).2

private theorem rootPaid_lower_noBottom
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))) :
    let C := (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (data.layers.atomLayer a).1)
    data.incidence.NoCBottomFixedEndIn (S \ upper) (S \ upper) := by
  intro C S upper p member kind side fixed
  obtain ⟨alive, notHigh⟩ := Finset.mem_sdiff.mp member
  have low : (data.layers.atomLayer (data.incidence.portAtom p)).1 ≤ layer.1 := by
    by_contra notLow
    exact notHigh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge notLow⟩)
  have original : data.incidence.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [data.incidence.portForm_univ]
    exact data.incidence.isFull_iff_no_fixedEnd.mp full _
  obtain ⟨b, _, absent, child, _, _, _⟩ :=
    data.incidence.exists_cut_ovChild_of_newlyFixed_bottom wf.linePathWellFormed
      (Finset.subset_univ _) kind side member original fixed
  have path := data.incidence.precedes_of_ovParent wf.linePathWellFormed
    (data.incidence.ovParent_of_ovParentIn child)
  have order := wf.layerWellFormed.atomLayer_le_of_precedes path
  have bLow : (data.layers.atomLayer b).1 ≤ layer.1 := order.trans low
  have bNotHigh : b ∉ upper := by
    intro high
    exact (Nat.not_lt_of_ge bLow) (Finset.mem_filter.mp high).2
  have removed : b ∈ C := by
    by_contra outside
    exact absent (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩, bNotHigh⟩)
  obtain ⟨B, chosenB, bIn⟩ := Finset.mem_biUnion.mp removed
  obtain ⟨c, chosen, carrier⟩ := Finset.mem_image.mp chosenB
  have bInComponent : b ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c := carrier.symm ▸ bIn
  have bLayer : b ∈ data.layers.atomsAt layer := data.incidence.componentOfClass_subset _ _ bInComponent
  rw [(data.layers.mem_atomsAt layer b).mp bLayer] at order
  have pLayer : data.incidence.portAtom p ∈ data.layers.atomsAt layer :=
    (data.layers.mem_atomsAt layer _).mpr (Subtype.ext (le_antisymm low order))
  have same := data.incidence.lemma127_atomBondComponent_eq (data.layers.atomsAt layer)
    (rootPaid_layer_path_connected data wf layer path pLayer bLayer)
  have bClass := (data.incidence.lemma127_mem_componentOfClass_iff _ c ⟨b, bLayer⟩).mp bInComponent
  have pIn : data.incidence.portAtom p ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c :=
    (data.incidence.lemma127_mem_componentOfClass_iff _ c ⟨_, pLayer⟩).mpr (same.trans bClass)
  exact (Finset.mem_sdiff.mp alive).2 (Finset.mem_biUnion.mpr
    ⟨data.incidence.componentOfClass (data.layers.atomsAt layer) c,
      Finset.mem_image.mpr ⟨c, chosen, rfl⟩, pIn⟩)

private theorem classified_normal_shape
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent)
    (shape : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
  rcases shape with two | three | four | pair
  · exact Or.inr (Or.inl (Or.inl two))
  · by_cases good : InitialGainGoodness.Component.IsGoodThree gain ctx earlier X
    · rcases good with old | marked
      · exact Or.inl (Or.inl (Or.inl old))
      · exact Or.inl (Or.inr ⟨Or.inl marked.1, marked.2⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
  · exact Or.inr (Or.inr four)
  · by_cases good : ctx.IsGoodThirtyThreeA X
    · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨pair, good⟩)))

private theorem same_component_two_after_fixing {M : RawIncidence}
    {X Y : M.CutComponent} (same : X.Equiv Y) {k : M.Atom}
    (kept : k ∈ X.atoms) (f : M.Port) (old : X.IsTwoAfterFixing k f) :
    Y.IsTwoAfterFixing k f := by
  have fixed (p : M.Port) (member : p ∈ M.portsAtAtom k) :
      X.FixedAfterFixing k f p ↔ Y.FixedAfterFixing k f p := by
    have owner : M.portAtom p = k := (M.mem_portsAtAtom _ _).mp member
    have remains : M.portAtom p ∈ (X.remainder (X.atoms.erase k)).atoms := by
      change M.portAtom p ∈ X.atoms \ X.atoms.erase k
      rw [owner]
      exact Finset.mem_sdiff.mpr ⟨kept, fun erased => (Finset.mem_erase.mp erased).1 rfl⟩
    have form := (same.remainder (X.atoms.erase k)).portForm_eq remains
    unfold CutComponent.FixedAfterFixing
    rw [← same.atoms_eq]
    rw [form]
  obtain ⟨count, cSide, oNonserial⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · have filters : (M.portsAtAtom k).filter (fun p => ¬ Y.FixedAfterFixing k f p) =
        (M.portsAtAtom k).filter (fun p => ¬ X.FixedAfterFixing k f p) := by
      apply Finset.filter_congr
      intro p member
      exact not_congr (fixed p member).symm
    rw [filters]
    exact count
  · intro kind
    rcases cSide kind with top | bottom
    · left
      intro p member marked
      exact top p member ((fixed p member).mpr marked)
    · right
      intro p member marked
      exact bottom p member ((fixed p member).mpr marked)
  · intro kind p member marked q member' marked' different
    exact oNonserial kind p member ((fixed p member).mpr marked)
      q member' ((fixed q member').mpr marked') different

private theorem same_component_good_fortyFour {M : RawIncidence} {d : ℕ}
    (ctx : GoodnessContext d M) {X Y : M.CutComponent} (same : X.Equiv Y)
    (old : ctx.IsGoodFortyFour X) : ctx.IsGoodFortyFour Y := by
  obtain ⟨shape, n, n', different, atoms, e, e', free, owner, free', owner',
    becomes, nearX, nearV⟩ := old
  have atN : n ∈ X.atoms := by rw [atoms]; exact Finset.mem_insert_self _ _
  have atN' : n' ∈ X.atoms := by
    rw [atoms]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n')
  have freeY : Y.IsFreePort e :=
    ⟨same.atoms_eq ▸ free.1, (same.portForm_eq free.1).symm.trans free.2⟩
  have freeY' : Y.IsFreePort e' :=
    ⟨same.atoms_eq ▸ free'.1, (same.portForm_eq free'.1).symm.trans free'.2⟩
  have becomesY : Y.BecomesThirtyThreeA n n' e e' := by
    rcases becomes with first | second
    · exact Or.inl (same_component_two_after_fixing same atN' e' first)
    · exact Or.inr (same_component_two_after_fixing same atN e second)
  exact ⟨same.isFortyFour_iff.mp shape, n, n', different,
    same.atoms_eq.symm.trans atoms, e, e', freeY, owner, freeY', owner',
    becomesY, nearX, nearV⟩

private theorem actual_part_head_cons {α : Type*} (steps : List α) (first : α)
    (head : steps.head? = some first) : steps = first :: steps.tail := by
  cases recorded : steps with
  | nil => simp [recorded] at head
  | cons sa rest =>
    have equal : sa = first := by
      simpa only [recorded, List.head?_cons, Option.some.injEq] using head
    simp only [List.tail_cons, equal]

private theorem normal_component_readback
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let X := (CutComponent.remainderOf data.incidence sa.1).piece sa.2
    X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA := by
  intro X
  rcases shape with two | three | four | pair
  · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular _ _).mpr two)
  · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular _ _).mpr three))
  · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular _ _).mpr four)))
  · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular _ _).mpr pair)))

private theorem actual_one_components_normal_or_good44
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (L : Finset data.incidence.Atom) {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence))
    (family : Finset (data.incidence.Atom × data.incidence.Atom)) (gamma : ℕ)
    (result : ActualUniformOriginalChoice13Runs data L D support family gamma) :
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
    ∀ sa ∈ result.one.steps,
      let X := (CutComponent.remainderOf data.incidence sa.1).piece sa.2
      (X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) ∨ ctx.IsGoodFortyFour X := by
  intro ctx sa member
  rw [result.oneSteps] at member
  obtain ⟨entry, recorded, inBlock⟩ := List.mem_flatMap.mp member
  obtain ⟨original, inPart, sameStep⟩ := List.mem_map.mp inBlock
  subst sa
  obtain ⟨selected, removed⟩ := result.ledgerMasks entry recorded
  obtain ⟨pairMember, uniform, _primitive, _start, _remaining, _four, first,
    _firstShape, _count, tailShapes, partCuts⟩ := result.pairFacts entry.1 selected
  have chosen : data.incidence.componentOfClass L entry.1 ∈
      result.selected.image (data.incidence.componentOfClass L) :=
    Finset.mem_image.mpr ⟨entry.1, selected, rfl⟩
  have equiv (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (inside : sa.2 ⊆ data.incidence.componentOfClass L entry.1) :
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).Equiv
        ((CutComponent.remainderOf data.incidence (sa.1 \ entry.2)).piece sa.2) := by
    refine ⟨rfl, ?_⟩
    intro p owned
    change (¬ data.incidence.SegmentIntact sa.1 (data.incidence.portEdge p) ↔
      ¬ data.incidence.SegmentIntact (sa.1 \ entry.2) (data.incidence.portEdge p))
    exact not_congr (p1218_selectTerminal_otherParts_port_isolation wf.linePathWellFormed
      result.selectFamily result.selectTerminal chosen (Finset.subset_univ _) removed (inside owned)).1.symm
  have partRecorded := actual_part_head_cons (result.oneParts entry.1).steps
    (Finset.univ, {(result.pair entry.1).1, (result.pair entry.1).2}) first
  rw [partRecorded] at inPart
  rcases List.mem_cons.mp inPart with rfl | tailMember
  · obtain ⟨_present, _subset, owners⟩ := result.fiberOwners entry.1 selected
    have inside : {(result.pair entry.1).1, (result.pair entry.1).2} ⊆
        data.incidence.componentOfClass L entry.1 := by
      intro atom inPair
      rcases Finset.mem_insert.mp inPair with rfl | last
      · exact (owners _ pairMember).1
      · rw [Finset.mem_singleton.mp last]
        exact (owners _ pairMember).2
    obtain ⟨different, e, e', owner, owner', shape, free, free', _regular,
      _regular', after, nearX, nearV⟩ := uniform
    have originalGood : ctx.IsGoodFortyFour
        (data.incidence.pairPiece (result.pair entry.1).1 (result.pair entry.1).2) := by
      apply q97_actual_pair_goodFortyFour_of_raw_afterFixing wf.linePathWellFormed
        wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        ctx different owner owner' shape free free' after
      · intro state stateMember
        change dist (state.1 (data.incidence.portEdge e)).1
          (state.1 (data.incidence.portEdge e')).1 ≤ D.epsOneMinusUpsilon
        exact nearX state stateMember
      · intro state stateMember
        change dist (state.1 (data.incidence.portEdge e)).2
          (state.1 (data.incidence.portEdge e')).2 ≤ D.epsOneMinusUpsilon
        exact nearV state stateMember
    exact Or.inr (same_component_good_fortyFour ctx (equiv _ inside) originalGood)
  · have partMember : original ∈ (result.oneParts entry.1).steps := by
      rw [partRecorded]
      exact List.mem_cons_of_mem _ tailMember
    have same := equiv original (partCuts original partMember)
    have originalShape := normal_component_readback data wf regular original (tailShapes original tailMember)
    apply Or.inl
    rcases originalShape with two | three | four | pair
    · exact Or.inl (same.isTwo_iff.mp two)
    · exact Or.inr (Or.inl (same.isThree_iff.mp three))
    · exact Or.inr (Or.inr (Or.inl (same.isFour_iff.mp four)))
    · exact Or.inr (Or.inr (Or.inr (same.isThirtyThreeA_iff.mp pair)))

/-- Complete the same selected-layer Choice13 prefix with the actual
UP/fixed-DOWN execution. Its upper ascent and original whole-component
inventory pay Four and EMPTY by original roots, recollisions and the actual
prefix length. The literal chronological prefix and uniform Good44 heads
are preserved; no desired budget, class or gain is supplied. -/
theorem q97_actual_uniform_choice13_root_paid_completion
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (gamma : ℕ) (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (layer : AtomLayer N.data.layers.bounds) {d : ℕ}
    (D : N.data.incidence.SplittingData d) (support : Set (Definition94Variables d N.data.incidence))
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (result : ActualUniformOriginalChoice13Runs N.data (N.data.layers.atomsAt layer) D support family gamma)
    (gain : InitialGainSet N.data) :
    let chosen := actualNativePrimitivePortChoice13Run result
    let C := (result.selected.image (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)
    let cost := 2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers source.molecule.wellFormed.bondOrientation)
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    ∃ (suffix T : N.data.incidence.proposition1217Tally),
      chosen.remaining = S ∧ suffix.start = chosen.remaining ∧
      T.start = Finset.univ ∧ T.steps = chosen.steps ++ suffix.steps ∧
      T.fourCount = chosen.fourCount + suffix.fourCount ∧
      N.data.incidence.bondComponentNumber upper ≤
        source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
          2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers source.molecule.wellFormed.bondOrientation) ∧
      suffix.fourCount + GoodnessContext.emptyEndCount N.data.incidence ≤ cost ∧
      (∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      GoodnessContext.badCount (q1217TallyComponents T) ≤ chosen.fourCount + cost ∧
      ctx.goodCount (chosen.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ≤
        ctx.goodCount (q1217TallyComponents T) ∧
      proposition1217Gain d
          (ctx.goodCount (chosen.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
          chosen.fourCount ≤
        proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
          (GoodnessContext.badCount (q1217TallyComponents T)) + (d : ℝ) * (cost : ℝ) ∧
      let cutPrefix := chosen.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)
      let tree := OperationTree.ofCuts N.data.incidence (Definition94Variables d N.data.incidence)
        (suffix.steps.map Prod.snd) cutPrefix.length
      let branch := OperationTree.branchOfCuts N.data.incidence (Definition94Variables d N.data.incidence)
        (suffix.steps.map Prod.snd) cutPrefix.length
      let initial : OperationTree.State N.data.incidence (Definition94Variables d N.data.incidence) :=
        ⟨cutPrefix ++ CutMolecule.optional (CutComponent.remainderOf N.data.incidence chosen.remaining), support⟩
      tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal initial ∧
        branch.run initial = ⟨q1217TallyComponents T, support⟩ := by
  intro chosen C S upper cost ctx
  let data := N.data
  have regular : data.incidence.IsRegular := data.incidence.isRegular_of_isFull full
  have chosenRead := actual_native_primitive_port_choice13_run_program result
  have chosenStart : chosen.start = Finset.univ := chosenRead.2.1
  have chosenEnd : chosen.remaining = S := chosenRead.2.2.1.trans result.oneEnd
  obtain ⟨upperInside, noTop⟩ := rootPaid_upper_noTop data N.wellFormed full layer result.selected
  have noBottom := rootPaid_lower_noBottom data N.wellFormed full layer result.selected
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT, _P, _Q, _nativeT, suffix,
    _upRun, _upEmpty, _upStart, _upRecorded, _downRun, _downEmpty, _downStart, _downFour,
    _pStart, _pEnd, _pSteps, _qStart, _qSteps, _tStart, _tSteps, _tFour, _tNoB, _tNo44,
    suffixStart, _suffixSteps, _suffixFour, _suffixNoB, _suffixNo44, suffixBudget, suffixShapes⟩ :=
    q1215_actual_current_up_down_source_tally data N.wellFormed regular noTwo S upper upperInside noTop noBottom
  have sameStart : suffix.start = chosen.remaining := suffixStart.trans chosenEnd.symm
  let completed := chosen.appendRun suffix.toproposition1217Run sameStart
  let T : data.incidence.proposition1217Tally :=
    { toproposition1217Run := completed
      complete := (chosen.appendRun_remaining suffix.toproposition1217Run sameStart).trans suffix.complete }
  have sameSteps : T.steps = chosen.steps ++ suffix.steps := rfl
  have four : T.fourCount = chosen.fourCount + suffix.fourCount :=
    chosen.appendRun_fourCount suffix.toproposition1217Run sameStart
  have fullComponents : (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
        data.incidence.degreeIn Finset.univ a = 4) ∧
      data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ≤
      data.incidence.bondComponentNumber Finset.univ := by
    have subset := Finset.card_le_card (Finset.filter_subset (fun c : data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
        data.incidence.degreeIn Finset.univ a = 4) ∧
      data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S) Finset.univ)
    simpa only [Finset.card_univ, data.incidence.def128_card_bondComponent] using subset
  have whole := q97_actual_prefix_component_empty_budget_of_source_clauses source clauseB lifespans trace
  have upperCost := rootPaid_upper_components source.molecule N clauseB forests gamma trace R empty cap
    parent closed positive layer
  have suffixCost : suffix.fourCount + GoodnessContext.emptyEndCount data.incidence ≤ cost := by
    have bounded := suffixBudget.trans (Nat.add_le_add_left fullComponents _)
    dsimp only [cost]
    dsimp only [data, upper] at bounded ⊢
    omega
  have components : q1217TallyComponents T =
      chosen.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2) ++
        suffix.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    rw [q1217TallyComponents, sameSteps, List.map_append]
  have prefixClassified : ∀ X ∈ chosen.steps.map
      (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2),
      ∀ earlier : data.incidence.CutMolecule,
        InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
          InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
    intro X member earlier
    obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp member
    rcases chosenRead.1 with same | same
    · have recordedOne : sa ∈ result.one.steps := same ▸ recorded
      rcases actual_one_components_normal_or_good44 data N.wellFormed regular (data.layers.atomsAt layer)
          D support family gamma result sa recordedOne with normal | good44
      · exact classified_normal_shape gain ctx earlier _ normal
      · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx
          (Or.inr (Or.inr (Or.inr (Or.inl good44)))))
    · have recordedThree : sa ∈ result.three.steps := same ▸ recorded
      exact classified_normal_shape gain ctx earlier _ (result.threeNormal sa recordedThree)
  have classified : ∀ i X, (q1217TallyComponents T)[i]? = some X →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
        InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
          GoodnessContext.IsBad X := by
    intro i X position
    have member := List.mem_of_getElem? position
    rw [components] at member
    rcases List.mem_append.mp member with before | after
    · exact prefixClassified X before _
    · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp after
      exact classified_normal_shape gain ctx _ _
        (normal_component_readback data N.wellFormed regular sa (suffixShapes sa recorded))
  have bad : GoodnessContext.badCount (q1217TallyComponents T) ≤ chosen.fourCount + cost := by
    have exactFour := q1217_actual_tally_context_four_count
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular T
    unfold GoodnessContext.badCount
    rw [exactFour, four]
    omega
  have good : ctx.goodCount (chosen.steps.map
      (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2)) ≤
      ctx.goodCount (q1217TallyComponents T) := by
    rw [components]
    exact (Nat.le_add_right _ _).trans (section14_goodCount_append ctx _ _)
  have paid : proposition1217Gain d
      (ctx.goodCount (chosen.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2)))
      chosen.fourCount ≤
      proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
        (GoodnessContext.badCount (q1217TallyComponents T)) + (d : ℝ) * (cost : ℝ) := by
    have goodReal : (ctx.goodCount (chosen.steps.map
        (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2)) : ℝ) ≤
        ctx.goodCount (q1217TallyComponents T) := by exact_mod_cast good
    have badReal : (GoodnessContext.badCount (q1217TallyComponents T) : ℝ) ≤
        (chosen.fourCount : ℝ) + cost := by exact_mod_cast bad
    have weightedGood := mul_le_mul_of_nonneg_left goodReal
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    have weightedBad := mul_le_mul_of_nonneg_left badReal (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    dsimp only [proposition1217Gain]
    linarith
  let cutPrefix := chosen.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2)
  have actual := q1217_actual_tally_operation_after_prefix
    (Definition94Variables d data.incidence) suffix cutPrefix support
  have outputSame : cutPrefix ++ q1217TallyComponents suffix = q1217TallyComponents T := by
    rw [components]
    rfl
  rw [sameStart, outputSame] at actual
  exact ⟨suffix, T, chosenEnd, sameStart, chosenStart, sameSteps, four, upperCost, suffixCost,
    suffixShapes, classified, bad, good, paid, actual⟩


/-- **The complement of any selected components of one layer**: one UP/DOWN
tally from the complement, whose Four count is bounded by the components of
the strict upper region and the full degree-4 components of the complement. -/
theorem q97_actual_selected_layer_complement_tally
    (N : LabeledMolecule) (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (layer : AtomLayer N.data.layers.bounds)
    (selected : Finset (N.data.incidence.BondComponent (N.data.layers.atomsAt layer))) :
    let C := (selected.image (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)
    ∃ suffix : N.data.incidence.proposition1217Tally,
      suffix.start = S ∧
      suffix.fourCount ≤ N.data.incidence.bondComponentNumber upper +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro C S upper
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull full
  obtain ⟨upperInside, noTop⟩ := rootPaid_upper_noTop N.data N.wellFormed full layer selected
  have noBottom := rootPaid_lower_noBottom N.data N.wellFormed full layer selected
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT, _P, _Q, _nativeT, suffix,
    _upRun, _upEmpty, _upStart, _upRecorded, _downRun, _downEmpty, _downStart, _downFour,
    _pStart, _pEnd, _pSteps, _qStart, _qSteps, _tStart, _tSteps, _tFour, _tNoB, _tNo44,
    suffixStart, _suffixSteps, _suffixFour, _suffixNoB, _suffixNo44, suffixBudget, suffixShapes⟩ :=
    q1215_actual_current_up_down_source_tally N.data N.wellFormed regular noTwo S upper upperInside
      noTop noBottom
  exact ⟨suffix, suffixStart, suffixBudget, suffixShapes⟩

/-- **The same completion with the strict-upper component count kept, and no
`{33B}` piece.**  The suffix Four count is bounded by the components of the
strict upper region and the full degree-4 components of the complement; every
piece is a `{2}`, `{3}`, `{4}`, `{33A}` or good `{44}`. -/
theorem q97_actual_uniform_choice13_completion_noB
    (N : LabeledMolecule) (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (gamma : ℕ) (layer : AtomLayer N.data.layers.bounds) {d : ℕ}
    (D : N.data.incidence.SplittingData d) (support : Set (Definition94Variables d N.data.incidence))
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (result : ActualUniformOriginalChoice13Runs N.data (N.data.layers.atomsAt layer) D support family gamma)
    (gain : InitialGainSet N.data) :
    let chosen := actualNativePrimitivePortChoice13Run result
    let C := (result.selected.image (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    ∃ (suffix T : N.data.incidence.proposition1217Tally),
      chosen.remaining = S ∧ suffix.start = chosen.remaining ∧
      T.start = Finset.univ ∧ T.steps = chosen.steps ++ suffix.steps ∧
      T.fourCount = chosen.fourCount + suffix.fourCount ∧
      suffix.fourCount ≤ N.data.incidence.bondComponentNumber upper +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      ctx.goodCount (chosen.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ≤
        ctx.goodCount (q1217TallyComponents T) ∧
      (∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB) := by
  intro chosen C S upper ctx
  let data := N.data
  have regular : data.incidence.IsRegular := data.incidence.isRegular_of_isFull full
  have chosenRead := actual_native_primitive_port_choice13_run_program result
  have chosenStart : chosen.start = Finset.univ := chosenRead.2.1
  have chosenEnd : chosen.remaining = S := chosenRead.2.2.1.trans result.oneEnd
  obtain ⟨upperInside, noTop⟩ := rootPaid_upper_noTop data N.wellFormed full layer result.selected
  have noBottom := rootPaid_lower_noBottom data N.wellFormed full layer result.selected
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT, _P, _Q, _nativeT, suffix,
    _upRun, _upEmpty, _upStart, _upRecorded, _downRun, _downEmpty, _downStart, _downFour,
    _pStart, _pEnd, _pSteps, _qStart, _qSteps, _tStart, _tSteps, _tFour, _tNoB, _tNo44,
    suffixStart, _suffixSteps, _suffixFour, _suffixNoB, _suffixNo44, suffixBudget, suffixShapes⟩ :=
    q1215_actual_current_up_down_source_tally data N.wellFormed regular noTwo S upper upperInside noTop noBottom
  have sameStart : suffix.start = chosen.remaining := suffixStart.trans chosenEnd.symm
  let completed := chosen.appendRun suffix.toproposition1217Run sameStart
  let T : data.incidence.proposition1217Tally :=
    { toproposition1217Run := completed
      complete := (chosen.appendRun_remaining suffix.toproposition1217Run sameStart).trans suffix.complete }
  have sameSteps : T.steps = chosen.steps ++ suffix.steps := rfl
  have four : T.fourCount = chosen.fourCount + suffix.fourCount :=
    chosen.appendRun_fourCount suffix.toproposition1217Run sameStart
  have components : q1217TallyComponents T =
      chosen.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2) ++
        suffix.steps.map (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    rw [q1217TallyComponents, sameSteps, List.map_append]
  have prefixClassified : ∀ X ∈ chosen.steps.map
      (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2),
      ∀ earlier : data.incidence.CutMolecule,
        InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
          InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
    intro X member earlier
    obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp member
    rcases chosenRead.1 with same | same
    · have recordedOne : sa ∈ result.one.steps := same ▸ recorded
      rcases actual_one_components_normal_or_good44 data N.wellFormed regular (data.layers.atomsAt layer)
          D support family gamma result sa recordedOne with normal | good44
      · exact classified_normal_shape gain ctx earlier _ normal
      · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx
          (Or.inr (Or.inr (Or.inr (Or.inl good44)))))
    · have recordedThree : sa ∈ result.three.steps := same ▸ recorded
      exact classified_normal_shape gain ctx earlier _ (result.threeNormal sa recordedThree)
  have classified : ∀ i X, (q1217TallyComponents T)[i]? = some X →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
        InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
          GoodnessContext.IsBad X := by
    intro i X position
    have member := List.mem_of_getElem? position
    rw [components] at member
    rcases List.mem_append.mp member with before | after
    · exact prefixClassified X before _
    · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp after
      exact classified_normal_shape gain ctx _ _
        (normal_component_readback data N.wellFormed regular sa (suffixShapes sa recorded))
  have good : ctx.goodCount (chosen.steps.map
      (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2)) ≤
      ctx.goodCount (q1217TallyComponents T) := by
    rw [components]
    exact (Nat.le_add_right _ _).trans (section14_goodCount_append ctx _ _)
  have noB : ∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB := by
    intro X member
    rw [components] at member
    rcases List.mem_append.mp member with before | after
    · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp before
      rcases chosenRead.1 with same | same
      · have recordedOne : sa ∈ result.one.steps := same ▸ recorded
        rcases actual_one_components_normal_or_good44 data N.wellFormed regular
            (data.layers.atomsAt layer) D support family gamma result sa recordedOne with
          normal | good44
        · exact c12_not_thirtyThreeB_of_shape normal
        · exact c12_not_thirtyThreeB_of_fortyFour good44.1
      · have recordedThree : sa ∈ result.three.steps := same ▸ recorded
        exact c12_not_thirtyThreeB_of_shape (result.threeNormal sa recordedThree)
    · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp after
      exact c12_not_thirtyThreeB_of_shape
        (normal_component_readback data N.wellFormed regular sa (suffixShapes sa recorded))
  exact ⟨suffix, T, chosenEnd, sameStart, chosenStart, sameSteps, four, suffixBudget,
    suffixShapes, classified, good, noB⟩
/-- **The same completion with the strict-upper component count kept.**  The
suffix Four count is bounded by the components of the strict upper region and
the full degree-4 components of the complement; no recollision total and no
source budget is read, so the upper region can be paid by any ascent. -/
theorem q97_actual_uniform_choice13_completion
    (N : LabeledMolecule) (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (gamma : ℕ) (layer : AtomLayer N.data.layers.bounds) {d : ℕ}
    (D : N.data.incidence.SplittingData d) (support : Set (Definition94Variables d N.data.incidence))
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (result : ActualUniformOriginalChoice13Runs N.data (N.data.layers.atomsAt layer) D support family gamma)
    (gain : InitialGainSet N.data) :
    let chosen := actualNativePrimitivePortChoice13Run result
    let C := (result.selected.image (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id
    let S := Finset.univ \ C
    let upper := Finset.univ.filter (fun a => layer.1 < (N.data.layers.atomLayer a).1)
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    ∃ (suffix T : N.data.incidence.proposition1217Tally),
      chosen.remaining = S ∧ suffix.start = chosen.remaining ∧
      T.start = Finset.univ ∧ T.steps = chosen.steps ++ suffix.steps ∧
      T.fourCount = chosen.fourCount + suffix.fourCount ∧
      suffix.fourCount ≤ N.data.incidence.bondComponentNumber upper +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      ctx.goodCount (chosen.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ≤
        ctx.goodCount (q1217TallyComponents T) := by
  intro chosen C S upper ctx
  obtain ⟨suffix, T, chosenEnd, sameStart, chosenStart, sameSteps, four, suffixBudget,
    suffixShapes, classified, good, _noB⟩ :=
    q97_actual_uniform_choice13_completion_noB N full noTwo gamma layer D support family result gain
  exact ⟨suffix, T, chosenEnd, sameStart, chosenStart, sameSteps, four, suffixBudget,
    suffixShapes, classified, good⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
