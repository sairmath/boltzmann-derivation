module

public import Boltzmann.Estimates.Prop1217InitialGainOriginalFactorGain
public import Boltzmann.Estimates.Prop1217ActualNearBadThirtyThreeCount

/-!
# Original actual factor with its unabsorbed bad-33A loss

The very same actual tally produces its bad-33A count. It contributes 16
times that count to the density inequality, hence upsilon/2 times that
count to the exponent loss. Original C4/C11, rho/H0 and Four budgets are
unchanged; the original initial-gain scalar is paid exactly once.
No bad-count bound or all-good convention is assumed. Removing the final
explicit loss still requires the real nonprimitive refinement and original
primitive strongly-degenerate exception budget; those are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def initialGain_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem initialGain_q1213_actual_selected_steps_le_total_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    trace.stepCount ≤ layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  rw [q1213_actual_prefix_total_recollisions_eq M N trace
    (fun layer => member.2.2.2.2.2.1.1 layer)]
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

private theorem initialGain_q1213_actual_prefix_rooted_count_ge_original
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (member.2.2.2.2.1 layer))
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

private theorem initialGain_q1213_actual_prefix_unrooted_count_add_original_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := initialGain_q1213_actual_prefix_rooted_count_ge_original M N gain member trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem initialGain_q1213_actual_prefix_total_unrooted_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => initialGain_q1213_actual_prefix_unrooted_count_add_original_le M N gain member trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (initialGain_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (initialGain_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    (fun layer => member.2.2.2.2.2.1.1 layer)
  omega
private theorem mixed_unreached_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K) :
    (q1217HalfUnreachedInitial sel).card ≤
      q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount := by
  have lowest : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  have subset := q1217_half_unreached_initial_subset N lowest R sel
  have counted := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have unionBound := Finset.card_biUnion_le (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (t := fun layer => N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer)
  have each := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (fun layer _ => q1213_actual_line_exceptions_le_unrooted N.data R parameters.recollisionCap empty cap layer)
  have total := initialGain_q1213_actual_prefix_total_unrooted_le_steps M N gain member trace
  exact counted.trans (Nat.add_le_add_left (unionBound.trans (each.trans total)) _)
private theorem effective_endpoint_supported (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {first second : M.data.incidence.BottomEnd}
    (pair : Sym2.mk first second ∈ initialLinkReplacementBottomPairs M lowest candidate) :
    M.data.LineHasInitialLink M.wellFormed (M.data.incidence.lineOfEdge second.val) := by
  have label := (initialLinkReplacementBottomPairs_support_iff M lowest candidate second).mp
    ⟨Sym2.mk first second, pair, Sym2.mem_mk_right _ _⟩
  obtain ⟨line, supported, equal⟩ := (mem_initialLinkLabelSet M _).mp label
  exact M.labels.injective equal ▸ supported
private theorem mixed_reached_partner_charges
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N))) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let chosen := q1217HalfLinkedRetained sel
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    ∃ first second : {p // p ∈ chosen} → N.data.incidence.BottomEnd,
      Function.Injective first ∧
      (∀ p, N.data.incidence.edgeForm (first p).val ≠ .emptyEnd ∧ second p ≠ first p ∧
        Sym2.mk (first p) (second p) ∈ initialLinkReplacementBottomPairs N lowest candidate ∧
        (N.data.incidence.lineOfEdge (first p).val = p.val ∨
          N.data.incidence.LinesConnectedVia Y p.val (N.data.incidence.lineOfEdge (first p).val))) ∧
      (∀ p, N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val) →
        N.data.incidence.edgeForm (second p).val ≠ .emptyEnd) ∧
      chosen.card ≤
        (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
          (N.data.incidence.lineOfEdge (second p).val)).card +
        2 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount) := by
  intro lowest chosen Y A
  obtain ⟨first, second, injective, actual, allBad⟩ :=
    q1217_half_effective_retained_charges lowest empty ordered sel candidate
  let reaches := fun p : {p // p ∈ chosen} =>
    N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val)
  let bad := (q1217HalfUnreachedInitial sel).image N.wellFormed.lineEndWellFormed.bottomEndOf
  have missed : (Finset.univ.filter fun p => ¬ reaches p) ⊆
      (Finset.univ.filter fun p => second p ∈ bad) := by
    intro p lost
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨N.data.incidence.lineOfEdge (second p).val, ?_,
      N.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge (second p)⟩
    apply Finset.mem_filter.mpr
    exact ⟨(mem_linesWithInitialLink N _).mpr
      (effective_endpoint_supported N lowest candidate (actual p).2.2.1), (Finset.mem_filter.mp lost).2⟩
  have lineCount := mixed_unreached_count M N gain member trace R empty cap sel
  have badCount : bad.card ≤
      q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount :=
    Finset.card_image_le.trans lineCount
  have lostCount := ((Finset.card_le_card missed).trans (allBad bad)).trans
    (Nat.mul_le_mul_left 2 badCount)
  have partition : (Finset.univ.filter reaches).card + (Finset.univ.filter fun p => ¬ reaches p).card =
      chosen.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {p // p ∈ chosen})) (p := reaches)
  refine ⟨first, second, injective, actual, ?_, ?_⟩
  · intro p meets isEmpty
    obtain ⟨atom, _, onLine⟩ := meets
    have belongs := (N.data.incidence.mem_atomsOnLine _ atom).mpr onLine
    have bottomEmpty : N.data.incidence.edgeForm
        (N.wellFormed.lineEndWellFormed.bottomEndOf (N.data.incidence.lineOfEdge (second p).val)).val = .emptyEnd := by
      rwa [N.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
    rw [N.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd N.wellFormed.linePathWellFormed _ bottomEmpty] at belongs
    exact Finset.notMem_empty atom belongs
  · change chosen.card ≤ (Finset.univ.filter reaches).card + _
    omega
private theorem mixed_reached_charge_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N))) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let chosen := q1217HalfLinkedRetained sel
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    ∃ first second : {p // p ∈ chosen} → N.data.incidence.BottomEnd,
      Function.Injective first ∧
      (∀ p, N.data.incidence.edgeForm (first p).val ≠ .emptyEnd ∧ second p ≠ first p ∧
        Sym2.mk (first p) (second p) ∈ initialLinkReplacementBottomPairs N lowest candidate ∧
        (N.data.incidence.lineOfEdge (first p).val = p.val ∨
          N.data.incidence.LinesConnectedVia Y p.val (N.data.incidence.lineOfEdge (first p).val))) ∧
      (∀ p, N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val) →
        N.data.incidence.edgeForm (second p).val ≠ .emptyEnd) ∧
      let reached := (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card
      (q1217HalfNoneRetained sel).card ≤ reached + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total ∧
        (lower.rhoThird : ℝ) / 2 ≤ (reached : ℝ) + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total := by
  intro lowest chosen Y A nextAvoidance total
  obtain ⟨first, second, injective, actual, nonempty, reachedBound⟩ :=
    mixed_reached_partner_charges M N gain member trace R empty cap ordered sel candidate
  have coverage := q1217_initialGain_actual_charge_coverage ⟨M, gain⟩ N trace member empty sel
  have deletion := initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosenLayers budget
  have count : (q1217HalfNoneRetained sel).card ≤
      (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total := by
    dsimp only [chosen, A, nextAvoidance, total] at *
    omega
  refine ⟨first, second, injective, actual, nonempty, count, ?_⟩
  have density := q1217_half_none_retained_count lower absent five
  have castCount : ((q1217HalfNoneRetained sel).card : ℝ) ≤
      ((Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card : ℝ) + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total := by
    exact_mod_cast count
  exact density.trans castCount
private theorem mixed_near_far_charge_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let near := q1217ActualSupportedNearEdges N lowest A closed candidate entry D
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    (q1217HalfNoneRetained sel).card ≤ 2 * (near.card + far.card) + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total ∧
      (lower.rhoThird : ℝ) / 2 ≤ 2 * ((near.card : ℝ) + far.card) + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total := by
  intro lowest Y A closed free atoms nativeY view entry near far nextAvoidance total
  obtain ⟨first, second, injective, actual, nonempty, count, density⟩ :=
    mixed_reached_charge_density M N gain member trace chosenLayers budget R empty cap ordered
      sel lower absent five candidate
  let chosen := q1217HalfLinkedRetained sel
  let reached : Finset {p // p ∈ chosen} := Finset.univ.filter fun p =>
    N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val)
  let embed := q1217ActualReachedBottomEmbedding N.data N.wellFormed A closed
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
  have witnesses (p : {p // p ∈ reached}) :
      ∃ edge : q1217ActualFreeEffectiveEdge N lowest A candidate,
        initialLinkReplacementBottomEndpoints N lowest candidate edge.val = Sym2.mk (first p.val) (second p.val) ∧
        edge ∈ near ∪ far := by
    have retained : p.val.val ∈ q1217HalfNoneRetained sel := (Finset.mem_filter.mp p.val.property).1
    have secondReached := (Finset.mem_filter.mp p.property).2
    let firstReached := q1217_half_supported_line_reaches_band R sel p.val.val retained _ (actual p.val).2.2.2
    let firstNative := embed ⟨first p.val, firstReached⟩
    let secondNative := embed ⟨second p.val, secondReached⟩
    obtain ⟨different, firstNonempty, secondNonempty, intact, _distance, edge, originalPair, nativePair⟩ :=
      q1217_actual_reached_support_pair_geometry N lowest R empty ordered sel candidate p.val.val retained
        (first p.val) (second p.val) (actual p.val).1 (nonempty p.val secondReached)
        (Ne.symm (actual p.val).2.1) (actual p.val).2.2.1 (actual p.val).2.2.2 secondReached D
    refine ⟨edge, originalPair, ?_⟩
    by_cases close : dist (nativeD.x firstNative.val) (nativeD.x secondNative.val) ≤ nativeD.epsOneMinusUpsilon
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstNative, secondNative,
        different, firstNonempty, secondNonempty, intact, nativePair, close⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [nativePair]
      exact lt_of_not_ge close
  choose assigned ends covered using witnesses
  have charges := q1217_endpoint_pair_charge_count
    (fun p : {p // p ∈ reached} => first p.val) (injective.comp Subtype.val_injective)
    (fun edge : q1217ActualFreeEffectiveEdge N lowest A candidate =>
      initialLinkReplacementBottomEndpoints N lowest candidate edge.val)
    assigned (near ∪ far) covered (fun p => by rw [ends p]; exact Sym2.mem_mk_left _ _)
  have pairCount : reached.card ≤ 2 * (near.card + far.card) := by
    have bound := charges.trans (Nat.mul_le_mul_left 2 (Finset.card_union_le near far))
    simpa only [Fintype.card_coe] using bound
  have realCount : (reached.card : ℝ) ≤ 2 * ((near.card : ℝ) + far.card) := by
    exact_mod_cast pairCount
  constructor
  · change (q1217HalfNoneRetained sel).card ≤ reached.card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total at count
    omega
  · change (lower.rhoThird : ℝ) / 2 ≤ (reached.card : ℝ) + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total at density
    linarith

private theorem actual_bad_near_far_tally
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally,
    let bad := T.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThreeA sa.1 sa.2 ∧
        ¬ free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T)))
    T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (lower.rhoThird : ℝ) / 2 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) + 16 * (bad : ℝ) +
          2 * far.card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total ∧
      gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ (far.card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary) ≤
          Real.rpow D.eps (upsilon d / 64 * (lower.rhoThird : ℝ) -
            upsilon d / 16 * (nextAvoidance : ℝ) - upsilon d / 8 * (total : ℝ) -
              (d : ℝ) * (T.fourCount : ℝ) - upsilon d / 2 * (bad : ℝ)) := by
  intro lowest Y A closed free far nextAvoidance total nativeD
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
  let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
  let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
  obtain ⟨T, start, fourBudget, nearCount⟩ := q1217_actual_half_none_near_bad33A_count
    N lowest regular noTwo full R empty ordered sel forestUpper candidate D presentations contact
  let bad := T.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThreeA sa.1 sa.2 ∧
        ¬ free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T)))
  have density := (mixed_near_far_charge_density M N gain member trace chosenLayers budget R empty cap ordered
    sel lower absent five candidate D).2
  have realNear : ((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) ≤
      8 * ((T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) + (bad : ℝ)) := by
    exact_mod_cast nearCount
  have count : (lower.rhoThird : ℝ) / 2 ≤
      16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) + 16 * (bad : ℝ) +
        2 * far.card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card +
          2 * nextAvoidance + 4 * total := by
    change (lower.rhoThird : ℝ) / 2 ≤
      2 * (((q1217ActualSupportedNearEdges N lowest A closed candidate entry D).card : ℝ) + far.card) +
        (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card + 2 * nextAvoidance + 4 * total at density
    linarith
  have payment : gain.factor d D.eps *
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ (far.card + (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card) := by
    have oldPayment := q1217_actual_free_effective_far_payment N lowest A closed candidate D small boundary
    have unaryPayment := q1217_initialGain_unary_payment M N gain trace lowest empty ordered sel d D.eps_pos small
    calc
      _ ≤ gain.factor d D.eps * initialLinkFarFactor d D.eps ^ far.card :=
        mul_le_mul_of_nonneg_left oldPayment (gain.factor_pos d D.eps_pos).le
      _ ≤ initialLinkFarFactor d D.eps ^ (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card *
          initialLinkFarFactor d D.eps ^ far.card :=
        mul_le_mul_of_nonneg_right unaryPayment (pow_nonneg (initialLinkFarFactor_pos D.eps_pos).le _)
      _ = _ := by rw [pow_add]; ring
  let cutting := proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount
  let unary := (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card
  have scaled := mul_le_mul_of_nonneg_left count
    (show 0 ≤ upsilon d / 32 from div_nonneg (upsilon_pos d).le (by norm_num))
  have farNonnegative : 0 ≤ upsilon d * (far.card : ℝ) := mul_nonneg (upsilon_pos d).le (Nat.cast_nonneg _)
  have unaryNonnegative : 0 ≤ upsilon d * (unary : ℝ) := mul_nonneg (upsilon_pos d).le (Nat.cast_nonneg _)
  have exponent : upsilon d / 64 * (lower.rhoThird : ℝ) -
      upsilon d / 16 * (nextAvoidance : ℝ) - upsilon d / 8 * (total : ℝ) -
        (d : ℝ) * (T.fourCount : ℝ) - upsilon d / 2 * (bad : ℝ) ≤ cutting + upsilon d * ((far.card + unary : ℕ) : ℝ) := by
    dsimp only [cutting, proposition1217Gain]
    rw [Nat.cast_add]
    change 0 ≤ upsilon d * ((q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card : ℝ) at unaryNonnegative
    dsimp only [unary]
    nlinarith
  have power : initialLinkFarFactor d D.eps ^ (far.card + unary) =
      Real.rpow D.eps (upsilon d * ((far.card + unary : ℕ) : ℝ)) := by
    change (Real.rpow D.eps (upsilon d)) ^ (far.card + unary) = _
    exact (Real.rpow_mul_natCast D.eps_pos.le _ _).symm
  refine ⟨T, start, fourBudget, count, payment, ?_⟩
  calc
    _ ≤ Real.rpow D.eps cutting * initialLinkFarFactor d D.eps ^ (far.card + unary) :=
      mul_le_mul_of_nonneg_left payment (Real.rpow_nonneg D.eps_pos.le _)
    _ = Real.rpow D.eps (cutting + upsilon d * ((far.card + unary : ℕ) : ℝ)) := by
      rw [power]
      exact (Real.rpow_add D.eps_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge D.eps_pos small exponent

private theorem initialGain_q1213_actual_prefix_original_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

private theorem final_coefficient {cFour cEight : ℝ} (fourOne : 1 ≤ cFour)
    (order : cFour ≤ cEight) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := fourPositive.trans_le order
  have eightOne : 1 ≤ cEight := fourOne.trans order
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have square : cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ 100 ≤ (cEight ^ 100) ^ 100 := le_self_pow₀ nineOne (by norm_num)
  have last : (cEight ^ 100) ^ 100 ≤ ((cEight ^ 100) ^ 100) ^ 100 := le_self_pow₀ tenOne (by norm_num)
  have product : cFour * cEight ≤ ((cEight ^ 100) ^ 100) ^ 100 := by
    have weighted := mul_le_mul_of_nonneg_right order eightPositive.le
    nlinarith [square.trans (next.trans last)]
  have inverse := inv_anti₀ (mul_pos fourPositive eightPositive) product
  simpa only [mul_inv_rev, mul_comm] using inverse

theorem q1217_initialGain_actual_half_none_original_bad_factor_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention)
    (cTwo cThree cFour : ℝ) (threePower : cThree = cTwo ^ 100)
    (fourPower : cFour = cThree ^ 100) (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally,
    let bad := T.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThreeA sa.1 sa.2 ∧
        ¬ free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T)))
    T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary) ≤
          Real.rpow D.eps (cFour⁻¹ * (lower.rhoThird : ℝ) - upsilon d / 2 * (bad : ℝ)) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary) ≤
          Real.rpow D.eps ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) -
            upsilon d / 2 * (bad : ℝ)) := by
  intro lowest Y A closed free nativeD
  obtain ⟨T, start, fourBudget, _counts, _payment, unabsorbed⟩ :=
    actual_bad_near_far_tally M N gain member trace chosenLayers budget
      R empty cap ordered sel lower absent five candidate regular noTwo full forestUpper
      D small presentations contact boundary
  let bad := T.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThreeA sa.1 sa.2 ∧
        ¬ free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T)))
  have components := q1213_initialGain_actual_half_none_four_budget M N gain member trace chosenLayers budget
    R empty cap ordered zeroClosed positive zero sel lower absent (by linarith)
      reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  have numeric : (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by linarith
  have sourceReduction := initialGain_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six sourceReduction L nativeCap thin
  have scaledLoss := mul_le_mul_of_nonneg_left loss
    (show 0 ≤ upsilon d / 32 from div_nonneg (upsilon_pos d).le (by norm_num))
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have scaledCoefficient := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  have absorbed : cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 64 * (lower.rhoThird : ℝ) -
        upsilon d / 16 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) -
          upsilon d / 8 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) -
            (d : ℝ) * (T.fourCount : ℝ) := by nlinarith
  have penalized := sub_le_sub_right absorbed (upsilon d / 2 * (bad : ℝ))
  have factor := unabsorbed.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small penalized)
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have density : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) := by
    have scalePositive : 0 < 4 * K.cSeven ^ q1213BoundaryIndex sel.boundary *
        K.cSix ^ sel.thinIndex * K.cFive ^ lower.exponent := by
      have sevenPositive := zero_lt_one.trans_le K.one_le_cSeven
      have sixPositive := zero_lt_one.trans_le K.one_le_cSix
      have fivePositive := zero_lt_one.trans_le K.one_le_cFive
      positivity
    have eightPositive : 0 < cEight := scalePositive.trans_le selectedScale
    have originalDensity := q1213_half_original_density lower (by linarith)
    rw [q1213_actual_prefix_original_rho M N trace
      (fun layer => member.2.2.2.2.2.1.1 layer)] at originalDensity
    have enlarged := originalDensity.trans
      (mul_le_mul_of_nonneg_right selectedScale (Nat.cast_nonneg lower.rhoThird))
    calc
      _ ≤ cEight⁻¹ * (cEight * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ twoOne)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have finalCoefficient := final_coefficient fourOne (fourFive.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right finalCoefficient (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have exponent : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  exact ⟨T, start, fourBudget, numeric, factor,
    factor.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small (sub_le_sub_right exponent (upsilon d / 2 * (bad : ℝ))))⟩


end
end Boltzmann.HardSphere
