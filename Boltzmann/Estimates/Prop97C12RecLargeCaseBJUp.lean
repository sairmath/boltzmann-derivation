module

public import Boltzmann.Estimates.Prop97C12RecLargeOwnerInterval
public import Boltzmann.Estimates.Prop97ActualSelectedLayerRootPaidCompletion
public import Boltzmann.Estimates.Prop97C12RecLargeBandComplement
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses

/-!
# The `J_up` replacement of Case B (cc, P12.11 / P12.5)

Locked arXiv:2408.07818v3, proofs of Proposition 12.5 (printed pp. 132-135,
Choices 1 and 3 on the densest layer, then "cut `M_{>ℓ'}` ... using UP" and
"`M_{<ℓ'} ∪ (M_{ℓ'} \ Q)` ... using DOWN") and Proposition 12.11 (printed
pp. 140-142).

On the recollision-large prefix the layers strictly above `ℓ1` are completed
thin forests.  A family of disjoint primitive strongly degenerate pairs in
those layers, uniform on a segment-constant support, gets the published
completed Choice13 run on its densest layer (`c12_owner_family_choice13_gain_of_owned_completed`);
the run is completed by the UP/DOWN complement
(`q97_actual_uniform_choice13_completion`), whose strict-upper components are
paid by the upper-only ascent (`c12_recLarge_above_thin_component_budget`):

`θ/L · |J_up| - d (2|H| + 3σ + 2(Γ+1) U) ≤ υ/2 · #good - d (#{4} + #ee)`,

with `θ = υ²/(8(υ(Γ+1)+d))` and `U` the original rank strictly above `ℓ1`
read on the prefix.  Every component of the complete tally is classified.

Nonclaims: no Word, leaf or final payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

/-- **The `J_up` completion, with no `{33B}` piece.** -/
theorem c12_recLarge_jUp_completion_noB
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
        layer cluster ≤ (parameters.recollisionCap : ℤ))
    (one : AtomLayer source.molecule.data.layers.bounds) (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L
      parameters.recollisionCap K indices)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (nonempty : family.Nonempty)
    (above : ∀ pr ∈ family, one.val < (N.data.layers.atomLayer pr.1).val)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (gain : InitialGainSet N.data) :
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let Gamma := parameters.recollisionCap
    let upperR : ℕ := ∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0
    support = ∅ ∨ ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      (∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB) ∧
      upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
          (family.card : ℝ) -
        (d : ℝ) * (2 * (source.molecule.data.layers.rootLineNumber : ℝ) +
          3 * (trace.stepCount : ℝ) + 2 * ((Gamma : ℝ) + 1) * (upperR : ℝ)) ≤
        upsilon d / 2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) -
          (d : ℝ) * ((T.fourCount : ℝ) +
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ)) := by
  classical
  intro ctx Gamma upperR
  let chosen : Finset (AtomLayer source.molecule.data.layers.bounds) :=
    (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).filter
      (fun layer => one.val < layer.val)
  obtain ⟨pr, prMember⟩ := nonempty
  have chosenNonempty : chosen.Nonempty :=
    ⟨AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1), by
      simp only [chosen, Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
      exact above pr prMember⟩
  have owned : ∀ pr ∈ family,
      AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1) ∈ chosen := by
    intro pr member
    simp only [chosen, Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
    exact above pr member
  have chosenCaps : ∀ layer ∈ chosen, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
        layer cluster ≤ (parameters.recollisionCap : ℤ) :=
    fun layer _ cluster => caps layer cluster
  have produced := c12_owner_family_choice13_gain_of_owned_completed (parameters := parameters)
    source.molecule N trace forests chosen chosenNonempty chosenCaps actual.completed
    actual.full noTwo D support constant family owned evidence apart L lowest highest
  rcases produced with blank | ⟨layer, result, _density, _programOne, _programThree, _sameEnd,
    _chosenStart, _chosenEnd, _chosenProgram, paid⟩
  · exact Or.inl blank
  refine Or.inr ?_
  obtain ⟨suffix, T, _chosenRemaining, _suffixStart, start, _steps, four, suffixBudget,
      _suffixShapes, classified, good, noB⟩ :=
    q97_actual_uniform_choice13_completion_noB N actual.full noTwo parameters.recollisionCap layer
      D support (family.filter (fun pr => N.data.layers.atomLayer pr.1 = layer)) result gain
  -- The strict upper region of `layer` is the thin region above its top thin layer.
  have upperThin : (Finset.univ.filter
      (fun a : N.data.incidence.Atom => layer.1 < (N.data.layers.atomLayer a).1)) =
      (actualGlobalThinRefinement N.data N.wellFormed indices).atomsThinIoi
        ⟨layer, parameters.recollisionCap + 1⟩ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (actualGlobalThinRefinement N.data N.wellFormed indices).mem_atomsThinIoi]
    have survives : a ∉ (actualGlobalThinRefinement N.data N.wellFormed indices).deleted := by
      rw [actual.empty]
      exact Finset.notMem_empty a
    have capA : (actualGlobalThinRefinement N.data N.wellFormed indices).index a ≤
        parameters.recollisionCap + 1 := actual.cap a
    have layerOf : ((actualGlobalThinRefinement N.data N.wellFormed indices).thinLayer a).layer =
        N.data.layers.atomLayer a := rfl
    have indexOf : ((actualGlobalThinRefinement N.data N.wellFormed indices).thinLayer a).index =
        (actualGlobalThinRefinement N.data N.wellFormed indices).index a := rfl
    constructor
    · intro high
      refine ⟨survives, Or.inl ?_⟩
      rw [layerOf]
      exact high
    · rintro ⟨_, strict | ⟨_, index⟩⟩
      · rw [layerOf] at strict
        exact strict
      · have reduced : parameters.recollisionCap + 1 <
            (actualGlobalThinRefinement N.data N.wellFormed indices).index a := by
          rw [← indexOf]
          exact index
        omega
  have upperBudget := c12_recLarge_above_thin_component_budget (parameters := parameters)
    source.molecule N clauseB forests trace one L K indices actual
    ⟨layer, parameters.recollisionCap + 1⟩
  dsimp only at upperBudget
  rw [← upperThin] at upperBudget
  have wholeBudget := q97_actual_prefix_component_empty_budget_of_source_clauses source clauseB
    lifespans trace
  have fullComponents : (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆
        Finset.univ \ (result.selected.image
          (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    have subset := Finset.card_le_card (Finset.filter_subset (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆
        Finset.univ \ (result.selected.image
          (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer))).biUnion id) Finset.univ)
    simpa only [Finset.card_univ, N.data.incidence.def128_card_bondComponent] using subset
  have suffixCost : suffix.fourCount + GoodnessContext.emptyEndCount N.data.incidence ≤
      2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
        2 * ((parameters.recollisionCap + 1) * upperR) := by
    have combined := suffixBudget.trans (Nat.add_le_add upperBudget fullComponents)
    dsimp only [upperR]
    omega
  refine ⟨T, start, classified, noB, ?_⟩
  let chosenRun := actualNativePrimitivePortChoice13Run result
  have goodReal : (ctx.goodCount (chosenRun.steps.map
      (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) : ℝ) ≤
      ctx.goodCount (q1217TallyComponents T) := by exact_mod_cast good
  have costReal : (suffix.fourCount : ℝ) + (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
      2 * (source.molecule.data.layers.rootLineNumber : ℝ) + 3 * (trace.stepCount : ℝ) +
        2 * ((Gamma : ℝ) + 1) * (upperR : ℝ) := by
    have cast : ((suffix.fourCount + GoodnessContext.emptyEndCount N.data.incidence : ℕ) : ℝ) ≤
        ((2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
          2 * ((parameters.recollisionCap + 1) * upperR) : ℕ) : ℝ) := by exact_mod_cast suffixCost
    push_cast at cast
    linarith only [cast]
  have fourReal : (T.fourCount : ℝ) = (chosenRun.fourCount : ℝ) + (suffix.fourCount : ℝ) := by
    exact_mod_cast four
  have dNonnegative : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have weightedGood := mul_le_mul_of_nonneg_left goodReal
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have weightedCost := mul_le_mul_of_nonneg_left costReal dNonnegative
  have familyPaid := paid
  simp only [proposition1217Gain] at familyPaid
  rw [fourReal]
  nlinarith only [familyPaid, weightedGood, weightedCost]

/-- **The `J_up` completion.** -/
theorem c12_recLarge_jUp_completion
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
        layer cluster ≤ (parameters.recollisionCap : ℤ))
    (one : AtomLayer source.molecule.data.layers.bounds) (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L
      parameters.recollisionCap K indices)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (nonempty : family.Nonempty)
    (above : ∀ pr ∈ family, one.val < (N.data.layers.atomLayer pr.1).val)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (gain : InitialGainSet N.data) :
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let Gamma := parameters.recollisionCap
    let upperR : ℕ := ∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0
    support = ∅ ∨ ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
          (family.card : ℝ) -
        (d : ℝ) * (2 * (source.molecule.data.layers.rootLineNumber : ℝ) +
          3 * (trace.stepCount : ℝ) + 2 * ((Gamma : ℝ) + 1) * (upperR : ℝ)) ≤
        upsilon d / 2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) -
          (d : ℝ) * ((T.fourCount : ℝ) +
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ)) := by
  intro ctx Gamma upperR
  rcases c12_recLarge_jUp_completion_noB (parameters := parameters) source N trace clauseB forests
      lifespans caps one L K indices actual lowest highest noTwo D support constant family nonempty
      above evidence apart gain with blank | ⟨T, start, classified, _noB, bound⟩
  · exact Or.inl blank
  · exact Or.inr ⟨T, start, classified, bound⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
