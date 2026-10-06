module

public import Boltzmann.Estimates.Section92TruncationMemberFacts
public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeCore
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalRepresentative
public import Boltzmann.Estimates.Section15QuantitativeCountFiber
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface

/-!
# Section 15: the per-leaf source facts of `M°` and of `M°^{+chosen}`

Locked source: arXiv:2408.07818v3, Definition 3.20(1a)–(1c) and (4) (printed
pages 31–32), equation (7.1), and the proof of Proposition 6.3 on printed
page 178 (removal of the isolated empty top roots `J(M)`, artificial roots).

The per-leaf (9.81) engine of Section 9.2 reads from its source only
`Section92TruncationMemberFacts.PerLeafSourceFacts`. For a truncation
representative `M` this is `PerLeafSourceFacts.of_truncation`. Here the same
facts are supplied for the two derived sources of page 178: the removal `M°`
and the artificial-root carrier `M°^{+chosen}` (same incidence, the chosen
non-root lines through the top made roots).

The proof of `of_truncation` reads the top clause of Definition 3.20(4) only
through its C-atoms, `|p(Mℓ)| ≤ 3Λℓ` and `ρ(Mℓ) ≤ 2Γ`, never through the strict
trigger (3.7), which can fail for `M°`. It is therefore re-derived from the
trigger-free core clauses `TruncationCoreClauses` of tree file 12
(`perLeafSourceFacts_of_core`). The core clauses survive the removal
(`removal_truncationCoreClauses`) and the artificial roots
(`artificial_truncationCoreClauses`: below the top the layer cuts are
isomorphic, at the top the occurring lines, atoms and rank are unchanged).

## What is proved

* `perLeafSourceFacts_of_core`, `artificial_truncationCoreClauses`;
* `perLeafSourceFacts_removal`, `perLeafSourceFacts_artificialRoot`;
* `one_le_definition71Rho_removal_of_large` (the top rank is unchanged by the
  removal and is counted in (7.1)), `one_le_definition71Rho_artificialRoot`
  (`κ(M°^{+chosen}) = κ + (2 − κ) ≥ 2`);
* the `|log ε|` bounds on the line and atom counts of both sources;
* `NoTwoOvSegments` and the highest layer of both sources;
* `truncationLowerRho_add_truncationTopKappa_le`: `ρ' + κ ≤ ρ` for every source.

Nonclaims: no integral, rate or Section 9.2 estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateFacts

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
open Boltzmann.Estimates.Section92TruncationMemberFacts

noncomputable section

/-! ## The per-leaf facts from the trigger-free core clauses -/

/-- **The per-leaf facts from the core clauses**, when `1 ≤ A_ℓ` and `2 ≤ Λ_ℓ`: the
proof of `PerLeafSourceFacts.of_truncation`, which reads the top clause only through
its C-atoms, `|p(Mℓ)| ≤ 3Λℓ` and `ρ(Mℓ) ≤ 2Γ`. -/
theorem perLeafSourceFacts_of_core {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (positive : 1 ≤ parameters.particleCap parameters.ell)
    (two : 2 ≤ parameters.clusterCap parameters.ell)
    (core : TruncationCoreClauses parameters source) :
    PerLeafSourceFacts parameters source := by
  let data := source.molecule.data
  let wf := source.molecule.wellFormed
  have topOf : ∀ layer : AtomLayer data.layers.bounds, ¬ layer.1 < parameters.ell →
      layer.1 = parameters.ell ∧ layer = data.layers.bounds.top := by
    intro layer notBelow
    have upper := AtomLayer.le_upper layer
    have highest := core.highest
    have value : layer.1 = parameters.ell := by
      change layer.1 ≤ source.molecule.data.layers.bounds.ellHi at upper
      omega
    exact ⟨value, Subtype.ext (show layer.1 = data.layers.bounds.ellHi by
      change layer.1 = source.molecule.data.layers.bounds.ellHi
      omega)⟩
  have topLines : (data.layers.linesOccurringAt data.layers.bounds.top).card ≤
      3 * parameters.clusterCap parameters.ell := core.top.occurring
  have forest : ∀ layer : AtomLayer data.layers.bounds,
      data.ExactLayerClusterGraphIsForest wf layer := by
    intro layer
    by_cases below : layer.1 < parameters.ell
    · exact core.lowerForests layer below
    · rw [(topOf layer below).2]
      exact MoleculeData.exactLayerClusterGraphIsForest_of_onlyC data wf _ core.top.onlyC
  refine ⟨core.lowest, core.highest, ⟨forest, core.initialForest⟩, fun layer => ?_, ?_⟩
  · by_cases below : layer.1 < parameters.ell
    · exact wide_clauseA_of_clauseA parameters source.molecule.data source.molecule.wellFormed
        layer (core.lowerA layer below)
    · obtain ⟨value, top⟩ := topOf layer below
      subst top
      change (data.layers.linesCrossingAt data.layers.bounds.top).card ≤
          parameters.particleCap data.layers.bounds.top.1 +
            3 * parameters.clusterCap data.layers.bounds.top.1 ∧
        (∀ component : data.ExactLayerComponent data.layers.bounds.top,
          data.exactLayerComponentClusterNumber data.layers.bounds.top component <
            3 * parameters.clusterCap data.layers.bounds.top.1 + 1) ∧
        ∀ cluster : data.ExactLayerCluster data.layers.bounds.top,
          data.exactLayerClusterParticleNumber data.layers.bounds.top cluster ≤
              3 * parameters.clusterCap data.layers.bounds.top.1 + 1 ∧
            data.exactLayerClusterRecollisionNumber wf data.layers.bounds.top cluster ≤
              ((2 * parameters.recollisionCap : ℕ) : ℤ)
      rw [value]
      refine ⟨?_, fun component => ?_, fun cluster => ⟨?_, ?_⟩⟩
      · have subset := Finset.card_le_card
          (data.layers.linesCrossingAt_subset_linesOccurringAt data.layers.bounds.top)
        omega
      · have := exactLayerComponentClusterNumber_le_card_linesOccurringAt data
          data.layers.bounds.top component
        omega
      · have := exactLayerClusterParticleNumber_le_card_linesOccurringAt data
          data.layers.bounds.top cluster
        omega
      · exact (Section15QuantitativeTreeArtificialRoot.exactLayerClusterRecollisionNumber_le data
          wf data.layers.bounds.top cluster).trans core.top.recollision
  · refine atomCount_le_exactFAtomBound_of_layers parameters source.molecule core.lowest
      core.highest fun layer => ?_
    by_cases below : layer.1 < parameters.ell
    · exact card_atomsAt_le_of_bounded source.molecule layer
        (exactLayerCarrierBounded_of_clauseA parameters data wf layer (core.lowerA layer below))
        (core.lowerB layer below) (core.lowerForests layer below)
    · obtain ⟨value, top⟩ := topOf layer below
      have raw := data.section15ExactLayer_atom_count_le_lines_add_rank wf
        data.layers.bounds.top
      have rank := core.top.recollision
      have numeric := top_atom_bound_le (g := parameters.recollisionCap) positive two
      rw [value, top]
      have cast : ((data.layers.atomsAt data.layers.bounds.top).card : ℤ) ≤
          ((3 * parameters.clusterCap parameters.ell +
            2 * parameters.recollisionCap : ℕ) : ℤ) := by
        push_cast at raw rank ⊢
        have lines : ((data.layers.linesOccurringAt data.layers.bounds.top).card : ℤ) ≤
            3 * (parameters.clusterCap parameters.ell : ℤ) := by exact_mod_cast topLines
        linarith
      exact (Int.ofNat_le.mp cast).trans numeric

/-- The core clauses of a truncation representative. -/
theorem truncationCoreClauses_of_truncation {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative parameters) :
    TruncationCoreClauses parameters source :=
  truncationCoreClauses_of_count
    ((exactIsFTruncationErrorRepresentative_iff parameters source).mp truncation).1

/-- The count clauses of a truncation representative. -/
theorem truncationCountClauses_of_truncation {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative parameters) :
    TruncationCountClauses parameters source :=
  ((exactIsFTruncationErrorRepresentative_iff parameters source).mp truncation).1

/-! ## The core clauses of the artificial-root carrier -/

/-- **The core clauses of `N^{+chosen}`**, from those of `N`, for non-root chosen lines
through atoms of the top layer: below the top the layer cuts are isomorphic and the
crossing lines are the same; at the top the occurring lines, the atoms and the rank are
the same, and an induced empty top line of `N^{+chosen}` is an induced empty top line of
`N`, hence a root of `N`, hence a root of `N^{+chosen}`. -/
theorem artificial_truncationCoreClauses {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} {chosen : Finset source.molecule.data.incidence.Line}
    (chosenTop : ChosenTopLines source chosen) (core : TruncationCoreClauses parameters source) :
    TruncationCoreClauses parameters (artificialRoot source chosen) := by
  have notTopOf {layer : AtomLayer source.molecule.data.layers.bounds}
      (below : layer.1 < parameters.ell) : layer ≠ source.molecule.data.layers.bounds.top :=
    Section15QuantitativeTreeRemoval.ne_top_of_lt source core.highest below
  refine ⟨core.lowest, core.highest, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro line
    change (if line ∈ chosen then FinishLayer.rootSentinel
      else source.molecule.data.layers.finishLayer line).Contains _
    split_ifs
    · trivial
    · exact core.lifespans line
  · intro layer below
    exact Section15QuantitativeTreeRemoval.clauseA_of_layerCutIso parameters
      (artificialRoot source chosen).molecule source.molecule layer layer rfl
      (artificialLayerCutIso chosenTop layer (notTopOf below))
      (by rw [artificial_linesCrossingAt chosenTop (notTopOf below)]) (core.lowerA layer below)
  · intro layer below
    exact artificial_clauseB_of_ne_top chosenTop (notTopOf below) (core.lowerB layer below)
  · intro layer below
    exact Section15QuantitativeTreeRemoval.clusterGraphIsForest_of_layerCutIso
      (artificialRoot source chosen).molecule source.molecule layer layer
      (artificialLayerCutIso chosenTop layer (notTopOf below)) (core.lowerForests layer below)
  · exact (artificial_bottomInitialLinkGraphIsForest_iff chosenTop core.lowest).mpr
      core.initialForest
  · refine ⟨⟨core.top.connected.1, fun line empty => ?_⟩, core.top.onlyC, ?_, core.top.recollision⟩
    · rw [MoleculeData.isInducedEmptyLineAt_iff, artificial_linesOccurringAt chosenTop] at empty
      exact (artificial_isRootLine_iff source chosen line).mpr
        (Or.inl (core.top.connected.2 line
          ((MoleculeData.isInducedEmptyLineAt_iff _ _ _).mpr empty)))
    · rw [artificial_linesOccurringAt chosenTop]
      exact core.top.occurring

/-! ## Deliverables 1 and 2: the per-leaf facts -/

/-- **Deliverable 1: the per-leaf facts of the removal `M°`** of a truncation
representative at the chain's parameters. -/
theorem perLeafSourceFacts_removal (p : Proposition325Parameters)
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n) (ell : PositiveCumulantLayerIndex p.L)
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell)) :
    PerLeafSourceFacts (p.fParameters ell) (removal source) :=
  perLeafSourceFacts_of_core (p.A_positive ell.1 (Finset.mem_Icc.mp ell.2).2)
    (two ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2)
    (removal_truncationCoreClauses source _ (truncationCoreClauses_of_truncation truncation))

/-- **Deliverable 2: the per-leaf facts of the artificial-root carrier `M°^{+chosen}`**,
for non-root chosen lines of `M°` through atoms of its top layer (the fields `nonRoot`
and `meetsTop` of `ArtificialSelection (removal source)`). -/
theorem perLeafSourceFacts_artificialRoot (p : Proposition325Parameters)
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n) (ell : PositiveCumulantLayerIndex p.L)
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell))
    (chosen : Finset (removal source).molecule.data.incidence.Line)
    (nonRoot : ∀ line ∈ chosen, ¬ (removal source).molecule.data.layers.IsRootLine line)
    (meets : ∀ line ∈ chosen, (removal source).molecule.data.incidence.LineIntersectsAtomSet
      ((removal source).molecule.data.layers.atomsAt
        (removal source).molecule.data.layers.bounds.top) line) :
    PerLeafSourceFacts (p.fParameters ell) (artificialRoot (removal source) chosen) :=
  perLeafSourceFacts_of_core (p.A_positive ell.1 (Finset.mem_Icc.mp ell.2).2)
    (two ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2)
    (artificial_truncationCoreClauses (fun line member => ⟨nonRoot line member, meets line member⟩)
      (removal_truncationCoreClauses source _ (truncationCoreClauses_of_truncation truncation)))

/-- Deliverable 2 for a page-178 selection on `M°`. -/
theorem perLeafSourceFacts_artificialRoot_of_selection (p : Proposition325Parameters)
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n) (ell : PositiveCumulantLayerIndex p.L)
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell))
    (selection : ArtificialSelection (removal source)) :
    PerLeafSourceFacts (p.fParameters ell) (artificialRoot (removal source) selection.lines) :=
  perLeafSourceFacts_artificialRoot p two ell truncation selection.lines selection.nonRoot
    selection.meetsTop

/-! ## Deliverable 7: `ρ' + κ ≤ ρ` -/

/-- **Deliverable 7: `ρ' + κ ≤ ρ`** for every decorated source: (7.1) splits as
`ρ' + s_ℓ + R_ℓ`, and the `κ` top-meeting roots are among the `s_ℓ = |r(M)|` top
crossings. -/
theorem truncationLowerRho_add_truncationTopKappa_le (src : InitialGainMolecule) :
    truncationLowerRho src + truncationTopKappa src ≤ src.definition71Rho := by
  have split := definition71Rho_eq_truncationLowerRho src
  have kappa : truncationTopKappa src ≤
      src.molecule.layerCrossingNumber src.molecule.data.layers.bounds.top := by
    unfold truncationTopKappa LabeledMolecule.layerCrossingNumber
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
    convert Finset.card_filter_le _ _
  omega

/-! ## Deliverables 3 and 4: `1 ≤ ρ` -/

/-- **Deliverable 3**: in the branch `ρ(Mℓ) > Γ` the removal has `1 ≤ ρ(M°)`: the top
rank is unchanged by the removal and is a summand of (7.1). -/
theorem one_le_definition71Rho_removal_of_large {Gamma : ℕ} {source : InitialGainMolecule}
    (large : Section15QuantitativeTree.TopRecollisionLarge Gamma source) :
    1 ≤ (removal source).definition71Rho := by
  have split := definition71Rho_eq_truncationLowerRho (removal source)
  have rank : (removal source).molecule.layerRecollisionNumber
        (removal source).molecule.data.layers.bounds.top =
      source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top :=
    removal_layerRecollisionNumber source source.molecule.data.layers.bounds.top
  have positive : 0 < source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top := by
    have nonneg : (0 : ℤ) ≤ (Gamma : ℤ) := Int.natCast_nonneg Gamma
    exact lt_of_le_of_lt nonneg large
  have toNat : 1 ≤ (source.molecule.layerRecollisionNumber
      source.molecule.data.layers.bounds.top).toNat := by
    omega
  rw [rank] at split
  omega

/-- **Deliverable 4**: with `|chosen| = 2 − κ(M°)` non-root chosen lines through the top,
`1 ≤ ρ(M°^{+chosen})`: `κ(M°^{+chosen}) = κ + (2 − κ) ≥ 2` and `κ ≤ ρ`. -/
theorem one_le_definition71Rho_artificialRoot {source : InitialGainMolecule}
    (chosen : Finset (removal source).molecule.data.incidence.Line)
    (nonRoot : ∀ line ∈ chosen, ¬ (removal source).molecule.data.layers.IsRootLine line)
    (meets : ∀ line ∈ chosen, (removal source).molecule.data.incidence.LineIntersectsAtomSet
      ((removal source).molecule.data.layers.atomsAt
        (removal source).molecule.data.layers.bounds.top) line)
    (card : chosen.card = 2 - truncationTopKappa (removal source)) :
    1 ≤ (artificialRoot (removal source) chosen).definition71Rho := by
  have kappa := artificial_truncationTopKappa (source := removal source) (chosen := chosen)
    (fun line member => ⟨nonRoot line member, meets line member⟩)
  have bound := truncationLowerRho_add_truncationTopKappa_le
    (artificialRoot (removal source) chosen)
  omega

/-- Deliverable 4 for a page-178 selection on `M°`. -/
theorem one_le_definition71Rho_artificialRoot_of_selection {source : InitialGainMolecule}
    (selection : ArtificialSelection (removal source)) :
    1 ≤ (artificialRoot (removal source) selection.lines).definition71Rho :=
  one_le_definition71Rho_artificialRoot selection.lines selection.nonRoot selection.meetsTop
    selection.card_eq

/-! ## Deliverable 5: logarithmic size bounds -/

/-- The line count of `M°` is at most `|log ε|^{e}`, `e = proposition104SizeExponent + 1`. -/
theorem lineCount_removal_cast_le (p : Proposition325Parameters)
    (dimension : 1 ≤ p.scaleDimension) (small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell)) :
    ((removal source).molecule.data.incidence.lineCount : ℝ) ≤
      |Real.log p.epsilon| ^ (p.proposition104SizeExponent + 1) := by
  have removed := removal_lineCount source
  have bound := (truncationCountClauses_of_truncation truncation).lineCount_le
  have natural : (removal source).molecule.data.incidence.lineCount ≤
      (p.fParameters ell).section15TruncationLineBound := by
    omega
  exact (Nat.cast_le.mpr natural).trans (truncationLineBound_cast_le p dimension ell small)

/-- The atom count of `M°` is at most `|log ε|^{e}`. -/
theorem atomCount_removal_cast_le (p : Proposition325Parameters)
    (dimension : 1 ≤ p.scaleDimension) (small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell)) :
    ((removal source).molecule.data.incidence.atomCount : ℝ) ≤
      |Real.log p.epsilon| ^ (p.proposition104SizeExponent + 1) := by
  have natural : (removal source).molecule.data.incidence.atomCount ≤
      (p.fParameters ell).section15TruncationAtomBound := by
    rw [removal_atomCount source]
    exact (truncationCountClauses_of_truncation truncation).atomCount_le
  exact (Nat.cast_le.mpr natural).trans (truncationAtomBound_cast_le p dimension ell small)

/-- The line count of `M°^{+chosen}` (the incidence of `M°`) is at most `|log ε|^{e}`. -/
theorem lineCount_artificialRoot_cast_le (p : Proposition325Parameters)
    (dimension : 1 ≤ p.scaleDimension) (small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell))
    (chosen : Finset (removal source).molecule.data.incidence.Line) :
    ((artificialRoot (removal source) chosen).molecule.data.incidence.lineCount : ℝ) ≤
      |Real.log p.epsilon| ^ (p.proposition104SizeExponent + 1) :=
  lineCount_removal_cast_le p dimension small ell truncation

/-- The atom count of `M°^{+chosen}` (the incidence of `M°`) is at most `|log ε|^{e}`. -/
theorem atomCount_artificialRoot_cast_le (p : Proposition325Parameters)
    (dimension : 1 ≤ p.scaleDimension) (small : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell))
    (chosen : Finset (removal source).molecule.data.incidence.Line) :
    ((artificialRoot (removal source) chosen).molecule.data.incidence.atomCount : ℝ) ≤
      |Real.log p.epsilon| ^ (p.proposition104SizeExponent + 1) :=
  atomCount_removal_cast_le p dimension small ell truncation

/-! ## Deliverable 6: `NoTwoOvSegments` and the highest layer -/

/-- `M°` inherits `NoTwoOvSegments` from `M`. -/
theorem noTwoOvSegments_removal {source : InitialGainMolecule}
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (removal source).molecule.data.incidence.NoTwoOvSegments :=
  removal_noTwoOvSegments source noTwo

/-- `M°^{+chosen}` has the incidence of `M°`, hence `NoTwoOvSegments`. -/
theorem noTwoOvSegments_artificialRoot {source : InitialGainMolecule}
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (chosen : Finset (removal source).molecule.data.incidence.Line) :
    (artificialRoot (removal source) chosen).molecule.data.incidence.NoTwoOvSegments :=
  removal_noTwoOvSegments source noTwo

/-- The highest layer of `M°` is `ℓ`. -/
theorem ellHi_removal (p : Proposition325Parameters) (ell : PositiveCumulantLayerIndex p.L)
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell)) :
    (removal source).molecule.data.layers.bounds.ellHi = ell.1 :=
  (truncationCountClauses_of_truncation truncation).highest

/-- The highest layer of `M°^{+chosen}` is `ℓ`. -/
theorem ellHi_artificialRoot (p : Proposition325Parameters) (ell : PositiveCumulantLayerIndex p.L)
    {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell))
    (chosen : Finset (removal source).molecule.data.incidence.Line) :
    (artificialRoot (removal source) chosen).molecule.data.layers.bounds.ellHi = ell.1 :=
  (truncationCountClauses_of_truncation truncation).highest

end

end Boltzmann.Estimates.Section15SuppliedClassRateFacts
