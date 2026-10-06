module

public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootQualified

/-!
# Section 15 tree, file 12: the core clauses (R5-core, A3-core)

Locked source: arXiv:2408.07818v3, Definition 3.20(1a)–(1d) and (4) (printed
pages 31–32) and the proof of Proposition 6.3 (printed page 178).

* (R5-core) The removal keeps every core clause: the lower clauses, the
  lifespans and the initial-link forest as in R5 of tree file 9, and at the
  top the connectivity, the C-atoms and `ρ(Mℓ)` are unchanged while
  `|p(Mℓ)|` drops by `|J(M)|`.  No trigger is read or produced.
* (A3-core) The qualification of `N^{+j}` for the relaxed caps under the
  core clauses.  The proof of A3 of tree file 10 is repeated with the core
  top clause: (1a) at the top reads `|p(Mℓ)| ≤ 3Λℓ` and `ρ(Mℓ) ≤ 2Γ`, (1b)
  and (1d) read the connectivity, (1c) reads the C-atoms.  The trigger is
  never used.  A3 itself is re-derived from A3-core
  (`artificialRootQualified_of_core`).

Nonclaims: no Proposition 9.7 output is produced or assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

noncomputable section

/-! ## R5-core -/

section Removal

variable (source : InitialGainMolecule)

/-- The core top clause of `M°`, from that of `M`. -/
theorem removal_topCoreClause (parameters : MoleculeData.Definition320Parameters)
    (top : TruncationTopCoreClause parameters source.molecule.data source.molecule.wellFormed) :
    TruncationTopCoreClause parameters (removal source).molecule.data
      (removal source).molecule.wellFormed := by
  have occurring := card_removal_linesOccurringAt_top_add source
  have rank := removal_recollisionNumber_eq source source.molecule.data.layers.bounds.top
  refine ⟨removal_topConnected source top.connected, removal_topOnlyC source top.onlyC, ?_, ?_⟩
  · change ((removal source).molecule.data.layers.linesOccurringAt
      source.molecule.data.layers.bounds.top).card ≤ _
    have bound := top.occurring
    omega
  · change (removal source).molecule.data.incidence.recollisionNumber
      (removal source).molecule.wellFormed.bondOrientation
      ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) ≤ _
    rw [rank]
    exact top.recollision

/-- The core clauses of `M°`, from those of `M`. -/
theorem removal_truncationCoreClauses (parameters : MoleculeData.Definition320Parameters)
    (clauses : TruncationCoreClauses parameters source) :
    TruncationCoreClauses parameters (removal source) where
  lowest := clauses.lowest
  highest := clauses.highest
  lifespans line := clauses.lifespans (removalLineOf source line)
  lowerA layer below := removal_clauseA_of_ne_top source parameters
    (ne_top_of_lt source clauses.highest below) (clauses.lowerA layer below)
  lowerB layer below := removal_clauseB source (ne_top_of_lt source clauses.highest below)
    (clauses.lowerB layer below)
  lowerForests layer below := removal_clusterGraphIsForest_of_ne_top source
    (ne_top_of_lt source clauses.highest below) (clauses.lowerForests layer below)
  initialForest := (removal_bottomInitialLinkGraphIsForest_iff source clauses.lowest).mpr
    clauses.initialForest
  top := removal_topCoreClause source parameters clauses.top

end Removal

/-- Target R5-core. -/
theorem removalCoreClauses : RemovalCoreClauses := by
  intro parameters source clauses
  exact removal_truncationCoreClauses source parameters clauses

/-! ## A3-core: the top clauses of `N^{+S}` -/

section Top

variable {source : InitialGainMolecule} {selection : ArtificialSelection source}
variable (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
  (clauses : TruncationCoreClauses (parameters.fParameters ell) source)
include clauses

/-- (1a) at the top with the relaxed caps, under the core clauses. -/
theorem artificial_topClauseA_core :
    MoleculeData.ExactDefinition320ClauseAAt (artificialParameters parameters ell)
      (artificialRoot source selection.lines).molecule.data
      (artificialRoot source selection.lines).molecule.wellFormed
      (artificialRoot source selection.lines).molecule.data.layers.bounds.top := by
  have topValue : ((artificialRoot source selection.lines).molecule.data.layers.bounds.top).1 =
      ell.1 := clauses.highest
  have occurring : ((artificialRoot source selection.lines).molecule.data.layers.linesOccurringAt
      (artificialRoot source selection.lines).molecule.data.layers.bounds.top).card ≤
      3 * parameters.Lambda ell.1 := by
    rw [artificial_linesOccurringAt (selection.chosenTopLines source)]
    exact clauses.top.occurring
  refine ⟨?_, ?_, ?_⟩
  · rw [topValue, artificialParameters_particleCap_top]
    have subset := Finset.card_le_card
      ((artificialRoot source selection.lines).molecule.data.layers.linesCrossingAt_subset_linesOccurringAt
        (artificialRoot source selection.lines).molecule.data.layers.bounds.top)
    omega
  · intro component
    rw [topValue, artificialParameters_clusterCap_top]
    have bound := exactLayerComponentClusterNumber_le _ _ component
    omega
  · intro cluster
    refine ⟨?_, ?_⟩
    · rw [topValue, artificialParameters_clusterCap_top]
      have bound := exactLayerClusterParticleNumber_le _ _ cluster
      omega
    · rw [artificialParameters_recollisionCap]
      have bound := exactLayerClusterRecollisionNumber_le _
        (artificialRoot source selection.lines).molecule.wellFormed _ cluster
      have top := clauses.top.recollision
      have same : (artificialRoot source selection.lines).molecule.data.incidence.recollisionNumber
          (artificialRoot source selection.lines).molecule.wellFormed.bondOrientation
          ((artificialRoot source selection.lines).molecule.data.layers.atomsAt
            (artificialRoot source selection.lines).molecule.data.layers.bounds.top) =
          source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
            (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) := rfl
      rw [same] at bound
      exact bound.trans top

/-- (1b) at the top, under the core clauses. -/
theorem artificial_topClauseB_core :
    (artificialRoot source selection.lines).molecule.data.Definition320ClauseBAt
      (artificialRoot source selection.lines).molecule.wellFormed
      (artificialRoot source selection.lines).molecule.data.layers.bounds.top := by
  obtain ⟨root, rootMember⟩ := Finset.card_pos.mp
    (lt_trans Nat.zero_lt_one (one_lt_card_meetingRoots selection))
  obtain ⟨rootIsRoot, rootMeets⟩ := (mem_meetingRoots_iff selection root).mp rootMember
  refine ⟨?_, ?_⟩
  · intro line occurs
    by_cases meets : source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line
    · exact Or.inl ⟨root, (mem_crossing_top_iff selection root).mpr rootIsRoot,
        linesConnectedVia_top clauses.top.connected meets rootMeets⟩
    · refine Or.inr ((mem_crossing_top_iff selection line).mpr
        ((artificial_isRootLine_iff source selection.lines line).mpr (Or.inl ?_)))
      apply clauses.top.connected.2 line
      refine ⟨?_, meets⟩
      rw [← artificial_linesOccurringAt (selection.chosenTopLines source)]
      exact occurs
  · intro component
    refine Quotient.inductionOn component ?_
    intro atom
    obtain ⟨rootAtom, rootAtomMember, rootOn⟩ := rootMeets
    refine ⟨root, (mem_crossing_top_iff selection root).mpr rootIsRoot, rootAtom,
      ⟨rootAtomMember, ?_⟩, rootOn⟩
    apply Quotient.sound
    exact sameBondComponentWithin_of_componentNumber_le_one _ _ clauses.top.connected.1 _ _

/-- (1d) at the top, under the core clauses. -/
theorem artificial_topClauseD_core (noIsolated : isoLines source = ∅) :
    (artificialRoot source selection.lines).gain.Definition320ClauseDAt
      (artificialRoot source selection.lines).molecule.wellFormed
      (artificialRoot source selection.lines).molecule.data.layers.bounds.top := by
  have notIsolated (line : source.molecule.data.incidence.Line) :
      ¬ IsIsolatedTopRootLine source line := fun isolated =>
    Finset.notMem_empty line (noIsolated ▸ mem_isoLines isolated)
  -- A top-meeting root of `N^{+S}` is connected via `M_ℓ` to another one.
  have another (line : source.molecule.data.incidence.Line)
      (meets : source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line) :
      (artificialRoot source selection.lines).molecule.data.ConnectedToAnotherCrossingLine
        (artificialRoot source selection.lines).molecule.data.layers.bounds.top line := by
    obtain ⟨other, otherMember, distinct⟩ :=
      Finset.exists_mem_ne (one_lt_card_meetingRoots selection) line
    obtain ⟨otherRoot, otherMeets⟩ := (mem_meetingRoots_iff selection other).mp otherMember
    exact ⟨other, (mem_crossing_top_iff selection other).mpr otherRoot, distinct,
      linesConnectedVia_top clauses.top.connected meets otherMeets⟩
  -- A root avoiding `M_ℓ` is an original empty top root which is not isolated.
  have avoiding (line : source.molecule.data.incidence.Line)
      (root : (artificialRoot source selection.lines).molecule.data.layers.IsRootLine line)
      (avoids : ¬ source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line) :
      (source.molecule.data.layers.startLayer line).1 ≠ source.molecule.data.layers.bounds.ellHi ∨
        source.gain.LineHasInitialSupport source.molecule.wellFormed line := by
    have originalRoot := original_root_of_avoiding root avoids
    have occurs : line ∈ source.molecule.data.layers.linesOccurringAt
        source.molecule.data.layers.bounds.top := by
      apply source.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt
      rw [LayerData.linesCrossingAt_top_eq_rootLines, LayerData.mem_rootLines]
      exact originalRoot
    by_contra neither
    obtain ⟨born, unsupported⟩ := not_or.mp neither
    exact notIsolated line ⟨originalRoot, ⟨occurs, avoids⟩, not_not.mp born, unsupported⟩
  unfold InitialGainSet.Definition320ClauseDAt
  by_cases bottom : (artificialRoot source selection.lines).molecule.data.layers.bounds.top =
      (artificialRoot source selection.lines).molecule.data.layers.bounds.bottom
  · -- `ℓ = 1`: the corrected bottom clause.
    rw [ite_eq_left bottom]
    intro line crossing
    have crossingTop : line ∈ (artificialRoot source selection.lines).molecule.data.layers.linesCrossingAt
        (artificialRoot source selection.lines).molecule.data.layers.bounds.top := by
      rw [bottom]
      exact crossing
    have root := (mem_crossing_top_iff selection line).mp crossingTop
    by_cases meets : source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line
    · left
      have connected := another line meets
      rw [bottom] at connected
      exact connected
    · right
      right
      rcases avoiding line root meets with early | support
      · exfalso
        apply early
        have lower := AtomLayer.lower_le (source.molecule.data.layers.startLayer line)
        have upper := AtomLayer.le_upper (source.molecule.data.layers.startLayer line)
        have values := congrArg Subtype.val bottom
        change source.molecule.data.layers.bounds.ellHi = source.molecule.data.layers.bounds.ellLo
          at values
        omega
      · exact support
  · -- `ℓ ≥ 2`: the previous layer `ℓ − 1`.
    rw [ite_eq_right bottom]
    have notBottom : source.molecule.data.layers.bounds.ellLo <
        source.molecule.data.layers.bounds.ellHi := by
      have lower := AtomLayer.lower_le source.molecule.data.layers.bounds.top
      have distinct : source.molecule.data.layers.bounds.ellHi ≠
          source.molecule.data.layers.bounds.ellLo := fun equal =>
        bottom (Subtype.ext equal)
      change source.molecule.data.layers.bounds.ellLo ≤ source.molecule.data.layers.bounds.ellHi
        at lower
      omega
    let previous : AtomLayer (artificialRoot source selection.lines).molecule.data.layers.bounds :=
      ⟨source.molecule.data.layers.bounds.ellHi - 1, Finset.mem_Icc.mpr ⟨by
        change source.molecule.data.layers.bounds.ellLo ≤ _
        omega, by
        change _ ≤ source.molecule.data.layers.bounds.ellHi
        omega⟩⟩
    refine ⟨previous, ?_, ?_⟩
    · change source.molecule.data.layers.bounds.ellHi - 1 + 1 = source.molecule.data.layers.bounds.ellHi
      omega
    · intro line crossing
      have root := (mem_crossing_top_iff selection line).mp crossing
      by_cases meets : source.molecule.data.incidence.LineIntersectsAtomSet
          (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line
      · exact Or.inl (another line meets)
      · right
        right
        have early : (source.molecule.data.layers.startLayer line).1 <
            source.molecule.data.layers.bounds.ellHi := by
          have upper := AtomLayer.le_upper (source.molecule.data.layers.startLayer line)
          rcases avoiding line root meets with distinct | support
          · omega
          · have one := start_eq_one_of_support source support
            have lowest := clauses.lowest
            omega
        rw [LayerData.mem_linesCrossingAt]
        refine ⟨?_, ?_⟩
        · change (source.molecule.data.layers.startLayer line).1 ≤
            source.molecule.data.layers.bounds.ellHi - 1
          omega
        · have rootFinish : (artificialRoot source selection.lines).molecule.data.layers.finishLayer
              line = .rootSentinel := root
          rw [rootFinish]
          trivial

end Top

/-! ## A3-core -/

/-- The qualification of `N^{+S}` under the core clauses. -/
theorem artificialRoot_qualified_core (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (selection : ArtificialSelection source)
    (clauses : TruncationCoreClauses (parameters.fParameters ell) source)
    (lowerD : LowerClauseD (parameters.fParameters ell) source)
    (noIsolated : isoLines source = ∅)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (regular : RegularLinkQualification source) :
    QualifiedMember (artificialParameters parameters ell) .regular
      (artificialRoot source selection.lines) := by
  have chosenTop := selection.chosenTopLines source
  have notTopOf {layer : AtomLayer source.molecule.data.layers.bounds} (below : layer.1 < ell.1) :
      layer ≠ source.molecule.data.layers.bounds.top := by
    intro equal
    rw [equal] at below
    change source.molecule.data.layers.bounds.ellHi < ell.1 at below
    have highest := clauses.highest
    change source.molecule.data.layers.bounds.ellHi = ell.1 at highest
    omega
  have isTop {layer : AtomLayer source.molecule.data.layers.bounds} (notBelow : ¬ layer.1 < ell.1) :
      layer = source.molecule.data.layers.bounds.top := by
    apply Subtype.ext
    have upper := AtomLayer.le_upper layer
    have highest := clauses.highest
    change source.molecule.data.layers.bounds.ellHi = ell.1 at highest
    change layer.1 = source.molecule.data.layers.bounds.ellHi
    omega
  refine ⟨?_, ⟨noTwo, ⟨regular.atMostTwo, regular.gainOrLinks⟩⟩⟩
  change (artificialRoot source selection.lines).ExactIsFRepresentative
    (artificialParameters parameters ell)
  refine ⟨clauses.lowest, clauses.highest, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- every line has a nonempty lifespan
    intro line
    change (if line ∈ selection.lines then FinishLayer.rootSentinel
      else source.molecule.data.layers.finishLayer line).Contains _
    split_ifs
    · trivial
    · exact clauses.lifespans line
  · -- (1a)
    intro layer
    by_cases below : layer.1 < ell.1
    · have original := Section15QuantitativeTreeRemoval.clauseA_of_layerCutIso
        (parameters.fParameters ell) (artificialRoot source selection.lines).molecule source.molecule
        layer layer rfl (artificialLayerCutIso chosenTop layer (notTopOf below))
        (by rw [artificial_linesCrossingAt chosenTop (notTopOf below)])
        (clauses.lowerA layer below)
      have distinct : layer.1 ≠ ell.1 := Nat.ne_of_lt below
      apply exactClauseA_mono original
      · rw [artificialParameters_particleCap_of_ne parameters ell distinct]
        exact le_rfl
      · rw [artificialParameters_clusterCap_of_ne parameters ell distinct]
        exact le_rfl
      · rw [artificialParameters_recollisionCap]
        change parameters.Gamma ≤ 2 * parameters.Gamma
        omega
    · rw [isTop below]
      exact artificial_topClauseA_core parameters ell clauses
  · -- (1b)
    intro layer
    by_cases below : layer.1 < ell.1
    · exact artificial_clauseB_of_ne_top chosenTop (notTopOf below) (clauses.lowerB layer below)
    · rw [isTop below]
      exact artificial_topClauseB_core parameters ell clauses
  · -- (1c), clusters
    intro layer
    by_cases below : layer.1 < ell.1
    · exact Section15QuantitativeTreeRemoval.clusterGraphIsForest_of_layerCutIso
        (artificialRoot source selection.lines).molecule source.molecule layer layer
        (artificialLayerCutIso chosenTop layer (notTopOf below)) (clauses.lowerForests layer below)
    · rw [isTop below]
      exact MoleculeData.exactLayerClusterGraphIsForest_of_onlyC _ _ _ clauses.top.onlyC
  · -- (1c), initial links
    exact (artificial_bottomInitialLinkGraphIsForest_iff chosenTop clauses.lowest).mpr
      clauses.initialForest
  · -- (1d)
    intro layer
    by_cases below : layer.1 < ell.1
    · exact artificial_clauseD_of_ne_top chosenTop (notTopOf below) (lowerD layer below)
    · rw [isTop below]
      exact artificial_topClauseD_core parameters ell clauses noIsolated

/-- Target A3-core. -/
theorem artificialRootQualifiedCore : ArtificialRootQualifiedCore := by
  intro parameters ell source selection clauses lowerD noIsolated noTwo regular
  exact artificialRoot_qualified_core parameters ell source selection clauses lowerD noIsolated
    noTwo regular

/-- Target A3 of tree file 10, re-derived from A3-core: the count clauses give
the core clauses. -/
theorem artificialRootQualified_of_core : ArtificialRootQualified := by
  intro parameters ell source selection clauses lowerD noIsolated noTwo regular
  exact artificialRootQualifiedCore parameters ell source selection
    (truncationCoreClauses_of_count clauses) lowerD noIsolated noTwo regular

end

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
