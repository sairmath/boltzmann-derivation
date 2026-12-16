module

public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootCounts
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayerCut
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalClauses
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalQualification
public import Boltzmann.Estimates.RealTruncationGaussianSource

/-!
# Section 15 tree, file 10: the qualification of `M°^{+j}`

Locked source: arXiv:2408.07818v3, Definition 3.20(1a)–(1d) (printed pages
31–32) and the proof of Proposition 6.3, Case 2 (printed page 178).

Let `N` satisfy the Definition 3.20(4) count clauses and the corrected lower
(1d) for the original `fParameters`, with no isolated empty top root, and let
`S` be a page-178 selection. Then `N^{+S}` is a regular Definition 3.20(1)
member for GAIN's relaxed Chapter 15 caps (target A3). Every clause is
derived:
* below the top, `N^{+S}` and `N` have the same atoms, occurring and
  crossing lines and isomorphic actual layer cuts, so the original lower
  clauses transport; the caps there are the original ones, and the
  recollision cap `Γ ≤ 2Γ`;
* (1a) at the top: the roots of `N^{+S}` occur in `M_ℓ`, so their number is
  at most `|p(M_ℓ)| ≤ 3Λ_ℓ ≤ 3Λ_ℓ + 2`; the clusters of a component and the
  lines of a cluster are at most `|p(M_ℓ)| ≤ 3Λ_ℓ < 3Λ_ℓ + 1`; every top
  cluster rank is at most `ρ(M_ℓ) ≤ 2Γ`;
* (1b) and (1d) at the top: the top is connected and at least two roots meet
  it (`κ + j ≥ 2`), so every top-meeting root is connected via `M_ℓ` to
  another root; a root avoiding `M_ℓ` is not isolated, hence crosses
  `ℓ − 1` (for `ℓ ≥ 2`) or has initial support (for `ℓ = 1`);
* (1c) at the top: all top atoms are C-atoms, so the auxiliary cluster graph
  has no edge.

`NoTwoOvSegments` and the regular link qualification read only the incidence,
the links and the gains, which are unchanged. The composite (target A5) runs
the removal, the selection and this qualification on the original `M` in the
`ρ(M_ℓ) > Γ` branch.

Nonclaims: no Proposition 9.7 output is produced or assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

open Classical Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeLowerPrefix
open Boltzmann.Combinatorics

noncomputable section

/-! ## Caps -/

section Caps

variable (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)

theorem artificialParameters_particleCap_top :
    (artificialParameters parameters ell).particleCap ell.1 = 3 * parameters.Lambda ell.1 + 2 :=
  ite_eq_left rfl

theorem artificialParameters_clusterCap_top :
    (artificialParameters parameters ell).clusterCap ell.1 = 3 * parameters.Lambda ell.1 + 1 :=
  ite_eq_left rfl

theorem artificialParameters_particleCap_of_ne {k : ℕ} (distinct : k ≠ ell.1) :
    (artificialParameters parameters ell).particleCap k = parameters.A k :=
  ite_eq_right distinct

theorem artificialParameters_clusterCap_of_ne {k : ℕ} (distinct : k ≠ ell.1) :
    (artificialParameters parameters ell).clusterCap k = parameters.Lambda k :=
  ite_eq_right distinct

theorem artificialParameters_recollisionCap :
    (artificialParameters parameters ell).recollisionCap = 2 * parameters.Gamma :=
  rfl

end Caps

/-- Clause (1a) is monotone in the three caps. -/
theorem exactClauseA_mono {first second : MoleculeData.Definition320Parameters}
    {data : MoleculeData} {wf : data.WellFormed} {layer : AtomLayer data.layers.bounds}
    (clause : MoleculeData.ExactDefinition320ClauseAAt first data wf layer)
    (particle : first.particleCap layer.1 ≤ second.particleCap layer.1)
    (cluster : first.clusterCap layer.1 ≤ second.clusterCap layer.1)
    (recollision : first.recollisionCap ≤ second.recollisionCap) :
    MoleculeData.ExactDefinition320ClauseAAt second data wf layer := by
  refine ⟨clause.1.trans particle, fun component => (clause.2.1 component).trans_le cluster,
    fun c => ⟨(clause.2.2 c).1.trans cluster, (clause.2.2 c).2.trans ?_⟩⟩
  exact_mod_cast recollision

/-! ## Generic facts on one layer -/

theorem card_exactLayerLine (data : MoleculeData) (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.ExactLayerLine layer) = (data.layers.linesOccurringAt layer).card :=
  Fintype.card_coe _

theorem exactLayerClusterParticleNumber_le (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterParticleNumber layer cluster ≤
      (data.layers.linesOccurringAt layer).card := by
  unfold MoleculeData.exactLayerClusterParticleNumber
  rw [← card_exactLayerLine]
  exact Finset.card_le_univ _

theorem exactLayerComponentClusterNumber_le (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (component : data.ExactLayerComponent layer) :
    data.exactLayerComponentClusterNumber layer component ≤
      (data.layers.linesOccurringAt layer).card := by
  unfold MoleculeData.exactLayerComponentClusterNumber
  rw [← card_exactLayerLine]
  calc
    _ ≤ Fintype.card (data.ExactLayerCluster layer) := Finset.card_le_univ _
    _ ≤ Fintype.card (data.ExactLayerLine layer) :=
      Fintype.card_le_of_surjective (data.exactLayerClusterOfLine layer) (fun cluster =>
        Quotient.inductionOn cluster (fun line => ⟨line, rfl⟩))

/-- Every top cluster rank is at most the rank of the whole layer. -/
theorem exactLayerClusterRecollisionNumber_le (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterRecollisionNumber wf layer cluster ≤
      data.incidence.recollisionNumber wf.bondOrientation (data.layers.atomsAt layer) := by
  have single : data.exactLayerClusterRecollisionNumber wf layer cluster ≤
      ∑ other : data.ExactLayerCluster layer, data.exactLayerClusterRecollisionNumber wf layer other :=
    Finset.single_le_sum
      (fun other _ => data.exactLayerClusterRecollisionNumber_nonneg wf layer other)
      (Finset.mem_univ cluster)
  exact single.trans
    (ActualLayerRecollisionBudget.sum_exact_cluster_rank_le_original_layer_recollision data wf layer)

/-- A layer with at most one bond component is connected. -/
theorem sameBondComponentWithin_of_componentNumber_le_one (M : RawIncidence) (A : Finset M.Atom)
    (atMostOne : M.bondComponentNumber A ≤ 1) (first second : M.AtomIn A) :
    M.SameBondComponentWithin A first second := by
  unfold RawIncidence.bondComponentNumber at atMostOne
  have single : Subsingleton (M.BondComponent A) :=
    Fintype.card_le_one_iff_subsingleton.mp (by convert atMostOne)
  exact (M.bondComponentMk_eq_iff A first second).mp (Subsingleton.elim _ _)

/-- An initially supported line is born at layer one. -/
theorem start_eq_one_of_support (source : InitialGainMolecule)
    {line : source.molecule.data.incidence.Line}
    (support : source.gain.LineHasInitialSupport source.molecule.wellFormed line) :
    (source.molecule.data.layers.startLayer line).1 = 1 := by
  rcases support with ⟨link, incident⟩ | marked
  · exact source.molecule.wellFormed.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
      source.molecule.wellFormed.lineEndWellFormed incident
  · have start := source.gain.startsAtOne _ marked
    unfold LayerData.startLayerOfBottomEnd at start
    rwa [source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at start

/-! ## The layer cuts of `N^{+S}` below the top -/

section Correspondence

variable {source : InitialGainMolecule} {chosen : Finset source.molecule.data.incidence.Line}

/-- Definition 8.1(3)'s induced form reads only the incidence and the atom set. -/
theorem artificial_inducedEdgeForm_iff (atoms : Finset source.molecule.data.incidence.Atom)
    (edge : source.molecule.data.incidence.Edge) (form : EdgeForm) :
    AtomSubmoleculeInducedEdgeForm (artificialRoot source chosen).molecule.data atoms edge form ↔
      AtomSubmoleculeInducedEdgeForm source.molecule.data atoms edge form := by
  constructor
  · intro specified
    cases specified with
    | internalBond internal => exact .internalBond internal
    | crossingBond crossing => exact .crossingBond crossing
    | inheritedEnd notBond meets => exact .inheritedEnd notBond meets
  · intro specified
    cases specified with
    | internalBond internal => exact .internalBond internal
    | crossingBond crossing => exact .crossingBond crossing
    | inheritedEnd notBond meets => exact .inheritedEnd notBond meets

/-- The layer-local correspondence between a layer of `N^{+S}` below the top
and the same layer of `N`: the carriers are literally the same. -/
def artificialLayerCutCorrespondence (chosenTop : ChosenTopLines source chosen)
    (layer : AtomLayer source.molecule.data.layers.bounds)
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    LayerCutCorrespondence (artificialRoot source chosen).molecule.data source.molecule.data
      (artificialRoot source chosen).molecule.wellFormed source.molecule.wellFormed layer layer where
  sameLayer := rfl
  atomEquiv := Equiv.refl _
  portEquiv := Equiv.refl _
  lineEquiv := Equiv.subtypeEquivRight fun line => by
    rw [artificial_linesOccurringAt chosenTop]
  incidentEdgeEquiv := Equiv.refl _
  emptyEdgeEquiv := Equiv.subtypeEquivRight fun line => by
    rw [MoleculeData.isInducedEmptyLineAt_iff, MoleculeData.isInducedEmptyLineAt_iff,
      artificial_linesOccurringAt chosenTop]
    exact Iff.rfl
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  incidentEdgeForm_map edge := by
    apply (source.molecule.data.layerIncidentEdgeForm_eq_iff layer _ _).mpr
    exact (artificial_inducedEdgeForm_iff _ _ _).mp
      ((artificialRoot source chosen).molecule.data.layerIncidentEdgeForm_spec layer edge)
  portEdge_map _ := rfl
  portAtom_map _ := rfl
  portSide_map _ := rfl
  incidentLine_map _ := rfl
  emptyLine_map _ := rfl
  crosses_iff line := (artificial_lineCrossesAt_iff chosenTop line.1 notTop).symm
  linkLinePair_map link := by
    apply Sym2.map.injective (fun first second equal => Subtype.ext equal)
      (f := (Subtype.val : source.molecule.data.ExactLayerLine layer →
        source.molecule.data.incidence.Line))
    rw [source.molecule.data.layerCutInitialLinkLinePair_forget, Sym2.map_map]
    have compose : (Subtype.val : source.molecule.data.ExactLayerLine layer →
          source.molecule.data.incidence.Line) ∘
        (Equiv.subtypeEquivRight fun line => by rw [artificial_linesOccurringAt chosenTop] :
          (artificialRoot source chosen).molecule.data.ExactLayerLine layer ≃
            source.molecule.data.ExactLayerLine layer) =
        (Subtype.val : (artificialRoot source chosen).molecule.data.ExactLayerLine layer →
          source.molecule.data.incidence.Line) := rfl
    rw [compose, (artificialRoot source chosen).molecule.data.layerCutInitialLinkLinePair_forget]
    rfl

/-- Every layer cut of `N^{+S}` below the top is isomorphic to that of `N`. -/
def artificialLayerCutIso (chosenTop : ChosenTopLines source chosen)
    (layer : AtomLayer source.molecule.data.layers.bounds)
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    MoleculeDataIso
      ((artificialRoot source chosen).molecule.data.layerCutMoleculeData
        (artificialRoot source chosen).molecule.wellFormed layer)
      (source.molecule.data.layerCutMoleculeData source.molecule.wellFormed layer) :=
  (artificialLayerCutCorrespondence chosenTop layer notTop).dataIso

end Correspondence

/-! ## The lower clauses -/

section Lower

variable {source : InitialGainMolecule} {chosen : Finset source.molecule.data.incidence.Line}

theorem artificial_connectedToAnotherCrossingLine_iff (chosenTop : ChosenTopLines source chosen)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (line : source.molecule.data.incidence.Line) :
    (artificialRoot source chosen).molecule.data.ConnectedToAnotherCrossingLine layer line ↔
      source.molecule.data.ConnectedToAnotherCrossingLine layer line := by
  unfold MoleculeData.ConnectedToAnotherCrossingLine
  rw [artificial_linesCrossingAt chosenTop notTop]
  exact Iff.rfl

theorem artificial_clauseB_of_ne_top (chosenTop : ChosenTopLines source chosen)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer) :
    (artificialRoot source chosen).molecule.data.Definition320ClauseBAt
      (artificialRoot source chosen).molecule.wellFormed layer := by
  unfold MoleculeData.Definition320ClauseBAt
  rw [artificial_linesOccurringAt chosenTop, artificial_linesCrossingAt chosenTop notTop]
  exact clause

theorem artificial_clauseDAbove (chosenTop : ChosenTopLines source chosen)
    {layer previous : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.molecule.data.Definition320ClauseDAbove layer previous) :
    (artificialRoot source chosen).molecule.data.Definition320ClauseDAbove layer previous := by
  have previousNotTop : previous ≠ source.molecule.data.layers.bounds.top := by
    intro equal
    have succ := clause.1
    rw [equal] at succ
    have upper := AtomLayer.le_upper layer
    change source.molecule.data.layers.bounds.ellHi + 1 = layer.1 at succ
    omega
  unfold MoleculeData.Definition320ClauseDAbove
  unfold MoleculeData.Definition320ClauseDAbove at clause
  refine ⟨clause.1, ?_⟩
  intro line crossing
  rw [artificial_linesCrossingAt chosenTop notTop] at crossing
  rcases clause.2 line crossing with connected | ⟨previousLine, member, connected⟩ | previousCrossing
  · exact Or.inl ((artificial_connectedToAnotherCrossingLine_iff chosenTop notTop line).mpr connected)
  · refine Or.inr (Or.inl ⟨previousLine, ?_, connected⟩)
    rw [artificial_linesCrossingAt chosenTop previousNotTop]
    exact member
  · refine Or.inr (Or.inr ?_)
    rw [artificial_linesCrossingAt chosenTop previousNotTop]
    exact previousCrossing

theorem artificial_clauseDBottom (chosenTop : ChosenTopLines source chosen)
    (notTop : source.molecule.data.layers.bounds.bottom ≠ source.molecule.data.layers.bounds.top)
    (clause : source.gain.Definition320ClauseDBottom source.molecule.wellFormed) :
    (artificialRoot source chosen).gain.Definition320ClauseDBottom
      (artificialRoot source chosen).molecule.wellFormed := by
  intro line crossing
  change line ∈ (artificialRoot source chosen).molecule.data.layers.linesCrossingAt
    source.molecule.data.layers.bounds.bottom at crossing
  rw [artificial_linesCrossingAt chosenTop notTop] at crossing
  rcases clause line crossing with connected | supported | support
  · exact Or.inl ((artificial_connectedToAnotherCrossingLine_iff chosenTop notTop line).mpr connected)
  · exact Or.inr (Or.inl supported)
  · exact Or.inr (Or.inr support)

theorem artificial_clauseD_of_ne_top (chosenTop : ChosenTopLines source chosen)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.gain.Definition320ClauseDAt source.molecule.wellFormed layer) :
    (artificialRoot source chosen).gain.Definition320ClauseDAt
      (artificialRoot source chosen).molecule.wellFormed layer := by
  unfold InitialGainSet.Definition320ClauseDAt at clause ⊢
  by_cases bottom : layer = source.molecule.data.layers.bounds.bottom
  · have bottom' : layer = (artificialRoot source chosen).molecule.data.layers.bounds.bottom :=
      bottom
    rw [ite_eq_left bottom] at clause
    have notBottomTop := notTop
    rw [bottom] at notBottomTop
    exact cast (ite_eq_left bottom').symm (artificial_clauseDBottom chosenTop notBottomTop clause)
  · have bottom' : ¬ layer = (artificialRoot source chosen).molecule.data.layers.bounds.bottom :=
      bottom
    rw [ite_eq_right bottom] at clause
    obtain ⟨previous, above⟩ := clause
    exact cast (ite_eq_right bottom').symm ⟨previous, artificial_clauseDAbove chosenTop notTop above⟩

end Lower

/-! ## The top clauses -/

section Top

variable {source : InitialGainMolecule} (selection : ArtificialSelection source)

/-- `κ + j ≥ 2`: at least two roots of `N^{+S}` meet the top layer. -/
theorem one_lt_card_meetingRoots :
    1 < (meetingRoots (artificialRoot source selection.lines)).card := by
  rw [card_meetingRoots, artificial_truncationTopKappa (selection.chosenTopLines source),
    selection.card_eq]
  omega

theorem mem_meetingRoots_iff (line : source.molecule.data.incidence.Line) :
    line ∈ meetingRoots (artificialRoot source selection.lines) ↔
      (artificialRoot source selection.lines).molecule.data.layers.IsRootLine line ∧
        source.molecule.data.incidence.LineIntersectsAtomSet
          (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line := by
  rw [Finset.mem_filter, LayerData.mem_rootLines]
  exact Iff.rfl

theorem mem_crossing_top_iff (line : source.molecule.data.incidence.Line) :
    line ∈ (artificialRoot source selection.lines).molecule.data.layers.linesCrossingAt
        (artificialRoot source selection.lines).molecule.data.layers.bounds.top ↔
      (artificialRoot source selection.lines).molecule.data.layers.IsRootLine line := by
  rw [LayerData.linesCrossingAt_top_eq_rootLines, LayerData.mem_rootLines]

variable {selection}

theorem linesConnectedVia_top
    (connected : source.molecule.data.TopLayerConnectedApartFromEmptyRootLines)
    {first second : source.molecule.data.incidence.Line}
    (firstMeets : source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) first)
    (secondMeets : source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) second) :
    source.molecule.data.incidence.LinesConnectedVia
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) first second := by
  obtain ⟨firstAtom, firstMember, firstOn⟩ := firstMeets
  obtain ⟨secondAtom, secondMember, secondOn⟩ := secondMeets
  exact ⟨firstAtom, secondAtom, firstMember, secondMember, firstOn, secondOn,
    sameBondComponentWithin_of_componentNumber_le_one _ _ connected.1 _ _⟩

variable (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
  (clauses : TruncationCountClauses (parameters.fParameters ell) source)
include clauses

theorem ellHi_eq_ell : source.molecule.data.layers.bounds.ellHi = ell.1 := clauses.highest

/-- (1a) at the top with the relaxed caps. -/
theorem artificial_topClauseA :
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
    exact clauses.top.2.2.1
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
      have top := clauses.top.2.2.2.1
      have same : (artificialRoot source selection.lines).molecule.data.incidence.recollisionNumber
          (artificialRoot source selection.lines).molecule.wellFormed.bondOrientation
          ((artificialRoot source selection.lines).molecule.data.layers.atomsAt
            (artificialRoot source selection.lines).molecule.data.layers.bounds.top) =
          source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
            (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) := rfl
      rw [same] at bound
      exact bound.trans top

/-- (1b) at the top. -/
theorem artificial_topClauseB :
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
        linesConnectedVia_top clauses.top.1 meets rootMeets⟩
    · refine Or.inr ((mem_crossing_top_iff selection line).mpr
        ((artificial_isRootLine_iff source selection.lines line).mpr (Or.inl ?_)))
      apply clauses.top.1.2 line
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
    exact sameBondComponentWithin_of_componentNumber_le_one _ _ clauses.top.1.1 _ _

omit clauses in
/-- A root of `N^{+S}` avoiding the top atoms is an original root avoiding them. -/
theorem original_root_of_avoiding {line : source.molecule.data.incidence.Line}
    (root : (artificialRoot source selection.lines).molecule.data.layers.IsRootLine line)
    (avoiding : ¬ source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line) :
    source.molecule.data.layers.IsRootLine line := by
  rcases (artificial_isRootLine_iff source selection.lines line).mp root with original | chosen
  · exact original
  · exact absurd (selection.meetsTop line chosen) avoiding

/-- (1d) at the top. -/
theorem artificial_topClauseD (noIsolated : isoLines source = ∅) :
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
      linesConnectedVia_top clauses.top.1 meets otherMeets⟩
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

/-! ## The bottom initial-link forest -/

section Bottom

variable {source : InitialGainMolecule} {chosen : Finset source.molecule.data.incidence.Line}

/-- The bottom-layer lines of `N^{+S}` are those of `N`. -/
def artificialBottomLineEmbedding (chosenTop : ChosenTopLines source chosen) :
    (artificialRoot source chosen).molecule.data.BottomLayerLine ↪
      source.molecule.data.BottomLayerLine where
  toFun line := ⟨line.1, by
    rw [← artificial_linesOccurringAt chosenTop]
    exact line.2⟩
  inj' first second equal := by
    apply Subtype.ext
    have values := congrArg Subtype.val equal
    exact values

/-- With `ellLo = 1` every link is a bottom-graph edge on both sides. -/
def artificialBottomLinkEquiv (lowest : source.molecule.data.layers.bounds.ellLo = 1) :
    (artificialRoot source chosen).molecule.data.BottomInitialLinkEdge
        (artificialRoot source chosen).molecule.wellFormed ≃
      source.molecule.data.BottomInitialLinkEdge source.molecule.wellFormed where
  toFun link := ⟨link.1,
    source.molecule.data.isBottomInitialLinkEdge_of_ellLo_eq_one source.molecule.wellFormed lowest _⟩
  invFun link := ⟨link.1,
    (artificialRoot source chosen).molecule.data.isBottomInitialLinkEdge_of_ellLo_eq_one
      (artificialRoot source chosen).molecule.wellFormed lowest _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem artificial_bottomInitialLinkGraphIsForest_iff (chosenTop : ChosenTopLines source chosen)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1) :
    (artificialRoot source chosen).molecule.data.BottomInitialLinkGraphIsForest
        (artificialRoot source chosen).molecule.wellFormed ↔
      source.molecule.data.BottomInitialLinkGraphIsForest source.molecule.wellFormed := by
  unfold MoleculeData.BottomInitialLinkGraphIsForest
  apply FiniteUndirectedMultigraph.isForest_iff_of_vertexEmbedding_edgeEquiv _ _
    (artificialBottomLineEmbedding chosenTop) (artificialBottomLinkEquiv lowest)
  intro link
  obtain ⟨first, second, joins, endpoints⟩ :=
    (artificialRoot source chosen).molecule.data.bottomInitialLinkEndpoints_spec
      (artificialRoot source chosen).molecule.wellFormed link
  change source.molecule.data.bottomInitialLinkEndpoints source.molecule.wellFormed
      (artificialBottomLinkEquiv lowest link) =
    Sym2.map (artificialBottomLineEmbedding chosenTop)
      ((artificialRoot source chosen).molecule.data.bottomInitialLinkEndpoints
        (artificialRoot source chosen).molecule.wellFormed link)
  rw [endpoints, Sym2.map_mk]
  apply (source.molecule.data.bottomInitialLinkEndpoints_eq_iff source.molecule.wellFormed _ _ _).mpr
  exact joins

end Bottom

/-! ## Target A3 -/

theorem artificialRoot_qualified (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (selection : ArtificialSelection source)
    (clauses : TruncationCountClauses (parameters.fParameters ell) source)
    (lowerD : LowerClauseD (parameters.fParameters ell) source)
    (noIsolated : isoLines source = ∅)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (regular : Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification source) :
    Boltzmann.HardSphere.Proposition97Qualified.QualifiedMember
      (artificialParameters parameters ell) .regular (artificialRoot source selection.lines) := by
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
  change (artificialRoot source selection.lines).ExactIsFRepresentative (artificialParameters parameters ell)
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
      exact artificial_topClauseA parameters ell clauses
  · -- (1b)
    intro layer
    by_cases below : layer.1 < ell.1
    · exact artificial_clauseB_of_ne_top chosenTop (notTopOf below) (clauses.lowerB layer below)
    · rw [isTop below]
      exact artificial_topClauseB parameters ell clauses
  · -- (1c), clusters
    intro layer
    by_cases below : layer.1 < ell.1
    · exact Section15QuantitativeTreeRemoval.clusterGraphIsForest_of_layerCutIso
        (artificialRoot source selection.lines).molecule source.molecule layer layer
        (artificialLayerCutIso chosenTop layer (notTopOf below)) (clauses.lowerForests layer below)
    · rw [isTop below]
      exact MoleculeData.exactLayerClusterGraphIsForest_of_onlyC _ _ _ clauses.top.2.1
  · -- (1c), initial links
    exact (artificial_bottomInitialLinkGraphIsForest_iff chosenTop clauses.lowest).mpr
      clauses.initialForest
  · -- (1d)
    intro layer
    by_cases below : layer.1 < ell.1
    · exact artificial_clauseD_of_ne_top chosenTop (notTopOf below) (lowerD layer below)
    · rw [isTop below]
      exact artificial_topClauseD parameters ell clauses noIsolated

/-- Target A3. -/
theorem artificialRootQualified : ArtificialRootQualified := by
  intro parameters ell source selection clauses lowerD noIsolated noTwo regular
  exact artificialRoot_qualified parameters ell source selection clauses lowerD noIsolated noTwo
    regular

/-! ## Explicit roots of `M°^{+j}` -/

/-- The explicit root labels of `M°^{+chosen}` in terms of the original `M`:
`H' = (H \ labels(J(M))) ∪ labels(chosen)`, with `H` the root labels of `M`. -/
def removalArtificialExplicitRoots (source : InitialGainMolecule)
    (chosen : Finset (removal source).molecule.data.incidence.Line) :
    Boltzmann.HardSphere.Proposition97Qualified.ExplicitRoots
      (artificialRoot (removal source) chosen) where
  labels := (source.molecule.labels.rootLabelSet source.molecule.data.layers \
      (isoLines source).image source.molecule.labels) ∪
    chosen.image (removal source).molecule.labels
  sameSource := by
    rw [artificial_rootLabelSet, removal_rootLabelSet]

/-! ## Target A5 -/

theorem artificialRootComposite : ArtificialRootComposite := by
  intro parameters ell source clauses lowerD large noTwo regular
  have trigger : (parameters.fParameters ell).clusterCap (parameters.fParameters ell).ell +
        (isoLines source).card <
        (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card ∨
      ((parameters.fParameters ell).recollisionCap : ℤ) <
        source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
          (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) :=
    Or.inr large
  have removedClauses := removal_truncationCountClauses source _ clauses trigger
  have removedD := removalClauseD (parameters.fParameters ell) source clauses.highest lowerD
  have rank := removal_recollisionNumber_eq source source.molecule.data.layers.bounds.top
  have nonempty := topNonemptyOfRecollision (removal source) parameters.Gamma (by
    change (parameters.Gamma : ℤ) < (removal source).molecule.data.incidence.recollisionNumber
      (removal source).molecule.wellFormed.bondOrientation
      ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)
    rw [rank]
    exact large)
  obtain ⟨selection⟩ := artificialSelection_exists (removal source) nonempty
  refine ⟨selection, artificialRoot_qualified parameters ell (removal source) selection
    removedClauses removedD (removal_isoLines_eq_empty source) (removal_noTwoOvSegments source noTwo)
    (removal_regularLinkQualification source regular), ?_, ?_, ?_, ?_⟩
  · have artificial := artificial_rootCard (selection.chosenTopLines (removal source))
    have removed := removal_rootCard source
    have kappa := removal_truncationTopKappa source
    have card := selection.card_eq
    rw [kappa] at card
    omega
  · rw [artificial_truncationLowerRho (selection.chosenTopLines (removal source)),
      removal_truncationLowerRho]
  · rw [artificial_definition71Rho (selection.chosenTopLines (removal source)),
      definition71Rho_eq_truncationLowerRho, removal_truncationLowerRho]
    omega
  · rw [artificial_definition71Rho (selection.chosenTopLines (removal source)),
      definition71Rho_eq_truncationLowerRho, removal_truncationLowerRho]
    have bound := removal_rootCard_le source
    have card := selection.card_eq
    have recollision := clauses.top.2.2.2.1
    have topRank : ((removal source).molecule.layerRecollisionNumber
        (removal source).molecule.data.layers.bounds.top).toNat ≤ 2 * parameters.Gamma := by
      change ((removal source).molecule.layerRecollisionNumber
        source.molecule.data.layers.bounds.top).toNat ≤ _
      rw [removal_layerRecollisionNumber]
      change (source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)).toNat ≤ _
      change _ ≤ ((2 * parameters.Gamma : ℕ) : ℤ) at recollision
      omega
    unfold Boltzmann.HardSphere.Proposition97Blueprint.rootCard at bound
    rw [LayerData.linesCrossingAt_top_eq_rootLines] at bound
    have crossing : (removal source).molecule.layerCrossingNumber
        (removal source).molecule.data.layers.bounds.top =
        (removal source).molecule.data.layers.rootLines.card := by
      unfold LabeledMolecule.layerCrossingNumber
      rw [LayerData.linesCrossingAt_top_eq_rootLines]
    omega

end

end Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
