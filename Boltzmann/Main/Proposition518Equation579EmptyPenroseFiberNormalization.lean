module

public import Boltzmann.Main.Proposition518Equation579PenroseFiberCumulantRepresentationBoundary
public import Boltzmann.Statistical.GrandCanonicalNonoverlapRepresentation

/-!
# Empty-target normalization of the equation-(5.79) Penrose fiber

## Source map

On printed page 55, equation (5.76) expands the interaction graph on the
complement of the retained carrier `H1`, equation (5.77) groups those graphs
through the Penrose map, and equations (5.78)--(5.79) retain precisely the
branches satisfying `H0 = H1 union p(L2)`.  If `H0` is empty, this carrier
identity forces both `H1` and the selected-edge support `p(L2)` to be empty.

For the committed untruncated rooted Penrose construction, an empty selected
edge set can come only from the empty input graph.  Indeed, the construction
preserves reachability, while any nonempty input edge joins two distinct
vertices.  Equation (5.20) then places every possible edge in the forbidden
set of the unique empty output, so its exact Penrose multiplier is one.

The remaining coefficient is normalized independently.  Its empty retained
tensor, external indicator, and retained-to-tail coverage product are all
one.  The residual tail series is the complete grand-canonical partition
series, and the inverse partition function cancels it exactly.  Positivity of
`epsilon` and normalization of the initial one-particle density are already
fields of the supplied parameter and dependency records.  Consequently the
raw empty-`H0` fiber sum is pointwise, not merely almost everywhere, equal to
one.

The second theorem combines this structural identity with the equation-(3.15)
convention `E_empty = 1` to construct the historical empty-target
representation predicate.  The empty-cumulant hypothesis is needed only for
that cumulant-side bridge, not for the raw graph normalization itself.

## Scope and nonclaims

This is an empty-target statement for the concrete unordered rooted Penrose
implementation.  It neither identifies the implementation range with all
paper forests nor constructs a representation for any nonempty `H0`.
No equality is inferred from an aggregate identity, and no aggregate is
inverted term by term.  The result does not prove the all-target or nonempty
form of equation (5.79), equations (5.81)--(5.82), Proposition 5.18, a
zero-time rate, a positive-time estimate, or Theorem 1.  It also introduces
no contact-boundary approximation: the empty branch is an exact pointwise
identity.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem equation579PaperExternalCoverageSeries_eq_one_of_empty
    {d s : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d)
    (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (z : PaperConfiguration d s) :
    grandCanonicalWeightedEquation579PaperExternalCoverageSeries
        H1 z epsilon f₀ = 1 := by
  unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
  have hexternal : equation579PaperExternalIndicator H1 z epsilon = 1 := by
    unfold equation579PaperExternalIndicator
      retainedPairwiseNonoverlapIndicator
      equation579PaperRetainedComplementNonoverlapIndicator
    simp [hH1]
  rw [hexternal, one_mul]
  rw [← inv_mul_tsum_partitionSectorTerm_eq_one hepsilon f₀]
  congr 1
  apply tsum_congr
  intro n
  rw [partitionSectorTerm_eq_activity_mul_lintegral_nonoverlapSet
    d hepsilon (fun w ↦ f₀ w) n]
  have hcoverage : ∀ zTail : Boltzmann.Configuration d n,
      retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon = 1 := by
    intro zTail
    simp [retainedTailCoverageIndicator, hH1]
  simp_rw [hcoverage]
  simp [mul_assoc]

private theorem selected_eq_empty_of_particleSupport_eq_empty
    {s : ℕ} {H1 : PaperLabelSubset s}
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {E : Finset Edge}
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (hsupp : realization.particleSupport specification F = ∅) :
    specification.selected F.1 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge hedge
  let selectedEdge : {edge : Edge // edge ∈ specification.selected F.1} :=
    ⟨edge, hedge⟩
  let graphEdge := realization.selectedEdgeEquiv specification F selectedEdge
  have hsupportEmpty :
      (realization.selectedGraph specification F).support = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro vertex hvertex
    have hparticle :
        vertex.1 ∈ realization.particleSupport specification F :=
      (realization.mem_particleSupport_iff_exists_mem_selectedGraph_support
        specification F vertex.1).2 ⟨vertex, rfl, hvertex⟩
    rw [hsupp] at hparticle
    simp at hparticle
  have hgraphBot : realization.selectedGraph specification F = ⊥ := by
    rw [SimpleGraph.support_eq_bot_iff] at hsupportEmpty
    exact hsupportEmpty
  have hedgeBottom : graphEdge.1 ∈ (⊥ :
      SimpleGraph (PaperComplementLabel s H1.1)).edgeSet := by
    rw [← hgraphBot]
    exact graphEdge.2
  simp at hedgeBottom

private theorem particleSupport_eq_empty_of_selected_eq_empty
    {s : ℕ} {H1 : PaperLabelSubset s}
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {E : Finset Edge}
    (realization : Equation579UnorderedEdgeRealization H1 E)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (hselected : specification.selected F.1 = ∅) :
    realization.particleSupport specification F = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label hlabel
  obtain ⟨vertex, _hvalue, hvertex⟩ :=
    (realization.mem_particleSupport_iff_exists_mem_selectedGraph_support
      specification F label).1 hlabel
  have hedgeSetEmpty :
      (realization.selectedGraph specification F).edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro edge hedge
    let selectedEdge :=
      (realization.selectedEdgeEquiv specification F).symm ⟨edge, hedge⟩
    have hnonempty : (specification.selected F.1).Nonempty :=
      ⟨selectedEdge.1, selectedEdge.2⟩
    rw [hselected] at hnonempty
    exact Finset.not_nonempty_empty hnonempty
  have hgraphBot : realization.selectedGraph specification F = ⊥ := by
    rw [SimpleGraph.edgeSet_eq_empty] at hedgeSetEmpty
    exact hedgeSetEmpty
  rw [hgraphBot] at hvertex
  simp at hvertex

private theorem input_eq_empty_of_equation579_selection_eq_empty
    {s : ℕ} (H1 : PaperLabelSubset s)
    (G : Finset (Equation579UnorderedPenroseEdge H1))
    (hselection :
      (equation579UnorderedPenroseData H1).selection
          (equation579UnorderedPenroseLambda H1) G = ∅) :
    G = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge hedge
  let first : Equation579UnorderedPenroseVertex H1 := edge.1.out.1
  let second : Equation579UnorderedPenroseVertex H1 := edge.1.out.2
  have hedgePair : s(first, second) = edge.1 := by
    exact edge.1.out_eq
  have hne : first ≠ second := by
    have htop : s(first, second) ∈
        (⊤ : SimpleGraph (Equation579UnorderedPenroseVertex H1)).edgeSet := by
      rw [hedgePair]
      exact edge.2
    rw [SimpleGraph.mem_edgeSet] at htop
    exact htop.ne
  have hadj :
      ((equation579UnorderedPenroseData H1).graphAt G).simpleGraph.Adj
        first second := by
    rw [FiniteUndirectedMultigraph.simpleGraph_adj]
    refine ⟨hne, ⟨⟨edge, hedge⟩, ?_⟩⟩
    exact hedgePair.symm
  have hreach :
      ((equation579UnorderedPenroseData H1).graphAt
        ((equation579UnorderedPenroseData H1).selection
          (equation579UnorderedPenroseLambda H1) G)).simpleGraph.Reachable
          first second :=
    (equation579UnorderedPenrose_reachable_selection_iff
      H1 G first second).2 hadj.reachable
  rw [hselection] at hreach
  have hgraphBot :
      ((equation579UnorderedPenroseData H1).graphAt ∅).simpleGraph = ⊥ := by
    ext u v
    simp [FiniteUndirectedMultigraph.simpleGraph_adj,
      FiniteUndirectedMultigraph.Adjacent]
  rw [hgraphBot, SimpleGraph.reachable_bot] at hreach
  exact hne hreach

private theorem equation579_possible_subset_forbidden_of_selected_eq_empty
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hselected :
      (equation579UnorderedPenroseSpecification H1).selected F.1 = ∅) :
    equation579UnorderedPenrosePossibleEdges H1 ⊆
      (equation579UnorderedPenroseSpecification H1).forbidden F.1 := by
  classical
  intro edge hedge
  by_contra hnot
  have hG : {edge} ∈
      (equation579UnorderedPenrosePossibleEdges H1).powerset := by
    rw [Finset.mem_powerset]
    intro current hcurrent
    rw [Finset.mem_singleton] at hcurrent
    subst current
    exact hedge
  have hpi :
      (equation579UnorderedPenroseSpecification H1).pi {edge} = F.1 := by
    apply ((equation579UnorderedPenroseSpecification H1).equation520
      {edge} hG F.1 F.2).2
    constructor
    · rw [hselected]
      exact Finset.empty_subset _
    · simp [hnot]
  have hpiVal := congrArg Subtype.val hpi
  change
    ((equation579UnorderedPenroseData H1).rootedPi
        (equation579UnorderedPenroseLambda H1)
        (equation579UnorderedPenrosePossibleEdges H1) {edge}).1 =
      F.1.1 at hpiVal
  have hselection :
      (equation579UnorderedPenroseData H1).selection
        (equation579UnorderedPenroseLambda H1) {edge} = ∅ := by
    calc
      (equation579UnorderedPenroseData H1).selection
          (equation579UnorderedPenroseLambda H1) {edge} =
          ((equation579UnorderedPenroseData H1).rootedPi
            (equation579UnorderedPenroseLambda H1)
            (equation579UnorderedPenrosePossibleEdges H1) {edge}).1 :=
        ((equation579UnorderedPenroseData H1).rootedPi_val_of_mem
          (equation579UnorderedPenroseLambda H1)
          (equation579UnorderedPenrosePossibleEdges H1) hG).symm
      _ = F.1.1 := hpiVal
      _ = ∅ := hselected
  have hempty := input_eq_empty_of_equation579_selection_eq_empty
    H1 {edge} hselection
  exact Finset.singleton_ne_empty edge hempty

private theorem equation579FixedPenroseMultiplier_eq_one_of_empty_candidate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (H1 : PaperLabelSubset s) (hH1 : H1.1 = ∅)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hselected :
      (equation579UnorderedPenroseSpecification H1).selected F.1 = ∅)
    (z : PaperConfiguration d s) :
    equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z parameters.epsilon) = 1 := by
  classical
  have hforbidden :=
    equation579_possible_subset_forbidden_of_selected_eq_empty H1 F hselected
  have hallowed :
      penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1) =
        ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge hedge
    have hedgeE := (Finset.mem_sdiff.mp hedge).1
    have hedgeNotUnion := (Finset.mem_sdiff.mp hedge).2
    exact hedgeNotUnion (Finset.mem_union_right _ (hforbidden hedgeE))
  have hallowed' :
      penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1) ∅
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1) =
        ∅ := by
    simpa only [hselected] using hallowed
  unfold equation579FixedPenroseMultiplier
  rw [hselected, hallowed']
  simp [hH1]

private theorem equation579_empty_candidate_components
    {s : ℕ} (H0 H1 : PaperLabelSubset s) (hH0 : H0.1 = ∅)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hcandidate :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    H1.1 = ∅ ∧
      (equation579UnorderedPenroseSpecification H1).selected F.1 = ∅ := by
  have hcandidateVal := congrArg Subtype.val hcandidate
  change H1.1 ∪
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F = H0.1
    at hcandidateVal
  have hunion : H1.1 ∪
      (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F = ∅ :=
    hcandidateVal.trans hH0
  have hparts := Finset.union_eq_empty.mp hunion
  exact ⟨hparts.1,
    selected_eq_empty_of_particleSupport_eq_empty
      (equation579UnorderedPenroseEdgeRealization H1)
      (equation579UnorderedPenroseSpecification H1) F hparts.2⟩

private theorem equation579_candidate_eq_empty_of_components
    {s : ℕ} (H0 H1 : PaperLabelSubset s) (hH0 : H0.1 = ∅)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH1 : H1.1 = ∅)
    (hselected :
      (equation579UnorderedPenroseSpecification H1).selected F.1 = ∅) :
    (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0 := by
  apply Subtype.ext
  rw [Equation579UnorderedEdgeRealization.h0Candidate_val]
  have hsupp := particleSupport_eq_empty_of_selected_eq_empty
    (equation579UnorderedPenroseEdgeRealization H1)
    (equation579UnorderedPenroseSpecification H1) F hselected
  exact (Finset.union_eq_empty.mpr ⟨hH1, hsupp⟩).trans hH0.symm

private def equation579EmptyPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp [paperParticleLabelSet]⟩

@[simp] private theorem equation579EmptyPaperLabelSubset_val (s : ℕ) :
    (equation579EmptyPaperLabelSubset s).1 = ∅ := rfl

private noncomputable def equation579EmptyPenroseOutput (s : ℕ) :
    {output : Equation579UnorderedPenroseForest
        (equation579EmptyPaperLabelSubset s) //
      output ∈
        (equation579UnorderedPenroseSpecification
          (equation579EmptyPaperLabelSubset s)).range
        (equation579UnorderedPenrosePossibleEdges
          (equation579EmptyPaperLabelSubset s))} := by
  classical
  let H1 := equation579EmptyPaperLabelSubset s
  let E := equation579UnorderedPenrosePossibleEdges H1
  let specification := equation579UnorderedPenroseSpecification H1
  exact ⟨specification.pi ∅,
    specification.pi_mem_range E (Finset.mem_powerset.mpr
      (Finset.empty_subset E))⟩

private theorem equation579EmptyPenroseOutput_selected (s : ℕ) :
    (equation579UnorderedPenroseSpecification
      (equation579EmptyPaperLabelSubset s)).selected
        (equation579EmptyPenroseOutput s).1 = ∅ := by
  classical
  let H1 := equation579EmptyPaperLabelSubset s
  let E := equation579UnorderedPenrosePossibleEdges H1
  have hmem : (∅ : Finset (Equation579UnorderedPenroseEdge H1)) ∈
      E.powerset := Finset.mem_powerset.mpr (Finset.empty_subset E)
  have hrooted :=
    (equation579UnorderedPenroseData H1).rootedPi_val_of_mem
      (equation579UnorderedPenroseLambda H1) E hmem
  have hselection :
      (equation579UnorderedPenroseData H1).selection
        (equation579UnorderedPenroseLambda H1) ∅ = ∅ := by
    apply Finset.Subset.antisymm
    · exact ((equation579UnorderedPenroseData H1).selection_subset
        (equation579UnorderedPenroseLambda H1) ∅)
    · exact Finset.empty_subset _
  change
    ((equation579UnorderedPenroseData H1).rootedPi
      (equation579UnorderedPenroseLambda H1) E ∅).1 = ∅
  exact hrooted.trans hselection

private theorem equation579AmbientSeriesRealCoefficient_eq_one_of_empty
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H1 : PaperLabelSubset s) (hH : H.1 = ∅) (hH1 : H1.1 = ∅)
    (z : PaperConfiguration d s) :
    equation579AmbientSeriesRealCoefficient data H H1 z = 1 := by
  have hHEq : H = equation579EmptyPaperLabelSubset s := Subtype.ext hH
  unfold equation579AmbientSeriesRealCoefficient
  rw [equation579PaperExternalCoverageSeries_eq_one_of_empty
    parameters.epsilon_positive data.initialOneParticleDensity H1 hH1 z]
  rw [hHEq]
  simp [equation579EmptyPaperLabelSubset]

/-- The raw Penrose-fiber graph sum for the empty canonical carrier is
pointwise exactly one.  This uses only the normalized dependency data and
the positive diameter already stored in `parameters`; it assumes no cumulant
equation, initial-law match, aggregate representation, or empty-cumulant
convention. -/
theorem equation579H0FilteredPenroseFiberGraphSum_eq_one_of_empty
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (hH0 : H0.1 = ∅)
    (z : PaperConfiguration d s) :
    equation579H0FilteredPenroseFiberGraphSum data H0 z = 1 := by
  classical
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum]
  unfold equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  let emptyH1 := equation579EmptyPaperLabelSubset s
  let emptyF := equation579EmptyPenroseOutput s
  rw [Finset.sum_eq_single emptyH1]
  · rw [Finset.sum_eq_single emptyF]
    · have hselected :
          (equation579UnorderedPenroseSpecification emptyH1).selected
            emptyF.1 = ∅ := by
        exact equation579EmptyPenroseOutput_selected s
      have hcandidate :
          (equation579UnorderedPenroseEdgeRealization emptyH1).h0Candidate
              (equation579UnorderedPenroseSpecification emptyH1) emptyF =
            H0 :=
        equation579_candidate_eq_empty_of_components H0 emptyH1 hH0 emptyF
          (equation579EmptyPaperLabelSubset_val s) hselected
      rw [hcandidate]
      simp
      rw [equation579AmbientSeriesRealCoefficient_eq_one_of_empty
        data H0 emptyH1 hH0 (equation579EmptyPaperLabelSubset_val s) z]
      rw [equation579FixedPenroseMultiplier_eq_one_of_empty_candidate
        emptyH1 (equation579EmptyPaperLabelSubset_val s) emptyF hselected z]
      simp
    · intro F _hF hne
      by_cases hcandidate :
          (equation579UnorderedPenroseEdgeRealization emptyH1).h0Candidate
              (equation579UnorderedPenroseSpecification emptyH1) F = H0
      · obtain ⟨_hH1, hselectedF⟩ :=
          equation579_empty_candidate_components H0 emptyH1 hH0 F hcandidate
        have hFEq : F = emptyF := by
          apply Subtype.ext
          apply Subtype.ext
          exact hselectedF.trans
            (equation579EmptyPenroseOutput_selected s).symm
        exact False.elim (hne hFEq)
      · simp [hcandidate]
    · simp
  · intro H1 _hH1 hne
    apply Finset.sum_eq_zero
    intro F _hF
    by_cases hcandidate :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
    · obtain ⟨hH1empty, _hselected⟩ :=
        equation579_empty_candidate_components H0 H1 hH0 F hcandidate
      have hH1Eq : H1 = emptyH1 := Subtype.ext hH1empty
      exact False.elim (hne hH1Eq)
    · simp [hcandidate]
  · simp

/-- The discrete-layer convention `E_empty = 1` and the structural raw
empty-fiber normalization construct the historical empty-target component of
the equation-(5.79) representation predicate. -/
theorem
    proposition518Equation579EmptyPenroseFiberCumulantNormalization_of_emptyCumulant
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hEmpty : Proposition325EmptyCumulant data) :
    Proposition518Equation579EmptyPenroseFiberCumulantNormalization data := by
  intro s _hs1 _hsA H0 hH0
  have hH0Eq : H0 = equation579EmptyPaperLabelSubset s := Subtype.ext hH0
  subst H0
  filter_upwards [] with z
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_one_of_empty
    data (equation579EmptyPaperLabelSubset s)
      (equation579EmptyPaperLabelSubset_val s) z]
  simpa [Proposition325Parameters.layerTime] using
    hEmpty ⟨0, by simp⟩
      (restrictPaperConfiguration (equation579EmptyPaperLabelSubset s) z)

end

end Boltzmann.Main
