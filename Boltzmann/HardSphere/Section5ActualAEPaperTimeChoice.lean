module

public import Boltzmann.HardSphere.Section5ActualAEPaperWeight
public import Boltzmann.HardSphere.Section5ActualAEInteractionTimeRigidity

/-!
# Genuine governing histories and choice-independent actual paper weight

Positive interaction constructs an admissible history of the SAME composed
prefix at every contact, and Chapter 4's existing rule accepts it. This is a
conclusion of the concrete raw gate, not an external semantic certificate.
Independent physical input genericity then proves that all genuine O-time
realizations have the same times on ONE original-input conull set. Thus the
full three-factor raw paper weight agrees with every genuine realization.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Acceptance constructs an actual admissible history of precisely the
supplied raw prefix, accepted by the existing particle-count rule. -/
theorem rawCausalGoverningValue_eq_true_iff_native
    {d k : ℕ} {epsilon : ℝ} (Lambda Gamma : ℕ) (gamma : RawTrajectory d k)
    (query : ℝ≥0) (pair : DistinctParticlePair k) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma gamma query pair = true ↔
      ∃ history : AdmissibleHistory d k epsilon query,
        restrictTrajectory gamma query = history.1 ∧
        section4CausalHistoryGoverning .particleLineCount Lambda Gamma query history pair = true := by
  constructor
  · intro enabled
    obtain ⟨candidate, regular, same, gate⟩ := of_decide_eq_true enabled
    refine ⟨admissibleHistoryOfTrajectory candidate regular.admissible query, same.symm, ?_⟩
    exact (section4CausalHistoryGoverning_actual_iff regular .particleLineCount Lambda Gamma pair).mpr gate
  · rintro ⟨history, same, enabled⟩
    rw [rawCausalGoverningValue_eq_governing Lambda Gamma gamma query pair history same]
    exact enabled

/-- Every positive interaction constructs genuine union-coordinate governing
histories at ALL its original edge contacts, on the same composed path. -/
theorem EdgeInteraction.nativeHistory_at_contact
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    {context : EdgeContext hd positive Lambda Gamma tau molecules initial}
    {firstEdge : molecules.first.data.incidence.Edge}
    {secondEdge : molecules.second.data.incidence.Edge}
    (interaction : EdgeInteraction context firstEdge secondEdge)
    {time : ℝ≥0} (contact : EdgePrecollisionAt context firstEdge secondEdge time) :
    ∃ history : AdmissibleHistory d
        (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) epsilon time,
      restrictTrajectory (composedUnionTrajectory hd positive Lambda Gamma molecules initial) time = history.1 ∧
      section4CausalHistoryGoverning .particleLineCount Lambda Gamma time history
        (molecules.edgeParticlePair firstEdge secondEdge) = true := by
  apply (rawCausalGoverningValue_eq_true_iff_native Lambda Gamma _ _ _).mp
  cases value : rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial) time
      (molecules.edgeParticlePair firstEdge secondEdge) with
  | false => exact (interaction (Or.inr ⟨time, contact, value⟩)).elim
  | true => rfl

/-- Both original noninteraction subcases, hence their exact positive
complement, are independent of the actual reduction-witness choices. -/
theorem edgeInteraction_context_iff
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context context' : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    EdgeInteraction context firstEdge secondEdge ↔ EdgeInteraction context' firstEdge secondEdge := by
  unfold EdgeInteraction EdgeNoninteraction NoOverlap TruncatedOverlap
  simp only [edgePrecollisionAt_context_iff context context']

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
  (indexing : Definition57ExactPaperOAtomIndexing M)

/-- ONE original-input AE set precedes every pair of actual time realizations.
All original O times agree; no first-contact or velocity input is assumed. -/
theorem ae_paperOverlapTime_function_eq :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ first second : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing,
        first.overlapTime = second.overlapTime := by
  have every (atom : Definition57LayerOAtom M) := ae_edgePrecollisionAt_time_unique
    hd positive Lambda Gamma tau (joinedPairMolecules M boundary (indexing.joinedPair atom))
  filter_upwards [ae_all_iff.mpr every] with initial unique
  intro first second
  funext atom
  exact unique atom (first.interaction atom).context (second.interaction atom).context
    (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
    (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
    (first.overlapTime atom) (second.overlapTime atom)
    (first.actualPrecollision atom) (second.actualPrecollision atom)

/-- The total actual PAPER weight agrees with EVERY genuine realization
chosen after the original-input AE quantifier. Its three original factors
and original 1_prec are unchanged. -/
theorem ae_paperWeight_eq_atRealization :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing,
        paperWeight M boundary hd positive Lambda Gamma tau initial indexing =
          paperWeightAtRealization M boundary hd positive Lambda Gamma tau times := by
  filter_upwards [ae_paperOverlapTime_function_eq M boundary hd positive Lambda Gamma tau indexing]
    with initial same
  intro times
  have existsTimes : Nonempty
      (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) := ⟨times⟩
  rw [paperWeight, dite_eq_left existsTimes]
  unfold paperWeightAtRealization
  rw [same (Classical.choice existsTimes) times]

/-- The actual full paper support is EXACTLY the original first-factor
support together with genuine ordered O contacts, on one original-input
conull set. There is no opaque selector-dependent support condition left. -/
theorem ae_paperWeight_ne_zero_iff :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0 ↔
        clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial ≠ 0 ∧
          ∃ times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing,
            Definition57OverlapOrderEvent M times.overlapTime := by
  filter_upwards [ae_paperWeight_eq_atRealization M boundary hd positive Lambda Gamma tau indexing]
    with initial identified
  constructor
  · intro supported
    refine ⟨paperWeight_ne_zero_clusterSupport M boundary hd positive Lambda Gamma tau
      initial indexing supported, ?_⟩
    unfold paperWeight at supported
    split at supported
    next existsTimes =>
      refine ⟨Classical.choice existsTimes, ?_⟩
      have orderNonzero := (mul_ne_zero_iff.mp supported).2
      by_contra noOrder
      exact orderNonzero ((definition57PropositionIndicator_eq_zero_iff _).mpr noOrder)
    next => exact (supported rfl).elim
  · rintro ⟨clusters, times, ordered⟩
    rw [identified times]
    have pairs : (∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57PropositionIndicator
          (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair)) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
    simpa only [paperWeightAtRealization, pairs,
      (definition57PropositionIndicator_eq_one_iff _).mpr ordered, mul_one] using clusters

end
end Boltzmann.HardSphere.Section5ActualAE
