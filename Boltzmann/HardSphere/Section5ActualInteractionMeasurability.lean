module

public import Boltzmann.HardSphere.Section5ActualPairGateMeasurability
public import Boltzmann.HardSphere.Section5ActualOverlapMeasurability
public import Boltzmann.HardSphere.Section5TopologicalPaperTimeChoice

/-!
# Measurability of the original actual truncated and positive interactions

The original non-strict contact reader tests the SAME composed-prefix
truncation Boolean at its actual contact. The original no-overlap/truncated
disjunction and its positive complement are retained without modification.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The exact original truncated-overlap event is null measurable on the
actual two BODY supports, with no supplied contact-time or guard oracle. -/
theorem nullMeasurableSet_actualEdgeTruncatedOverlap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    NullMeasurableSet {initial | ∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      TruncatedOverlap context firstEdge secondEdge} volume := by
  obtain ⟨query, measurableQuery, reads⟩ :=
    exists_measurable_actualEdgeContact_query hd positive Lambda Gamma tau molecules firstEdge secondEdge
  have contact := nullMeasurableSet_actualEdgePrecollisionAt hd positive Lambda Gamma capPositive tau
    molecules firstEdge secondEdge query measurableQuery
  have accepts := nullMeasurableSet_actualPairRawGate hd positive Lambda Gamma capPositive tau
    molecules firstEdge secondEdge query measurableQuery
  apply (contact.inter accepts.compl).congr
  filter_upwards [reads] with initial reads
  apply propext
  change ((∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
    EdgePrecollisionAt context firstEdge secondEdge (query initial)) ∧
    ¬ (∃ _context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      query initial ≤ tau.1 ∧ rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
        (composedUnionTrajectory hd positive Lambda Gamma molecules initial) (query initial)
        (molecules.edgeParticlePair firstEdge secondEdge) = true)) ↔ _
  constructor
  · rintro ⟨⟨context, contact⟩, rejected⟩
    refine ⟨context, query initial, contact, ?_⟩
    cases value : rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial) (query initial)
      (molecules.edgeParticlePair firstEdge secondEdge) with
    | false => rfl
    | true => exact (rejected ⟨context, contact.1.2, value⟩).elim
  · rintro ⟨context, time, contact, rejected⟩
    have same := reads context time contact
    rw [same]
    refine ⟨⟨context, contact⟩, ?_⟩
    rintro ⟨_other, _bounded, accepted⟩
    rw [rejected] at accepted
    contradiction

/-- Remark 5.4's original positive interaction is null measurable. -/
theorem nullMeasurableSet_actualEdgeInteraction
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    NullMeasurableSet {initial | ∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      EdgeInteraction context firstEdge secondEdge} volume := by
  have overlap := nullMeasurableSet_actualEdgeOverlap hd positive Lambda Gamma capPositive tau molecules firstEdge secondEdge
  have truncated := nullMeasurableSet_actualEdgeTruncatedOverlap hd positive Lambda Gamma capPositive tau molecules firstEdge secondEdge
  apply (overlap.inter truncated.compl).congr
  apply Filter.Eventually.of_forall
  intro initial
  apply propext
  change ((∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
    ∃ time, EdgePrecollisionAt context firstEdge secondEdge time) ∧
    ¬ (∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      TruncatedOverlap context firstEdge secondEdge)) ↔ _
  constructor
  · rintro ⟨⟨context, time, contact⟩, notTruncated⟩
    refine ⟨context, ?_⟩
    rintro (noOverlap | truncated)
    · exact noOverlap time contact
    · exact notTruncated ⟨context, truncated⟩
  · rintro ⟨context, interaction⟩
    obtain ⟨time, contact⟩ := interaction.naturalOverlap
    refine ⟨⟨context, time, contact⟩, ?_⟩
    rintro ⟨other, time, otherContact, rejected⟩
    exact interaction (Or.inr ⟨time,
      (edgePrecollisionAt_context_iff other context firstEdge secondEdge time).mp otherContact, rejected⟩)

/-- Every literal joined-pair factor in the actual full paper weight is
null measurable on the original full physical input. -/
theorem nullMeasurableSet_actualJoinedPairInteraction
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    NullMeasurableSet {initial | JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau.1 initial pair} volume := by
  apply (nullMeasurableSet_actualEdgeInteraction hd positive Lambda Gamma capPositive tau
    (joinedPairMolecules M boundary pair) (boundary.joinedPair pair).firstEdge
      (boundary.joinedPair pair).secondEdge).congr
  apply Filter.Eventually.of_forall
  intro initial
  apply propext
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨⟨context, interaction⟩⟩
  · rintro ⟨witness⟩
    exact ⟨witness.context, witness.interaction⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
