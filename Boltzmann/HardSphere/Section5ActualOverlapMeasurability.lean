module

public import Boltzmann.HardSphere.Section5ActualEdgeContactMeasurability
public import Boltzmann.HardSphere.Section5TopologicalInteractionTimeRigidity

/-!
# Measurability of the original actual overlap and no-overlap events

Existing independent-bottom genericity separates the two original edge
velocities. The measurable non-strict contact reader then reads every
actual contact on one ambient conull set. Existence over arbitrary contact
times reduces to the already proved measurable-query contact event.
The complementary no-overlap clause retains both original BODY witnesses.
The truncation-guard clause is not identified with no-overlap.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Set Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- One measurable query reads every actual contact of the fixed original
edge pair on one ambient conull set, before all reduction witnesses. -/
theorem exists_measurable_actualEdgeContact_query
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    ∃ query : Definition51FullConfiguration d N → ℝ≥0, Measurable query ∧
      ∀ᵐ initial ∂(volume : Measure (Definition51FullConfiguration d N)),
        ∀ (context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial) (time : ℝ≥0),
          EdgePrecollisionAt context firstEdge secondEdge time → query initial = time := by
  obtain ⟨firstPhases, _firstTimes, firstMeasurable, _firstTimesMeasurable, firstReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.first
  obtain ⟨secondPhases, _secondTimes, secondMeasurable, _secondTimesMeasurable, secondReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.second
  obtain ⟨reader, measurableReader, reads⟩ := exists_measurable_affinePrecollision_time hd positive
  refine ⟨fun initial => reader (firstPhases initial firstEdge, secondPhases initial secondEdge),
    measurableReader.comp (((measurable_pi_apply firstEdge).comp firstMeasurable).prodMk
      ((measurable_pi_apply secondEdge).comp secondMeasurable)), ?_⟩
  filter_upwards [ae_disjointWitnesses_all_edge_virtualVelocities_ne
    hd positive Lambda Gamma tau.1 molecules] with initial different
  intro context time contact
  have precollision := ((edgePrecollisionAt_iff_originalCoordinates context firstEdge secondEdge time).mp contact).2.2.2
  have unequal := different context.firstReduction context.secondReduction firstEdge secondEdge
  dsimp only [EdgeContext.firstEdgePiece, EdgeContext.secondEdgePiece] at precollision
  rw [← (firstReads initial context.firstReduction).1 firstEdge,
    ← (secondReads initial context.secondReduction).1 secondEdge] at precollision unequal
  exact reads _ _ time unequal precollision

/-- Literal existence of an actual contact time on the two original
complete edge carriers is null measurable, with no supplied time choice. -/
theorem nullMeasurableSet_actualEdgeOverlap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    NullMeasurableSet {initial | ∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      ∃ time, EdgePrecollisionAt context firstEdge secondEdge time} volume := by
  obtain ⟨query, queryMeasurable, reads⟩ :=
    exists_measurable_actualEdgeContact_query hd positive Lambda Gamma tau molecules firstEdge secondEdge
  apply (nullMeasurableSet_actualEdgePrecollisionAt hd positive Lambda Gamma capPositive tau
    molecules firstEdge secondEdge query queryMeasurable).congr
  filter_upwards [reads] with initial reads
  apply propext
  constructor
  · rintro ⟨context, contact⟩
    exact ⟨context, query initial, contact⟩
  · rintro ⟨context, time, contact⟩
    exact ⟨context, (reads context time contact).symm ▸ contact⟩

/-- The original Definition 5.3 no-overlap clause on its two actual BODY
supports is null measurable; absent reductions do not count as witnesses. -/
theorem nullMeasurableSet_actualEdgeNoOverlap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    NullMeasurableSet {initial | ∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      NoOverlap context firstEdge secondEdge} volume := by
  have first := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.first
  have second := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.second
  have overlap := nullMeasurableSet_actualEdgeOverlap hd positive Lambda Gamma capPositive tau molecules firstEdge secondEdge
  apply ((first.inter second).inter overlap.compl).congr
  apply Filter.Eventually.of_forall
  intro initial
  apply propext
  change ((actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.first initial ∧
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.second initial) ∧
    ¬ (∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      ∃ time, EdgePrecollisionAt context firstEdge secondEdge time)) ↔ _
  constructor
  · rintro ⟨⟨⟨firstWitness⟩, ⟨secondWitness⟩⟩, absent⟩
    refine ⟨⟨firstWitness, secondWitness⟩, ?_⟩
    intro time contact
    exact absent ⟨⟨firstWitness, secondWitness⟩, time, contact⟩
  · rintro ⟨context, absent⟩
    refine ⟨⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩, ?_⟩
    rintro ⟨other, time, contact⟩
    exact absent time ((edgePrecollisionAt_context_iff context other firstEdge secondEdge time).mpr contact)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
