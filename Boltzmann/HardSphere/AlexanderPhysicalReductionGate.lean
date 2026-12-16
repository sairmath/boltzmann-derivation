module

public import Boltzmann.HardSphere.AlexanderSourceComponentGate
public import Boltzmann.HardSphere.AlexanderClosedReductionGraphIso
public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate
public import Boltzmann.HardSphere.AlexanderModifiedCollisionCrossing

/-!
# Source truncation gates determined by genuine physical reductions

A genuine C-reduction supplies its actual physical particle labeling.
Its exact component gate is transported through the proved particle/event
graph isomorphism to the incoming physical history. The finite collision
word is CONSTRUCTED from the reduction's event equivalence, not assumed.

The comparison retains an explicit law relating the CLOSED reduction
events to the STRICT incoming observation. Thus a terminal collision is
not silently removed. At a collision-free terminal these observations
can be the same. Two genuine reductions with the same actual event carrier
give identical gates without requiring arbitrary layer/link completions
to be isomorphic. Discreteness at an actual terminal collision constructs
the comparison observation, while a noncollision terminal needs no shift.
Thus the final same-horizon uniqueness has no gap or event-law premise.
No oracle soundness or reduction existence is inferred.
Only the particle-line-count reading of equation (4.2) is compared.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

/-- Every closed event prefix of an admissible trajectory has an exact
incoming observation. At a terminal collision use its genuine discrete
right gap; otherwise retain the same time. No global finiteness is needed. -/
theorem AdmissibleTrajectory.alexander_exists_incomingEventHorizon
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (T : ℝ≥0) :
    ∃ S : ℝ≥0, T ≤ S ∧ ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ T) := by
  by_cases terminalEvent : CollisionAt ε γ T
  · obtain ⟨S, after, free⟩ := admissible.exists_collisionFree_right_interval terminalEvent
    refine ⟨S, after.le, fun t collision => ⟨?_, fun within => within.trans_lt after⟩⟩
    intro before
    by_contra outside
    exact free t ⟨lt_of_not_ge outside, before.le⟩ collision
  · refine ⟨T, le_rfl, fun t collision => ⟨le_of_lt, ?_⟩⟩
    exact fun within => lt_of_le_of_ne within (fun same => terminalEvent (same ▸ collision))

end Boltzmann.HardSphere

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ S : ℝ≥0}

/-- The existing positive source view, labeled by the PROVED physical
particle bijection of this very reduction. -/
def alexanderPositivePrefixView
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ) :
    Definition43PositiveCMoleculePrefixView N where
  data := data
  wellFormed := reduction.moleculeWellFormed
  isCMolecule := hC
  particleLabelEquiv := reduction.lineParticleEquiv admissible

/-- Source labels are actual owners, not a cardinality-based relabeling. -/
theorem alexanderPositivePrefixView_particle
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ)
    (line : data.incidence.Line) :
    (reduction.alexanderPositivePrefixView hC admissible).particleLabelEquiv line =
      reduction.lineParticle line := rfl

/-- Both source branches coincide with the actual incoming particle/event
graph under the explicit closed-to-incoming event identity. -/
theorem alexander_orderedGate_iff_closedIncomingGraph
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (Lambda Gamma : ℕ) (first second : Fin N) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    Definition43OrderedClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (reduction.alexanderPositivePrefixView hC admissible)) first second ↔
      AlexanderTruncatedGraphGate (alexanderIncomingCollisionGraph ε γ S)
        Lambda Gamma first second := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  refine ((reduction.alexanderPositivePrefixView hC admissible).alexander_orderedGate_iff_cGraph
    Lambda Gamma first second).trans ?_
  change AlexanderTruncatedGraphGate
    (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
    Lambda Gamma ((reduction.lineParticleEquiv admissible).symm first)
    ((reduction.lineParticleEquiv admissible).symm second) ↔ _
  have transport := alexanderTruncatedGraphGate_iff_of_iso
    (reduction.closedIncomingCollisionGraphIso admissible exactTimes) Lambda Gamma
    ((reduction.lineParticleEquiv admissible).symm first)
    ((reduction.lineParticleEquiv admissible).symm second)
  change _ ↔ AlexanderTruncatedGraphGate (alexanderIncomingCollisionGraph ε γ S) Lambda Gamma
    ((reduction.lineParticleEquiv admissible) ((reduction.lineParticleEquiv admissible).symm first))
    ((reduction.lineParticleEquiv admissible) ((reduction.lineParticleEquiv admissible).symm second))
    at transport
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at transport
  exact transport

/-- Construct the actual incoming word and compare with the history gate.
Neither a word nor finite collision count nor semantic oracle is a premise. -/
theorem alexander_orderedGate_iff_history
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (Lambda Gamma : ℕ) (first second : Fin N) (different : first ≠ second) :
    Definition43OrderedClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (reduction.alexanderPositivePrefixView hC admissible)) first second ↔
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma S
        (admissibleHistoryOfTrajectory γ admissible S)
        (distinctParticlePair first second different) = true := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  have finite : (collisionTimes ε γ ∩ Set.Iio S).Finite := by
    exact @Set.toFinite ℝ≥0 (collisionTimes ε γ ∩ Set.Iio S)
      (@Finite.of_fintype (AlexanderIncomingCollisionTime ε γ S) inferInstance)
  obtain ⟨word, actual, _count⟩ := exists_actualBackwardCollisionWord_of_finite S finite
  exact (reduction.alexander_orderedGate_iff_closedIncomingGraph hC admissible exactTimes
    Lambda Gamma first second).trans
      ((alexanderTruncatedHistoryGoverningProperty_eq_true_iff admissible actual
        first second different).trans
          (alexanderTruncatedGraphGate_iff_of_iso actual.incomingCollisionGraphIso
            Lambda Gamma first second)).symm

/-- The comparison is on the original unordered pair carrier; exchanging
the presentation of a pair changes neither side. -/
theorem alexander_clusterGate_iff_history
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N) :
    Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (reduction.alexanderPositivePrefixView hC admissible)) pair ↔
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma S
        (admissibleHistoryOfTrajectory γ admissible S) pair = true := by
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      have different : first ≠ second := by
        simpa only [Sym2.mk_isDiag_iff] using distinct
      exact reduction.alexander_orderedGate_iff_history hC admissible exactTimes
        Lambda Gamma first second different

/-- At a collision-free terminal the SAME source reduction and SAME
incoming history give exactly the same unordered governing predicate. -/
theorem alexander_clusterGate_iff_history_at_terminal
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N) :
    Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (reduction.alexanderPositivePrefixView hC admissible)) pair ↔
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma (reductionHorizon data τ)
        (admissibleHistoryOfTrajectory γ admissible (reductionHorizon data τ)) pair = true := by
  apply reduction.alexander_clusterGate_iff_history hC admissible _ Lambda Gamma pair
  intro t collision
  exact ⟨le_of_lt, fun within => lt_of_le_of_ne within (fun same => terminalFree (same ▸ collision))⟩

/-- Gates agree for any two genuine C-reductions of the same physical
event carrier, even when their arbitrary completion data differ. This is
predicate uniqueness, not an unproved full molecule isomorphism. -/
theorem alexander_clusterGate_iff_of_same_physical_events
    {other : MoleculeData} {otherTau : ℝ≥0}
    (firstReduction : TopologicalReduction data ε γ τ)
    (secondReduction : TopologicalReduction other ε γ otherTau)
    (firstC : data.IsCMolecule) (secondC : other.IsCMolecule)
    (admissible : AdmissibleTrajectory ε γ)
    (firstTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (secondTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon other otherTau))
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N) :
    Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (firstReduction.alexanderPositivePrefixView firstC admissible)) pair ↔
      Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (secondReduction.alexanderPositivePrefixView secondC admissible)) pair :=
  (firstReduction.alexander_clusterGate_iff_history firstC admissible firstTimes
    Lambda Gamma pair).trans
      (secondReduction.alexander_clusterGate_iff_history secondC admissible secondTimes
        Lambda Gamma pair).symm

/-- A genuine reduction constructs the observation on which its source
component predicate is exactly the actual history predicate. All pairs and
all thresholds share this one observation; no event law is assumed. -/
theorem alexander_exists_historyGate_comparison
    (reduction : TopologicalReduction data ε γ τ)
    (hC : data.IsCMolecule) (admissible : AdmissibleTrajectory ε γ) :
    ∃ S : ℝ≥0, reductionHorizon data τ ≤ S ∧
      ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
        Definition43ClusterGate .particleLineCount Lambda Gamma
            (.positiveLayers (reduction.alexanderPositivePrefixView hC admissible)) pair ↔
          alexanderTruncatedHistoryGoverningProperty Lambda Gamma S
            (admissibleHistoryOfTrajectory γ admissible S) pair = true := by
  obtain ⟨S, later, exactTimes⟩ :=
    admissible.alexander_exists_incomingEventHorizon (reductionHorizon data τ)
  exact ⟨S, later, fun Lambda Gamma pair =>
    reduction.alexander_clusterGate_iff_history hC admissible exactTimes Lambda Gamma pair⟩

/-- Any two actual C-reductions at the same CLOSED horizon have identical
physical component gates, including terminal collisions and time zero.
The needed observation is derived, not a new gap or finite-count premise. -/
theorem alexander_clusterGate_iff_of_same_horizon
    {other : MoleculeData} {otherTau : ℝ≥0}
    (firstReduction : TopologicalReduction data ε γ τ)
    (secondReduction : TopologicalReduction other ε γ otherTau)
    (firstC : data.IsCMolecule) (secondC : other.IsCMolecule)
    (admissible : AdmissibleTrajectory ε γ)
    (sameHorizon : reductionHorizon data τ = reductionHorizon other otherTau)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N) :
    Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (firstReduction.alexanderPositivePrefixView firstC admissible)) pair ↔
      Definition43ClusterGate .particleLineCount Lambda Gamma
        (.positiveLayers (secondReduction.alexanderPositivePrefixView secondC admissible)) pair := by
  obtain ⟨S, _later, exactTimes⟩ :=
    admissible.alexander_exists_incomingEventHorizon (reductionHorizon data τ)
  exact firstReduction.alexander_clusterGate_iff_of_same_physical_events secondReduction
    firstC secondC admissible exactTimes
    (fun t collision => by rw [← sameHorizon]; exact exactTimes t collision) Lambda Gamma pair

end Boltzmann.Molecule.TopologicalReduction
