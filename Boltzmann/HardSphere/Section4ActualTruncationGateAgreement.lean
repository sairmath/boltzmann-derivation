module

public import Boltzmann.HardSphere.Section4ActualHistoryGate
public import Boltzmann.HardSphere.AlexanderIncomingCollisionGraph
public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate
public import Boltzmann.HardSphere.AlexanderTruncatedSignedIntegral
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow

/-!
# Agreement of the two actual particle-cap truncation rules

Locked source: arXiv:2408.07818v3, Definition 4.3 and Proposition 4.5,
printed page 35. The causal rule used in the original-domain (4.7) proof
and the collision-word rule used in the physical integral theorem compute
the same particle-cap decision on every regular incoming history.

The comparison preserves each actual collision time, its unordered physical
pair and every particle vertex. Repeated collisions are separate edges.
It includes query zero and collisions at the query, which both rules exclude
from the strict past. Only the particle-line reading is identified.
No equality of the printed atom-count reading or all-time history oracle
is asserted.

The same Alexander exceptional set and stationary fallback make the two
selected whole trajectories pointwise equal. The existing AE consumer then
has exactly the physical T map, finite original fibers and the signed L1
law. Exceptional inputs are retained in the raw fibers; no input-AE equality
is substituted inside an inverse-image sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics MeasureTheory
open scoped NNReal
noncomputable section

/-- The two numerical presentations of the particle-cap graph gate agree
component by component, including the integer Gamma-minus-one branch. -/
theorem section4UnlayeredGraphGate_particle_iff_alexander
    {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    Section4UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second ↔
      AlexanderTruncatedGraphGate graph Lambda Gamma first second := by
  simp only [Section4UnlayeredGraphGate, AlexanderTruncatedGraphGate,
    alexanderClusterExcess_eq_circuitRank, alexanderClusterParticles,
    Fintype.card_subtype]

private def incomingTimeEquivStrictOccurrence
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0} :
    AlexanderIncomingCollisionTime epsilon gamma query ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} where
  toFun time := ⟨⟨time.1, ⟨zero_le, time.2.2.le⟩, time.2.1⟩, time.2.2⟩
  invFun event := ⟨event.1.time, event.1.collisionAt, event.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The literal backward word and the chronological regular-history graph
have the same physical gate. The proof matches actual events, not counts. -/
theorem RegularTrajectoryOn.section4FiniteHistoryGate_iff_actualBackwardWord
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord epsilon gamma query word)
    (Lambda Gamma : ℕ) (first second : Fin N) :
    regular.section4FiniteHistoryGate .particleLineCount Lambda Gamma first second ↔
      AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word)
        Lambda Gamma first second := by
  letI := regular.strictPastCollisionOccurrenceFintype
  let events := actual.exists_eventEquiv.choose.trans incomingTimeEquivStrictOccurrence
  let comparison : FiniteUndirectedMultigraphIso (alexanderCollisionWordGraph word)
      (@strictCollisionEventGraph d N epsilon gamma query inferInstance) := {
    vertexEquiv := Equiv.refl (Fin N)
    edgeEquiv := events
    endpoints_map := by
      intro edge
      obtain ⟨i, j, normal, pair, collision⟩ := actual.exists_eventEquiv.choose_spec edge
      change (events edge).1.particlePair =
        Sym2.map (Equiv.refl (Fin N)) ((alexanderCollisionWordGraph word).endpoints edge)
      rw [(events edge).1.particlePair_eq_of_collisionAtPair collision, pair]
      rfl }
  have transported := section4UnlayeredGraphGate_iso_iff
    (comparison.trans regular.strictPastCollisionEventGraphIso)
    .particleLineCount Lambda Gamma first second
  exact transported.symm.trans
    (section4UnlayeredGraphGate_particle_iff_alexander _ Lambda Gamma first second)

/-- Both actual history Booleans agree at every regular query, with no
positive-time or terminal-noncollision restriction and no chosen reduction. -/
theorem section4CausalHistoryGoverning_eq_alexander_of_regular
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning .particleLineCount Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair =
      alexanderTruncatedHistoryGoverningProperty Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair := by
  have finite : (collisionTimes epsilon gamma ∩ Set.Iio query).Finite :=
    regular.collisionTimesFinite.subset (fun time member =>
      ⟨member.1, le_of_lt (show time < query from member.2)⟩)
  obtain ⟨word, actual, _length⟩ := exists_actualBackwardCollisionWord_of_finite query finite
  apply Bool.eq_iff_iff.mpr
  rw [section4CausalHistoryGoverning_actual_iff regular]
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      have different : first ≠ second := by simpa only [Sym2.mk_isDiag_iff] using distinct
      change regular.section4FiniteHistoryGate .particleLineCount Lambda Gamma first second ↔
        alexanderTruncatedHistoryGoverningProperty Lambda Gamma query
          (admissibleHistoryOfTrajectory gamma regular.admissible query)
          (distinctParticlePair first second different) = true
      exact (regular.section4FiniteHistoryGate_iff_actualBackwardWord actual
        Lambda Gamma first second).trans
        (alexanderTruncatedHistoryGoverningProperty_eq_true_iff regular.admissible actual
          first second different).symm

private def causalCertificateAsAlexander
    {d N Lambda Gamma : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (outside : initial ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    ModifiedDynamicsCertificate epsilon
      (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) initial where
  dimension_at_least_two := source.dimension_at_least_two
  diameter_positive := source.diameter_positive
  trajectory := source.trajectory
  admissible := source.admissible
  initial := source.initial
  collision_iff_enabled := by
    intro time pair
    have same := section4CausalHistoryGoverning_eq_alexander_of_regular
      (source.regularTrajectoryOn_of_notMem_exceptional outside time) Lambda Gamma pair
    simpa only [ModifiedCollisionEnabledAt, same] using source.collision_iff_enabled time pair
  freeFlight := by
    intro particle time disabled
    apply source.freeFlight particle time
    rintro ⟨partner, different, enabled⟩
    apply disabled
    refine ⟨partner, different, ?_⟩
    have same := section4CausalHistoryGoverning_eq_alexander_of_regular
      (source.regularTrajectoryOn_of_notMem_exceptional outside time) Lambda Gamma
      (distinctParticlePair particle partner different)
    simpa only [ModifiedCollisionEnabledAt, same] using enabled

/-- The actual selected representatives are identical as WHOLE trajectories.
On the common exceptional set both have the same stationary fallback; only
off that set are certificates compared through their proved regular gates. -/
theorem section4Causal_trajectory_eq_alexanderTruncated
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    (alexanderModifiedDynamicsRegularRealization (N := N) hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory =
      (alexanderTruncatedHistoryRegularRealization hd positive Lambda Gamma).trajectory := by
  let source := alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  let target := alexanderTruncatedHistoryRegularRealization (N := N) hd positive Lambda Gamma
  funext initial
  by_cases outside : initial ∉ alexanderDynamicalExceptionalSet d N epsilon
  · change source.trajectory initial = target.trajectory initial
    rw [ModifiedDynamicsRegularRealization.trajectory,
      source.extendTrajectory_eq_certificate _ outside,
      ModifiedDynamicsRegularRealization.trajectory,
      target.extendTrajectory_eq_certificate _ outside]
    exact target.trajectory_unique initial outside
      (causalCertificateAsAlexander (source.certificate initial outside) outside)
  · have exceptional := not_not.mp outside
    change source.trajectory initial = target.trajectory initial
    simp only [ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory,
      show initial ∈ source.exceptional from exceptional,
      show initial ∈ target.exceptional from exceptional, dite_eq_left]

/-- Fixed-time pointwise readback retains every original input and output,
so the literal preimage carriers and arbitrary weighted sums can be rewritten. -/
theorem section4Causal_flowMap_eq_alexanderTruncated
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) :
    (alexanderModifiedDynamicsRegularRealization (N := N) hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query =
      (alexanderTruncatedHistoryRegularRealization hd positive Lambda Gamma).flowMap query := by
  funext initial
  exact congrFun (congrFun
    (section4Causal_trajectory_eq_alexanderTruncated (N := N) hd positive Lambda Gamma)
    initial) query

/-- The genuine causal T selection in the existing AE interface consumed
by the original-domain (4.7) theorem, without a semantic reduction oracle. -/
def section4ActualTruncatedAERealization
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ModifiedDynamicsAERealization (d := d) (N := N) epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) where
  exceptional := alexanderDynamicalExceptionalSet d N epsilon
  exceptional_null := volume_alexanderDynamicalExceptionalSet positive
  certificate := (alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).certificate

/-- The required finite-history input for (4.7) is constructed on the SAME
exceptional complement, before any choice of horizon. -/
theorem section4ActualTruncatedAERealization_finiteCollisions
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Configuration d N)
    (outside : initial ∉ (section4ActualTruncatedAERealization hd positive Lambda Gamma).exceptional)
    (query : ℝ≥0) :
    (collisionTimesUpTo epsilon
      ((section4ActualTruncatedAERealization hd positive Lambda Gamma).certificate
        initial outside).trajectory query).Finite :=
  ((section4ActualTruncatedAERealization hd positive Lambda Gamma).certificate
    initial outside).regularTrajectoryOn_of_notMem_exceptional outside query |>.collisionTimesFinite

/-- The AE consumer's actual raw map is pointwise the same map as the
physical truncated L1 producer, including the exceptional stationary values. -/
theorem section4ActualTruncatedAERealization_flowMap_eq
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) :
    (section4ActualTruncatedAERealization (N := N) hd positive Lambda Gamma).flowMap query =
      (alexanderTruncatedHistoryRegularRealization hd positive Lambda Gamma).flowMap query := by
  calc
    _ = (alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query := by
      funext initial
      by_cases exceptional : initial ∈ alexanderDynamicalExceptionalSet d N epsilon
      · simp only [ModifiedDynamicsAERealization.flowMap,
          ModifiedDynamicsAERealization.flowMapWithFallback,
          ModifiedDynamicsRegularRealization.flowMap,
          ModifiedDynamicsRegularRealization.trajectory,
          ModifiedDynamicsRegularRealization.extendTrajectory,
          section4ActualTruncatedAERealization, alexanderModifiedDynamicsRegularRealization,
          exceptional, not_true_eq_false, dite_false, dite_eq_left]
      · simp only [ModifiedDynamicsAERealization.flowMap,
          ModifiedDynamicsAERealization.flowMapWithFallback,
          ModifiedDynamicsRegularRealization.flowMap,
          ModifiedDynamicsRegularRealization.trajectory,
          ModifiedDynamicsRegularRealization.extendTrajectory,
          section4ActualTruncatedAERealization, alexanderModifiedDynamicsRegularRealization,
          exceptional, not_false_eq_true, dite_eq_right, dite_eq_left]
    _ = _ := section4Causal_flowMap_eq_alexanderTruncated hd positive Lambda Gamma query

/-- Pointwise equality of the literal all-preimage sums for every density.
This uses exact equality of selected maps, not an input-AE substitution. -/
theorem section4ActualTruncatedAERealization_rawFiber_sum_eq
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (output : Configuration d N)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (density : Configuration d N → E) :
    (∑' initial : (section4ActualTruncatedAERealization hd positive Lambda Gamma).Preimage query output,
      density initial.1) =
      ∑' initial : {initial //
        (alexanderTruncatedHistoryRegularRealization hd positive Lambda Gamma).flowMap query initial = output},
        density initial.1 := by
  change (∑' initial : {initial //
    (section4ActualTruncatedAERealization hd positive Lambda Gamma).flowMap query initial = output},
    density initial.1) = _
  rw [section4ActualTruncatedAERealization_flowMap_eq]

/-- Every original raw fiber is finite, including exceptional inputs.
The actual backward-collision bound supplies this fact without a premise. -/
theorem section4ActualTruncatedAERealization_finiteFiber
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (output : Configuration d N) :
    {initial | (section4ActualTruncatedAERealization hd positive Lambda Gamma).flowMap
      query initial = output}.Finite := by
  rw [section4ActualTruncatedAERealization_flowMap_eq]
  exact finite_fiber_alexanderModifiedFlow hd positive
    (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) query output

/-- The unchanged AE operator consumer receives real fiber summability
for every density, without assuming integrability or a convergent sum. -/
theorem section4ActualTruncatedAERealization_fiberSummable
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (density : Configuration d N → ℝ) :
    (section4ActualTruncatedAERealization hd positive Lambda Gamma).FiberSummable query density := by
  intro output
  exact (section4ActualTruncatedAERealization_finiteFiber hd positive
    Lambda Gamma query output).summable density

/-- The actual causal T operator inherits the proved physical signed L1
law. Input integrability is the only analytic premise, and all initial
overlaps and all raw preimages remain in the original ambient space. -/
theorem section4Causal_integrable_integral_flowOperatorReal
    {d N Lambda Gamma : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Configuration d N → ℝ) (integrable : Integrable density volume) :
    Integrable ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query density) volume ∧
      (∫ output, (alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query density output) =
        ∫ initial, density initial := by
  simpa only [ModifiedDynamicsRegularRealization.flowOperatorReal,
    section4Causal_flowMap_eq_alexanderTruncated] using
    integrable_integral_alexanderTruncatedHistoryFlowOperatorReal hd positive capPositive
      query density integrable

end
end Boltzmann.HardSphere
