module

public import Boltzmann.Molecule.Definition317GeometricPrefixBoundaryRigidity

/-!
# Geometric absorption after a complete actual C-history

Every admissible extension of the SAME closed full history still contains
all original collision events strictly before every later query. Injecting
those literal events into an arbitrary geometric candidate forces its
retained subset to exhaust the ambient finite atom carrier. Consequently
the original geometric governing rule cannot enable any further atom.
No restriction is placed on the extension after the original horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317FullHistoryAbsorption
open Classical Boltzmann.HardSphere Definition317RelativePrefixEvents
open scoped NNReal
noncomputable section

private theorem actual_event_before_horizon
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : ambient.incidence.Atom) :
    whole.events.eventTime atom < associatedTransportTime ambient tau.1 := by
  have upper := (domain.1 atom).2
  change (whole.events.eventTime atom : ℝ) +
      ((ambient.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) <
      ((ambient.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at upper
  have layerBound : ((ambient.layers.atomLayer atom).1 : ℝ) ≤ ambient.layers.bounds.ellHi := by
    exact_mod_cast (ambient.layers.atomLayer atom).le_upper
  have multiplied := mul_le_mul_of_nonneg_right layerBound (NNReal.coe_nonneg tau.1)
  apply NNReal.coe_lt_coe.mp
  change (whole.events.eventTime atom : ℝ) <
    ((ambient.layers.bounds.ellHi - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ)
  rw [Nat.cast_add, Nat.cast_sub ambient.layers.bounds.nonempty, Nat.cast_one]
  nlinarith [upper, multiplied]

/-- Any admissible extension agreeing with the entire original closed
C-history has only FULL relative geometric witnesses at or after that
history's terminal time. The extension's future is otherwise arbitrary. -/
theorem completed_eq_univ_of_full_actual_history
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma delta : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (admissible : AdmissibleTrajectory epsilon delta)
    (same : TrajectoryPrefixEquivalent (associatedTransportTime ambient tau.1) gamma delta)
    (after : associatedTransportTime ambient tau.1 ≤ query)
    {completed : AtomSubmolecule ambient}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
      (restrictTrajectory delta query) completed) : completed = Finset.univ := by
  rcases geometry with zero | ⟨candidate, ⟨relative⟩⟩
  · have positive := (associatedTransportTime_pos_of_positiveLayerWidth ambient tau).trans_le after
    exact False.elim ((ne_of_gt positive) zero.1)
  · let actualEvent (atom : ambient.incidence.Atom) :
        {event : CollisionOccurrenceOn epsilon delta query // event.time < query} := by
      let event := whole.events.collisionEquiv ⟨atom, onlyC atom⟩
      have timeEq : event.time = whole.events.eventTime atom :=
        (whole.events.collision_time ⟨atom, onlyC atom⟩).symm
      have inside : event.time < associatedTransportTime ambient tau.1 :=
        timeEq ▸ actual_event_before_horizon whole domain atom
      have collision : CollisionAt epsilon delta event.time := by
        obtain ⟨first, second, normal, occurred⟩ := event.collisionAt
        exact ⟨first, second, normal,
          (same.collisionAtPair_iff_of_lt inside epsilon first second normal).mp occurred⟩
      exact ⟨⟨event.time, ⟨zero_le, (inside.trans_le after).le⟩, collision⟩, inside.trans_le after⟩
    have injective : Function.Injective actualEvent := by
      intro first second equal
      have timeEq := congrArg (fun event :
        {event : CollisionOccurrenceOn epsilon delta query // event.time < query} => event.1.time) equal
      have eventEq : whole.events.collisionEquiv ⟨first, onlyC first⟩ =
          whole.events.collisionEquiv ⟨second, onlyC second⟩ := Subtype.ext timeEq
      exact congrArg Subtype.val (whole.events.collisionEquiv.injective eventEq)
    let retained := (atomEquivStrictPast admissible relative).symm ∘ actualEvent
    have retainedInjective : Function.Injective retained :=
      (atomEquivStrictPast admissible relative).symm.injective.comp injective
    have lower := Fintype.card_le_of_injective retained retainedInjective
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ completed)
    simpa only [Finset.card_univ, Fintype.card_coe] using lower

/-- Once a full actual strict-domain history is fixed, the true geometric
governing rule rejects every pair at every later query on EVERY admissible
extension of that closed history. No extension dynamics is assumed. -/
theorem geometricGoverning_false_after_full_actual_history
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma delta : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (admissible : AdmissibleTrajectory epsilon delta)
    (same : TrajectoryPrefixEquivalent (associatedTransportTime ambient tau.1) gamma delta)
    (after : associatedTransportTime ambient tau.1 ≤ query)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon query)
    (historyEq : history.1 = restrictTrajectory delta query)
    (pair : DistinctParticlePair ambient.incidence.lineCount) :
    definition317GeometricGoverning tau.1 labels query history pair = false := by
  apply (definition317GeometricGoverning_eq_false_iff tau.1 labels query history pair).mpr
  intro completed geometry
  rw [historyEq] at geometry
  have full := completed_eq_univ_of_full_actual_history whole onlyC domain admissible same after geometry
  rintro ⟨atom, ready, _pairOn⟩
  exact ready.2.1 (full ▸ Finset.mem_univ atom)

end
end Boltzmann.Molecule.Definition317FullHistoryAbsorption
