import Boltzmann.Molecule.Section5LayerCutActualCollision
import Boltzmann.Molecule.Definition73AssembledLocalDomain
import Boltzmann.Molecule.Section5ReductionFiniteHistory
import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility
import Boltzmann.HardSphere.Section5ActualTrajectoryRestart

/-!
# Genuine regular local trajectories on the actual layer-cut particles

Locked source: the middle dynamics in (5.94), printed pp.58--59 of
arXiv:2408.07818v3. The literal original path is restarted at the actual
layer boundary, cut at the actual duration, and freely continued with its
incoming endpoint value. Its restriction uses the native complete
occurring-line carrier and the reduction's derived physical particle chart.

The whole actual strict time domain excludes collisions on the restart
grid. The genuine collision equivalence places every interior-layer
collision pair in the actual cut carrier, so the restricted continuation
satisfies global admissibility and has finite collisions. No candidate
admissibility, isolation or selected-flow identity is supplied. Original
global admissibility remains explicit; a reduction alone is only local.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction.Section5LocalLayerTrajectory
open Boltzmann.HardSphere MoleculeData.Section5LayerCutGoverning
open scoped NNReal
noncomputable section

private theorem subsystem_collision_restrict
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (embedding : Fin K ↪ Fin N)
    {time : ℝ≥0} {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time
      (embedding first) (embedding second) normal) :
    CollisionAtPair epsilon (fun t i => gamma t (embedding i))
      time first second normal := by
  refine ⟨?_, ?_, collision.outgoing⟩
  · exact ⟨fun equal => collision.precollisional.1 (congrArg embedding equal),
      collision.precollisional.2⟩
  · refine ⟨fun equal => collision.discontinuities.distinct (congrArg embedding equal),
      collision.discontinuities.first, collision.discontinuities.second, ?_⟩
    intro particle
    change VelocityDiscontinuousAt gamma (embedding particle) time ↔ _
    rw [collision.discontinuities.only]
    exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff

private theorem subsystem_collision_reflect
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (time : ℝ≥0) (first second : Fin K)
    (collision : ∃ normal : Velocity d,
      CollisionAtPair epsilon (fun t i => gamma t (embedding i))
        time first second normal) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon gamma time (embedding first) (embedding second) normal := by
  obtain ⟨normal, localCollision⟩ := collision
  have firstJump : VelocityDiscontinuousAt gamma (embedding first) time :=
    localCollision.discontinuities.first
  have secondJump : VelocityDiscontinuousAt gamma (embedding second) time :=
    localCollision.discontinuities.second
  obtain ⟨i, j, ambientNormal, ambientCollision⟩ :=
    admissible.collisionLaw ⟨embedding first, firstJump⟩
  rcases (ambientCollision.discontinuities.only (embedding first)).mp firstJump
      with fi | fj <;>
    rcases (ambientCollision.discontinuities.only (embedding second)).mp secondJump
      with si | sj
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fi.trans si.symm))).elim
  · subst i
    subst j
    exact ⟨ambientNormal, ambientCollision⟩
  · subst i
    subst j
    exact ⟨-ambientNormal, ambientCollision.swap⟩
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fj.trans sj.symm))).elim

private theorem subsystem_continuation_isolated
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (isolated : ∀ time < query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding) :
    ∀ (time : ℝ≥0) (first : Fin K) (other : Fin N) (normal : Velocity d),
      CollisionAtPair epsilon
        (historyFreeContinuation (restrictTrajectory gamma query))
        time (embedding first) other normal → other ∈ Set.range embedding := by
  intro time first other normal collision
  have before : time < query :=
    ((collisionAt_historyFreeContinuation_iff admissible query time).mp
      ⟨embedding first, other, normal, collision⟩).1
  have history : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  have original : CollisionAtPair epsilon gamma time (embedding first) other normal :=
    (history.collisionAtPair_iff_of_lt before epsilon
      (embedding first) other normal).mp collision
  exact isolated time before first other normal original

private theorem subsystem_continuation_regular
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon gamma query).Finite)
    (isolated : ∀ time < query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding) :
    RegularTrajectoryOn epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (embedding particle)) query := by
  let ambient := historyFreeContinuation (restrictTrajectory gamma query)
  let restricted : RawTrajectory d K := fun time particle => ambient time (embedding particle)
  have ambientAdmissible : AdmissibleTrajectory epsilon ambient :=
    admissibleTrajectory_historyFreeContinuation admissible query
  have ambientIsolated := subsystem_continuation_isolated admissible embedding query isolated
  change RegularTrajectoryOn epsilon restricted query
  constructor
  · refine
      { piecewiseAffine := fun particle => ambientAdmissible.piecewiseAffine (embedding particle)
        positionContinuous := fun particle =>
          ambientAdmissible.positionContinuous (embedding particle)
        velocityLeftContinuous := fun particle time =>
          ambientAdmissible.velocityLeftContinuous (embedding particle) time
        discontinuityTimesDiscrete := ?_
        collisionLaw := ?_ }
    · apply ambientAdmissible.discontinuityTimesDiscrete.mono
      rintro time ⟨particle, jump⟩
      exact ⟨embedding particle, jump⟩
    · rintro time ⟨particle, jump⟩
      have ambientJump : VelocityDiscontinuousAt ambient (embedding particle) time := jump
      obtain ⟨first, second, normal, collision⟩ :=
        ambientAdmissible.collisionLaw ⟨embedding particle, ambientJump⟩
      rcases (collision.discontinuities.only (embedding particle)).mp ambientJump
          with firstEq | secondEq
      · rw [← firstEq] at collision
        obtain ⟨other, otherEq⟩ := ambientIsolated time particle second normal collision
        rw [← otherEq] at collision
        exact ⟨particle, other, normal, subsystem_collision_restrict embedding collision⟩
      · have swapped := collision.swap
        rw [← secondEq] at swapped
        obtain ⟨other, otherEq⟩ := ambientIsolated time particle first (-normal) swapped
        rw [← otherEq] at swapped
        exact ⟨particle, other, -normal, subsystem_collision_restrict embedding swapped⟩
  · apply sourceFinite.subset
    rintro time ⟨⟨first, second, normal, collision⟩, bounded⟩
    have ambientJump : VelocityDiscontinuousAt ambient (embedding first) time :=
      collision.discontinuities.first
    have ambientCollision : CollisionAt epsilon ambient time :=
      ambientAdmissible.collisionLaw ⟨embedding first, ambientJump⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff admissible query time).mp
      ambientCollision).2, bounded⟩


variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {gamma : RawTrajectory d data.incidence.lineCount}
  (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
  (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)

include domain in
private theorem event_local_bounds (atom : data.incidence.Atom) :
    (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 <
        r.events.eventTime atom ∧
      r.events.eventTime atom <
        (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
  have bounds := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) domain atom).1
  change (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) <
      (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin ∧
    (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin <
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ) at bounds
  simp only [add_sub_cancel_right] at bounds
  exact_mod_cast bounds

include r domain in
private theorem no_collision_at_grid (grid : ℕ)
    (bounded : (grid : ℝ≥0) * tau.1 ≤ associatedTransportTime data tau.1) :
    ¬ CollisionAt epsilon gamma ((grid : ℝ≥0) * tau.1) := by
  intro collision
  let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
    ⟨(grid : ℝ≥0) * tau.1, ⟨⟨zero_le, bounded⟩, collision⟩⟩
  let atom := r.events.collisionEquiv.symm event
  have atGrid : r.events.eventTime atom.1 = (grid : ℝ≥0) * tau.1 := by
    rw [r.events.collision_time]
    exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
      (associatedTransportTime data tau.1) => event.time)
      (r.events.collisionEquiv.apply_symm_apply event)
  have bounds := event_local_bounds r domain atom.1
  rw [atGrid] at bounds
  have lower : (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo < grid := by
    exact_mod_cast lt_of_mul_lt_mul_right bounds.1 zero_le
  have upper : grid < (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right bounds.2 zero_le
  omega

private theorem layer_finish_bound (layer : AtomLayer data.layers.bounds) :
    tau.1 + ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 ≤
      associatedTransportTime data tau.1 := by
  have indices : layer.1 - data.layers.bounds.ellLo + 1 ≤
      data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1 := by
    have := AtomLayer.le_upper layer
    omega
  have bound : ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 ≤
      associatedTransportTime data tau.1 := by
    unfold associatedTransportTime associatedLayerCount
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast indices) zero_le
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using bound

private theorem event_particles_in_layer
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1))
    (afterLower : ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 < event.time)
    (beforeUpper : event.time < ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1) :
    ∀ particle ∈ event.particlePair,
      particle ∈ Set.range (particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv) := by
  let atom := r.events.collisionEquiv.symm event
  have timeEq : r.events.eventTime atom.1 = event.time := by
    rw [r.events.collision_time]
    exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
      (associatedTransportTime data tau.1) => event.time)
      (r.events.collisionEquiv.apply_symm_apply event)
  have current := atom_layer_eq_of_eventTime_mem_interior data layer r event.time
    afterLower beforeUpper atom.1 timeEq
  have lineRange (line : data.incidence.Line) (onLine : data.incidence.AtomOnLine atom.1 line) :
      r.lineParticleEquiv line ∈
        Set.range (particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv) := by
    have occurs : line ∈ data.layers.linesOccurringAt layer := by
      apply (data.layers.mem_linesOccurringAt layer line).mpr
      rw [← current]
      exact r.moleculeWellFormed.layerWellFormed.atomsWithinLifespans onLine
    exact ⟨labels (data.layerCutLineEquivIdentity layer ⟨line, occurs⟩),
      particleEmbedding_apply_line data r.moleculeWellFormed layer labels r.lineParticleEquiv ⟨line, occurs⟩⟩
  let presentation := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom.1
  obtain ⟨normal, collision⟩ := r.exists_collisionAtPair_incomingPieceParticles presentation atom.2
  rw [timeEq, r.segmentPiece_particle_eq_lineParticle,
    r.segmentPiece_particle_eq_lineParticle] at collision
  have pairEq := event.particlePair_eq_of_collisionAtPair collision
  intro particle member
  rw [pairEq, Sym2.mem_iff] at member
  rcases member with rfl | rfl
  · exact lineRange _ ⟨presentation.bottomFirst,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomFirst_mem).1, rfl⟩
  · exact lineRange _ ⟨presentation.bottomSecond,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomSecond_mem).1, rfl⟩

include domain in
/-- A genuine actual layer has a globally admissible finite local candidate
with exactly the original physical history at every closed local query.
The candidate is constructed by literal restart, incoming continuation and
the genuine layer-cut particle embedding. -/
theorem actualReduction_nativeLayer_regularTrajectory
    (admissible : AdmissibleTrajectory epsilon gamma)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence) :
    let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
    let candidate : RawTrajectory d (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount :=
      fun time particle => historyFreeContinuation
        (restrictTrajectory (rawTrajectoryTimeShift gamma start) tau.1) time (embedding particle)
    RegularTrajectoryOn epsilon candidate tau.1 ∧
      ∀ time ≤ tau.1, ∀ particle, candidate time particle = gamma (time + start) (embedding particle) := by
  dsimp only
  let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  have finishBound := layer_finish_bound (tau := tau) layer
  have startBound : start ≤ associatedTransportTime data tau.1 :=
    (le_add_of_nonneg_left zero_le).trans finishBound
  have noCollision : ¬ CollisionAt epsilon gamma start :=
    no_collision_at_grid r domain _ startBound
  have regular := r.section5_regularTrajectoryOn_of_admissible admissible _ le_rfl
  have shiftedRegular := Section5ActualTrajectoryRestart.regularTrajectoryOn_timeShift
    regular start tau.1 finishBound noCollision
  refine ⟨subsystem_continuation_regular shiftedRegular.admissible embedding tau.1
    shiftedRegular.collisionTimesFinite ?_, ?_⟩
  · intro time before first other normal collision
    let localEvent : CollisionOccurrenceOn epsilon (rawTrajectoryTimeShift gamma start) tau.1 :=
      ⟨time, ⟨⟨zero_le, before.le⟩, ⟨embedding first, other, normal, collision⟩⟩⟩
    let original := (Section5ActualTrajectoryRestart.collisionOccurrenceEquiv
      admissible start tau.1 noCollision localEvent).1
    have timeEq : original.time = time + start := rfl
    let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
      ⟨original.time, ⟨⟨zero_le, original.time_mem_window.2.trans finishBound⟩, original.collisionAt⟩⟩
    have afterLower : start < event.time :=
      (Section5ActualTrajectoryRestart.collisionOccurrenceEquiv
        admissible start tau.1 noCollision localEvent).2
    have beforeUpper : event.time <
        ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
      change time + start < _
      have ltFinish := add_lt_add_right before start
      simpa only [start, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using ltFinish
    have pairEq : event.particlePair = Sym2.mk (embedding first) other := by
      have same : event.particlePair = original.particlePair := by
        obtain ⟨left, right, direction, atOriginal⟩ := original.collisionAt
        exact (event.particlePair_eq_of_collisionAtPair atOriginal).trans
          (original.particlePair_eq_of_collisionAtPair atOriginal).symm
      rw [same, Section5ActualTrajectoryRestart.collisionOccurrenceEquiv_particlePair]
      exact localEvent.particlePair_eq_of_collisionAtPair collision
    apply event_particles_in_layer r layer labels event afterLower beforeUpper other
    rw [pairEq, Sym2.mem_iff]
    exact Or.inr rfl
  · intro time before particle
    simp only [historyFreeContinuation, dif_pos before, restrictTrajectory, rawTrajectoryTimeShift]

end
end Boltzmann.Molecule.AssociatedTopologicalReduction.Section5LocalLayerTrajectory
