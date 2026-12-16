module

public import Boltzmann.HardSphere.Section5CausalReplayGoverning
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness
public import Boltzmann.HardSphere.AlexanderWellDefinedness
public import Boltzmann.Molecule.Section5LayerCutActualCollision
public import Boltzmann.Molecule.Definition73AssembledLocalDomain
public import Boltzmann.Molecule.Section5ReductionFiniteHistory
public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility
public import Boltzmann.HardSphere.Section5ActualTrajectoryRestart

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

@[expose] public section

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
    simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory, rawTrajectoryTimeShift]

private theorem timeShift_pair_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (start : ℝ≥0)
    (noCollision : ¬ CollisionAt epsilon gamma start)
    (time : ℝ≥0) (first second : Fin N) :
    (∃ normal, CollisionAtPair epsilon (rawTrajectoryTimeShift gamma start) time first second normal) ↔
      ∃ normal, CollisionAtPair epsilon gamma (time + start) first second normal := by
  constructor
  · rintro ⟨normal, collision⟩
    obtain ⟨left, right, direction, original⟩ := admissible.collisionLaw
      ⟨first, Section5ActualTrajectoryRestart.velocityDiscontinuousAt_source first start time
        collision.discontinuities.first⟩
    have positive : 0 < time := by
      apply pos_iff_ne_zero.mpr
      intro atZero
      apply noCollision
      exact ⟨left, right, direction, by simpa only [atZero, zero_add] using original⟩
    have shifted := original.timeShift_of_pos start time positive
    rcases collision.eq_or_swap shifted with same | swapped
    · exact ⟨direction, by simpa only [same.1, same.2] using original⟩
    · exact ⟨-direction, by simpa only [swapped.1, swapped.2] using original.swap⟩
  · rintro ⟨normal, collision⟩
    have positive : 0 < time := by
      apply pos_iff_ne_zero.mpr
      intro atZero
      apply noCollision
      exact ⟨first, second, normal, by simpa only [atZero, zero_add] using collision⟩
    exact ⟨normal, collision.timeShift_of_pos start time positive⟩

private abbrev layerStart (layer : AtomLayer data.layers.bounds) : ℝ≥0 :=
  ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1

private abbrev layerPath (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence) :
    RawTrajectory d (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount :=
  fun time particle => historyFreeContinuation
    (restrictTrajectory (rawTrajectoryTimeShift gamma (layerStart (tau := tau) layer)) tau.1) time
    (particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv particle)

include domain in
private theorem layerPath_pair_iff
    (admissible : AdmissibleTrajectory epsilon gamma)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (time : ℝ≥0) (before : time < tau.1)
    (first second : Fin (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount) :
    (∃ normal, CollisionAtPair epsilon (layerPath r layer labels) time first second normal) ↔
      ∃ normal, CollisionAtPair epsilon gamma (time + layerStart (tau := tau) layer)
        (particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv first)
        (particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv second) normal := by
  let start := layerStart (tau := tau) layer
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  have startBound : start ≤ associatedTransportTime data tau.1 :=
    (le_add_of_nonneg_left zero_le).trans (layer_finish_bound (tau := tau) layer)
  have noCollision := no_collision_at_grid r domain (layer.1 - data.layers.bounds.ellLo) startBound
  have shiftedAdmissible := admissible.timeShift_of_not_collisionAt start noCollision
  let ambient := historyFreeContinuation (restrictTrajectory (rawTrajectoryTimeShift gamma start) tau.1)
  have ambientAdmissible := admissibleTrajectory_historyFreeContinuation shiftedAdmissible tau.1
  have history : TrajectoryPrefixEquivalent tau.1 ambient (rawTrajectoryTimeShift gamma start) :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory (rawTrajectoryTimeShift gamma start) tau.1)
  rw [← timeShift_pair_iff admissible start noCollision time (embedding first) (embedding second)]
  constructor
  · intro collision
    obtain ⟨normal, reflected⟩ := subsystem_collision_reflect ambientAdmissible embedding
      time first second collision
    exact ⟨normal, (history.collisionAtPair_iff_of_lt before epsilon
      (embedding first) (embedding second) normal).mp reflected⟩
  · rintro ⟨normal, collision⟩
    exact ⟨normal, subsystem_collision_restrict embedding
      ((history.collisionAtPair_iff_of_lt before epsilon
        (embedding first) (embedding second) normal).mpr collision)⟩

include domain in
private theorem layer_collision_supplies_atom
    (admissible : AdmissibleTrajectory epsilon gamma)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (time : ℝ≥0) (before : time < tau.1)
    (pair : DistinctParticlePair (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount)
    (collision : ParticlePairCollisionAt epsilon (layerPath r layer labels) time pair) :
    ∃ atom : (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.Atom,
      r.events.eventTime (((data.layerCutAtomEquivIdentity layer).symm atom).1) =
          time + layerStart (tau := tau) layer ∧
      IsEnabledNextCollisionAtom (data.layerCutMoleculeData r.moleculeWellFormed layer)
        (localCompletedBefore data r.moleculeWellFormed layer r
          (time + layerStart (tau := tau) layer)) atom ∧
      NormalizedParticlePairIntersectsAtAtom (data.layerCutMoleculeData r.moleculeWellFormed layer)
        labels pair atom := by
  let start := layerStart (tau := tau) layer
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  obtain ⟨first, second, normal, pairEq, actual⟩ := collision
  obtain ⟨direction, original⟩ := (layerPath_pair_iff r domain admissible layer labels
    time before first second).mp ⟨normal, actual⟩
  have finishBound := layer_finish_bound (tau := tau) layer
  have bounded : time + start ≤ associatedTransportTime data tau.1 :=
    ((add_le_add_iff_right start).mpr before.le).trans finishBound
  have afterLower : start < time + start := by
    apply lt_add_of_pos_left
    apply pos_iff_ne_zero.mpr
    intro atZero
    apply no_collision_at_grid r domain (layer.1 - data.layers.bounds.ellLo)
      ((le_add_of_nonneg_left zero_le).trans finishBound)
    exact ⟨embedding first, embedding second, direction,
      by simpa only [atZero, zero_add] using original⟩
  have beforeUpper : time + start <
      ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
    simpa only [start, layerStart, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      using add_lt_add_right before start
  let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
    ⟨time + start, ⟨⟨zero_le, bounded⟩, ⟨embedding first, embedding second, direction, original⟩⟩⟩
  let atom := r.events.collisionEquiv.symm event
  have timeEq : r.events.eventTime atom.1 = time + start := by
    rw [r.events.collision_time]
    exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
      (associatedTransportTime data tau.1) => event.time)
      (r.events.collisionEquiv.apply_symm_apply event)
  have current := atom_layer_eq_of_eventTime_mem_interior data layer r
    (time + start) afterLower beforeUpper atom.1 timeEq
  let retained : data.incidence.AtomIn (data.layers.atomsAt layer) :=
    ⟨atom.1, (data.layers.mem_atomsAt layer atom.1).mpr current⟩
  let presentation := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom.1
  obtain ⟨canonicalNormal, canonical⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation atom.2
  rw [timeEq, r.segmentPiece_particle_eq_lineParticle,
    r.segmentPiece_particle_eq_lineParticle] at canonical
  have ambientIntersects : NormalizedParticlePairIntersectsAtAtom data r.lineParticleEquiv
      (particlePair data r.moleculeWellFormed layer labels r.lineParticleEquiv pair) atom.1 := by
    refine ⟨_, _, ?_, ⟨presentation.bottomFirst,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomFirst_mem).1, rfl⟩,
      ⟨presentation.bottomSecond,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomSecond_mem).1, rfl⟩⟩
    change Sym2.map embedding pair.1 = _
    rw [pairEq, Sym2.map_mk]
    exact Sym2.eq_iff.mpr (original.eq_or_swap canonical)
  refine ⟨data.layerCutAtomEquivIdentity layer retained, ?_, ?_, ?_⟩
  · simpa only [Equiv.symm_apply_apply] using timeEq
  · apply (enabledNextCollisionAtom_completedBefore_naming_iff data r.moleculeWellFormed
      layer r (time + start) afterLower beforeUpper.le retained).mpr
    rw [← timeEq]
    exact r.isEnabledNextCollisionAtom_completedBefore atom
  · exact (normalizedPairIntersectsAtAtom_iff data r.moleculeWellFormed layer
      labels r.lineParticleEquiv pair retained).mpr ambientIntersects

include domain in
private theorem layer_atom_supplies_collision
    (admissible : AdmissibleTrajectory epsilon gamma)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (atom : (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.Atom) :
    ∃ event : CollisionOccurrenceOn epsilon (layerPath r layer labels) tau.1,
      event.time < tau.1 ∧ event.time + layerStart (tau := tau) layer =
        r.events.eventTime (((data.layerCutAtomEquivIdentity layer).symm atom).1) := by
  let start := layerStart (tau := tau) layer
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  let retained := (data.layerCutAtomEquivIdentity layer).symm atom
  let collisionAtom : data.incidence.CollisionAtom := ⟨retained.1, onlyC retained.1⟩
  let original := r.events.collisionEquiv collisionAtom
  have timeEq : original.time = r.events.eventTime retained.1 :=
    (r.events.collision_time collisionAtom).symm
  have current := (data.layers.mem_atomsAt layer retained.1).mp retained.2
  have bounds := event_local_bounds r domain retained.1
  rw [current] at bounds
  have afterLower : start < original.time := by rw [timeEq]; exact bounds.1
  have beforeUpper : original.time <
      ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
    rw [timeEq]; exact bounds.2
  let time := original.time - start
  have cancel : time + start = original.time := tsub_add_cancel_of_le afterLower.le
  have before : time < tau.1 := by
    apply (add_lt_add_iff_right start).mp
    rw [cancel]
    simpa only [start, layerStart, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      using beforeUpper
  obtain ⟨first, second, normal, collision⟩ := original.collisionAt
  have pairEq := original.particlePair_eq_of_collisionAtPair collision
  obtain ⟨localFirst, firstEq⟩ := event_particles_in_layer r layer labels original afterLower
    beforeUpper first (by rw [pairEq, Sym2.mem_iff]; exact Or.inl rfl)
  obtain ⟨localSecond, secondEq⟩ := event_particles_in_layer r layer labels original afterLower
    beforeUpper second (by rw [pairEq, Sym2.mem_iff]; exact Or.inr rfl)
  obtain ⟨localNormal, localCollision⟩ :=
    (layerPath_pair_iff r domain admissible layer labels time before localFirst localSecond).mpr
      ⟨normal, by rw [cancel, firstEq, secondEq]; exact collision⟩
  exact ⟨⟨time, ⟨⟨zero_le, before.le⟩, ⟨localFirst, localSecond, localNormal, localCollision⟩⟩⟩,
    before, cancel.trans timeEq⟩

private theorem prefixReplay_append
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {initial middle final : AtomSubmolecule data}
    {first second : List (DistinctParticlePair data.incidence.lineCount)}
    (left : Section5PrescribedAtomReplay data labels initial first middle)
    (right : Section5PrescribedAtomReplay data labels middle second final) :
    Section5PrescribedAtomReplay data labels initial (first ++ second) final := by
  induction left with
  | nil => exact right
  | cons pair atom ready intersects rest ih =>
      exact .cons pair atom ready intersects (ih right)

private theorem prefixReplay_ofFn_of_steps
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence} {count : ℕ}
    (pairs : Fin count → DistinctParticlePair data.incidence.lineCount)
    (completed : ℕ → AtomSubmolecule data)
    (step : ∀ index : Fin count,
      Section5PrescribedAtomReplay data labels (completed index.val) [pairs index]
        (completed (index.val + 1))) :
    Section5PrescribedAtomReplay data labels (completed 0) (List.ofFn pairs)
      (completed count) := by
  have prefixReplay (length : ℕ) (bounded : length ≤ count) :
      Section5PrescribedAtomReplay data labels (completed 0)
        (List.ofFn fun index : Fin length =>
          pairs ⟨index.val, Nat.lt_of_lt_of_le index.isLt bounded⟩) (completed length) := by
    induction length with
    | zero => simpa only [List.ofFn_zero] using
        (Section5PrescribedAtomReplay.nil (data := data) (labels := labels) (completed 0))
    | succ length ih =>
        rw [List.ofFn_succ', List.concat_eq_append]
        exact prefixReplay_append (ih (by omega)) (step ⟨length, by omega⟩)
  simpa only using prefixReplay count le_rfl


include domain in
private theorem layerPath_replays
    (admissible : AdmissibleTrajectory epsilon gamma)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    {query : ℝ≥0} (queryBound : query ≤ tau.1)
    (regular : RegularTrajectoryOn epsilon (layerPath r layer labels) query) :
    regular.Section5ReplaysTo labels
      (localCompletedBefore data r.moleculeWellFormed layer r (query + layerStart (tau := tau) layer)) := by
  classical
  let cut := data.layerCutMoleculeData r.moleculeWellFormed layer
  let start := layerStart (tau := tau) layer
  let decode : cut.incidence.Atom → data.incidence.Atom :=
    fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1
  let pairAt : Fin regular.strictPastCollisionCount → DistinctParticlePair cut.incidence.lineCount :=
    fun index => distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
      (regular.strictPastCollisionOrderedPair index).1.2 (regular.strictPastCollisionOrderedPair index).2
  have atomExists (index : Fin regular.strictPastCollisionCount) :
      ∃ atom : cut.incidence.Atom,
        r.events.eventTime (decode atom) = regular.strictPastCollisionTime index + start ∧
        IsEnabledNextCollisionAtom cut
          (localCompletedBefore data r.moleculeWellFormed layer r
            (regular.strictPastCollisionTime index + start)) atom ∧
        NormalizedParticlePairIntersectsAtAtom cut labels (pairAt index) atom := by
    apply layer_collision_supplies_atom r domain admissible layer labels _
      ((regular.strictPastCollisionTime_spec index).2.trans_le queryBound) (pairAt index)
    exact (particlePairCollisionAt_distinctParticlePair_iff
      (regular.strictPastCollisionOrderedPair index).2).mpr
      (regular.strictPastCollisionOrderedPair_collision index)
  let atomAt : Fin regular.strictPastCollisionCount → cut.incidence.Atom :=
    fun index => (atomExists index).choose
  have atomTime (index : Fin regular.strictPastCollisionCount) :
      r.events.eventTime (decode (atomAt index)) = regular.strictPastCollisionTime index + start :=
    (atomExists index).choose_spec.1
  have atomReady (index : Fin regular.strictPastCollisionCount) :
      IsEnabledNextCollisionAtom cut
        (localCompletedBefore data r.moleculeWellFormed layer r
          (regular.strictPastCollisionTime index + start)) (atomAt index) :=
    (atomExists index).choose_spec.2.1
  have atomPair (index : Fin regular.strictPastCollisionCount) :
      NormalizedParticlePairIntersectsAtAtom cut labels (pairAt index) (atomAt index) :=
    (atomExists index).choose_spec.2.2
  have timeInjective : Function.Injective (fun atom : cut.incidence.Atom => r.events.eventTime (decode atom)) := by
    intro first second equal
    apply (data.layerCutAtomEquivIdentity layer).symm.injective
    apply Subtype.ext
    have same : (⟨decode first, onlyC (decode first)⟩ : data.incidence.CollisionAtom) =
        ⟨decode second, onlyC (decode second)⟩ := by
      apply r.events.collisionEquiv.injective
      apply Subtype.ext
      exact (r.events.collision_time ⟨decode first, onlyC (decode first)⟩).symm.trans
        (equal.trans (r.events.collision_time ⟨decode second, onlyC (decode second)⟩))
    exact congrArg (fun atom : data.incidence.CollisionAtom => atom.1) same
  have coverage (time : ℝ≥0) (bounded : time ≤ query) (atom : cut.incidence.Atom) :
      atom ∈ localCompletedBefore data r.moleculeWellFormed layer r (time + start) ↔
        ∃ index : Fin regular.strictPastCollisionCount,
          atomAt index = atom ∧ regular.strictPastCollisionTime index < time := by
    simp only [localCompletedBefore, Finset.mem_filter, Finset.mem_univ, true_and]
    change r.events.eventTime (decode atom) < time + start ↔ _
    constructor
    · intro before
      obtain ⟨event, _beforeTau, eventTime⟩ :=
        layer_atom_supplies_collision r domain admissible onlyC layer labels atom
      have beforeTime : event.time < time := by
        apply (add_lt_add_iff_right start).mp
        rw [eventTime]
        exact before
      obtain ⟨index, same⟩ := regular.exists_strictPastCollisionTime_iff.mpr
        ⟨event.collisionAt, beforeTime.trans_le bounded⟩
      refine ⟨index, timeInjective ?_, ?_⟩
      · change r.events.eventTime (decode (atomAt index)) = r.events.eventTime (decode atom)
        rw [atomTime, same]
        exact eventTime
      · rw [same]
        exact beforeTime
    · rintro ⟨index, same, before⟩
      rw [← same, atomTime]
      exact (add_lt_add_iff_right start).mpr before
  let completed (count : ℕ) : AtomSubmolecule cut :=
    (Finset.univ.filter (fun index : Fin regular.strictPastCollisionCount => index.val < count)).image atomAt
  have initial : completed 0 = ∅ := by simp [completed]
  have atEvent (index : Fin regular.strictPastCollisionCount) :
      completed index.val = localCompletedBefore data r.moleculeWellFormed layer r
        (regular.strictPastCollisionTime index + start) := by
    ext atom
    rw [coverage _ (regular.strictPastCollisionTime_spec index).2.le atom]
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨earlier, before, same⟩
      exact ⟨earlier, same, regular.strictMono_strictPastCollisionTime before⟩
    · rintro ⟨earlier, same, before⟩
      exact ⟨earlier, regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp before, same⟩
  have stepSet (index : Fin regular.strictPastCollisionCount) :
      completed (index.val + 1) = insert (atomAt index) (completed index.val) := by
    ext atom
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨earlier, before, same⟩
      by_cases equal : earlier.val = index.val
      · have indices : earlier = index := Fin.ext equal
        exact Or.inl (same.symm.trans (congrArg atomAt indices))
      · exact Or.inr ⟨earlier, by omega, same⟩
    · rintro (same | ⟨earlier, before, same⟩)
      · exact ⟨index, by omega, same.symm⟩
      · exact ⟨earlier, by omega, same⟩
  have final : completed regular.strictPastCollisionCount =
      localCompletedBefore data r.moleculeWellFormed layer r (query + start) := by
    ext atom
    rw [coverage _ le_rfl atom]
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨index, _before, same⟩
      exact ⟨index, same, (regular.strictPastCollisionTime_spec index).2⟩
    · rintro ⟨index, same, _before⟩
      exact ⟨index, index.isLt, same⟩
  have steps (index : Fin regular.strictPastCollisionCount) :
      Section5PrescribedAtomReplay cut labels (completed index.val) [pairAt index]
        (completed (index.val + 1)) := by
    rw [stepSet]
    apply Section5PrescribedAtomReplay.cons (pairAt index) (atomAt index)
    · rw [atEvent]
      exact atomReady index
    · exact atomPair index
    · exact .nil _
  have replay := prefixReplay_ofFn_of_steps pairAt completed steps
  rw [initial, final] at replay
  unfold RegularTrajectoryOn.Section5ReplaysTo RegularTrajectoryOn.section5DistinctCollisionWord
    RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  exact replay

include domain in
/-- Every prefix of the ACTUAL restarted native C-layer trajectory replays
its own chronological collision events to exactly its actual strictly-past
cut atoms. Both local regularity and the full replay are constructed. -/
theorem actualReduction_nativeLayer_prefix_replay
    (admissible : AdmissibleTrajectory epsilon gamma)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (query : ℝ≥0) (queryBound : query ≤ tau.1) :
    let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
    let candidate : RawTrajectory d (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount :=
      fun time particle => historyFreeContinuation
        (restrictTrajectory (rawTrajectoryTimeShift gamma start) tau.1) time (embedding particle)
    ∃ regular : RegularTrajectoryOn epsilon candidate query,
      regular.Section5ReplaysTo labels
        (localCompletedBefore data r.moleculeWellFormed layer r (query + start)) := by
  let regular := ((actualReduction_nativeLayer_regularTrajectory r domain admissible layer labels).1).mono queryBound
  exact ⟨regular, layerPath_replays r domain admissible onlyC layer labels queryBound regular⟩

include domain in
private theorem completed_split_at_closed_layer_query
    (layer : AtomLayer data.layers.bounds) (query : ℝ≥0) (queryBound : query ≤ tau.1) :
    r.completedBefore (query + layerStart (tau := tau) layer) =
      completedBeforeLayer data r.moleculeWellFormed layer
        (localCompletedBefore data r.moleculeWellFormed layer r
          (query + layerStart (tau := tau) layer)) := by
  classical
  let start := layerStart (tau := tau) layer
  have beforeUpper : query + start ≤
      ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
    have bound := (add_le_add_iff_right start).mpr queryBound
    simpa only [start, layerStart, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using bound
  ext atom
  simp only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy (data.layers.atomLayer atom).1 layer.1 with lower | same | upper
  · have indices : (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 ≤
        layer.1 - data.layers.bounds.ellLo := by
      have := AtomLayer.lower_le (data.layers.atomLayer atom)
      omega
    have before : r.events.eventTime atom < start :=
      (event_local_bounds r domain atom).2.trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast indices) zero_le)
    exact iff_of_true (before.trans_le (le_add_of_nonneg_left zero_le))
      (mem_completedBeforeLayer_of_lower data r.moleculeWellFormed layer _ lower)
  · have retained : atom ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer atom).mpr (Subtype.ext same)
    exact ((mem_completedBeforeLayer_current_iff data r.moleculeWellFormed layer
      (localCompletedBefore data r.moleculeWellFormed layer r (query + start)) ⟨atom, retained⟩).trans
      (mem_localCompletedBefore_naming_iff data r.moleculeWellFormed layer r (query + start)
        ⟨atom, retained⟩)).symm
  · have notPast := not_lt.mpr (query_le_eventTime_of_upper_layer data layer r
      (query + start) beforeUpper upper)
    have notSplit : atom ∉ completedBeforeLayer data r.moleculeWellFormed layer
        (localCompletedBefore data r.moleculeWellFormed layer r (query + start)) := by
      rw [completedBeforeLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      rintro (⟨_, lower⟩ | ⟨localAtom, _, equal⟩)
      · exact (not_lt_of_gt upper) lower
      · have sameLayer := (data.layers.mem_atomsAt layer
          (((data.layerCutAtomEquivIdentity layer).symm localAtom).1)).mp
          ((data.layerCutAtomEquivIdentity layer).symm localAtom).2
        rw [equal] at sameLayer
        exact (ne_of_gt upper) (congrArg Subtype.val sameLayer)
    exact iff_of_false notPast notSplit

include domain in
private theorem layerPath_collision_gate_iff
    (admissible : AdmissibleTrajectory epsilon gamma)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (time : ℝ≥0) (before : time < tau.1)
    (pair : DistinctParticlePair (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount) :
    ParticlePairCollisionAt epsilon (layerPath r layer labels) time pair ↔
      ParticlePairPrecollisionalAt epsilon (layerPath r layer labels) time pair ∧
        MoleculePrescribedGate (data.layerCutMoleculeData r.moleculeWellFormed layer) labels
          (localCompletedBefore data r.moleculeWellFormed layer r
            (time + layerStart (tau := tau) layer)) pair := by
  constructor
  · intro collision
    obtain ⟨atom, _clock, ready, intersects⟩ :=
      layer_collision_supplies_atom r domain admissible layer labels time before pair collision
    exact ⟨collision.precollisional, atom, ready, intersects⟩
  · rintro ⟨⟨first, second, normal, pairEq, precollision⟩, gate⟩
    let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
    let start := layerStart (tau := tau) layer
    let ambientPair := particlePair data r.moleculeWellFormed layer labels r.lineParticleEquiv pair
    have sourceGate : MoleculePrescribedGate data r.lineParticleEquiv
        (r.completedBefore (time + start)) ambientPair := by
      rw [completed_split_at_closed_layer_query r domain layer time before.le]
      exact moleculePrescribedGate_implies_ambient data r.moleculeWellFormed layer
        labels r.lineParticleEquiv _ pair gate
    have reader (particle) : layerPath r layer labels time particle =
        gamma (time + start) (embedding particle) :=
      (actualReduction_nativeLayer_regularTrajectory r domain admissible layer labels).2 time before.le particle
    have originalPre : PrecollisionalAt epsilon gamma (time + start)
        (embedding first) (embedding second) normal := by
      refine ⟨embedding.injective.ne precollision.1, ?_⟩
      have phase := precollision.2
      change PrecollisionalAtNormal epsilon (layerPath r layer labels time first)
        (layerPath r layer labels time second) normal at phase
      rw [reader, reader] at phase
      exact phase
    have imagePair : ambientPair = distinctParticlePair (embedding first) (embedding second)
        (embedding.injective.ne precollision.1) := by
      apply Subtype.ext
      change Sym2.map embedding pair.1 = Sym2.mk (embedding first) (embedding second)
      rw [pairEq, Sym2.map_mk]
    have bounded : time + start ≤ associatedTransportTime data tau.1 :=
      ((add_le_add_iff_right start).mpr before.le).trans (layer_finish_bound (tau := tau) layer)
    have sourceCollision := (r.section5_particlePairCollision_iff_completedBeforeGate
      (time + start) bounded ambientPair).mpr
        ⟨⟨embedding first, embedding second, normal, congrArg Subtype.val imagePair, originalPre⟩, sourceGate⟩
    rw [imagePair] at sourceCollision
    obtain ⟨direction, original⟩ := (particlePairCollisionAt_distinctParticlePair_iff
      (embedding.injective.ne precollision.1)).mp sourceCollision
    obtain ⟨localNormal, localCollision⟩ :=
      (layerPath_pair_iff r domain admissible layer labels time before first second).mpr ⟨direction, original⟩
    exact ⟨first, second, localNormal, pairEq, localCollision⟩

include domain in
private theorem layerPath_causal_collision_iff
    (admissible : AdmissibleTrajectory epsilon gamma)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (regular : RegularTrajectoryOn epsilon (layerPath r layer labels) tau.1)
    (time : ℝ≥0) (before : time < tau.1)
    (pair : DistinctParticlePair (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount) :
    ParticlePairCollisionAt epsilon (layerPath r layer labels) time pair ↔
      ModifiedCollisionEnabledAt (section5CausalReplayGoverning labels)
        (layerPath r layer labels) regular.admissible time pair := by
  classical
  have replay := layerPath_replays r domain admissible onlyC layer labels before.le (regular.mono before.le)
  have finiteGate := section5FiniteReplayView_gate_iff_of_replay
    (data.layerCutMoleculeData_wellFormed r.moleculeWellFormed layer).linePathWellFormed labels replay pair
  have actualGate := section5CausalReplayGoverning_actual_iff (regular.mono before.le) labels pair
  change (section5CausalReplayGoverning labels time
      (admissibleHistoryOfTrajectory (layerPath r layer labels) regular.admissible time) pair = true) ↔
    decide (MoleculePrescribedGateForReductionView _ labels
      (section5FiniteReplayView _ labels (regular.mono before.le).section5DistinctCollisionWord) pair) = true
    at actualGate
  rw [decide_eq_true_eq] at actualGate
  change ParticlePairCollisionAt epsilon (layerPath r layer labels) time pair ↔
    ParticlePairPrecollisionalAt epsilon (layerPath r layer labels) time pair ∧ _
  rw [actualGate, finiteGate]
  exact layerPath_collision_gate_iff r domain admissible layer labels time before pair

open Filter Set
open scoped Topology

private theorem layer_freeFlight_of_eventuallyEq
    {d N : ℕ} {gamma delta : RawTrajectory d N}
    {time : ℝ≥0} {particle : Fin N}
    (agrees : delta =ᶠ[𝓝 time] gamma)
    (flight : OriginalFreeFlightAt gamma particle time) :
    OriginalFreeFlightAt delta particle time := by
  have atTime : delta time = gamma time := agrees.eq_of_nhds
  have transfer : Tendsto Real.toNNReal (𝓝 (time : ℝ)) (𝓝 time) := by
    simpa only [Real.toNNReal_coe] using
      (continuous_real_toNNReal.continuousAt : ContinuousAt Real.toNNReal (time : ℝ)).tendsto
  have germ : originalParticleRealTimePath delta particle =ᶠ[𝓝[Ici 0] (time : ℝ)]
      originalParticleRealTimePath gamma particle :=
    ((transfer.eventually agrees).filter_mono nhdsWithin_le_nhds).mono
      (fun _ equal => congrFun equal particle)
  change HasDerivWithinAt (originalParticleRealTimePath delta particle)
    (Boltzmann.velocity (delta time particle), 0) (Ici 0) (time : ℝ)
  rw [atTime]
  exact flight.congr_of_eventuallyEq_of_mem germ time.2

include domain in
private theorem layerPath_disabled_flight
    (admissible : AdmissibleTrajectory epsilon gamma)
    (motion : OriginalFreeFlightTrajectory epsilon gamma)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (regular : RegularTrajectoryOn epsilon (layerPath r layer labels) tau.1)
    (particle : Fin (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount)
    (time : ℝ≥0) (before : time < tau.1)
    (disabled : ¬ ModifiedParticleEnabledAt (section5CausalReplayGoverning labels)
      (layerPath r layer labels) regular.admissible particle time) :
    OriginalFreeFlightAt (layerPath r layer labels) particle time := by
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  let start := layerStart (tau := tau) layer
  have sourceFlight : OriginalFreeFlightAt gamma (embedding particle) (time + start) := by
    apply motion
    intro colliding
    obtain ⟨other, normal, collision⟩ :=
      (admissible.particleCollisionAt_iff_originalParticleCollisionAt
        (embedding particle) (time + start)).mpr colliding
    have finishBound := layer_finish_bound (tau := tau) layer
    have positive : 0 < time := by
      apply pos_iff_ne_zero.mpr
      intro atZero
      apply no_collision_at_grid r domain (layer.1 - data.layers.bounds.ellLo)
        ((le_add_of_nonneg_left zero_le).trans finishBound)
      exact ⟨embedding particle, other, normal, by simpa only [atZero, zero_add] using collision⟩
    have beforeUpper : time + start <
        ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1 := by
      simpa only [start, layerStart, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        using (add_lt_add_iff_right start).mpr before
    let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
      ⟨time + start, ⟨⟨zero_le, ((add_le_add_iff_right start).mpr before.le).trans finishBound⟩,
        ⟨embedding particle, other, normal, collision⟩⟩⟩
    obtain ⟨partner, partnerEq⟩ := event_particles_in_layer r layer labels event
      (lt_add_of_pos_left start positive) beforeUpper other
      (by rw [event.particlePair_eq_of_collisionAtPair collision, Sym2.mem_iff]; exact Or.inr rfl)
    have distinct : particle ≠ partner := by
      intro same
      exact collision.precollisional.1 ((congrArg embedding same).trans partnerEq)
    have original : ∃ direction, CollisionAtPair epsilon gamma (time + start)
        (embedding particle) (embedding partner) direction :=
      ⟨normal, by rw [partnerEq]; exact collision⟩
    have localCollision := (layerPath_pair_iff r domain admissible layer labels time before particle partner).mpr original
    have actual : ParticlePairCollisionAt epsilon (layerPath r layer labels) time
        (distinctParticlePair particle partner distinct) :=
      (particlePairCollisionAt_distinctParticlePair_iff distinct).mpr localCollision
    exact disabled ⟨partner, distinct,
      (layerPath_causal_collision_iff r domain admissible onlyC layer labels regular time before _).mp actual⟩
  let restricted : RawTrajectory d (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount :=
    fun time particle => gamma (time + start) (embedding particle)
  have restrictedFlight : OriginalFreeFlightAt restricted particle time :=
    sourceFlight.timeShift start time
  have agrees : layerPath r layer labels =ᶠ[𝓝 time] restricted := by
    filter_upwards [Iio_mem_nhds before] with earlier earlierBound
    funext particle
    exact (actualReduction_nativeLayer_regularTrajectory r domain admissible layer labels).2
      earlier earlierBound.le particle
  exact layer_freeFlight_of_eventuallyEq agrees restrictedFlight

/-- For an actual globally certified C-source, its literal native layer
restriction is the selected causal replay trajectory at every closed local
query, at the SAME physical initial configuration. The local Alexander
good-state condition remains explicit; it is not promoted to every root
fiber or silently transferred through a mixed C/O splice. -/
theorem actualCertifiedReduction_nativeLayer_selectedReplay
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon}
    {initial : Configuration d data.incidence.lineCount}
    (source : ModifiedDynamicsCertificate epsilon Pro initial)
    (r : AssociatedTopologicalReduction data epsilon source.trajectory tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (onlyC : data.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence) :
    let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
    let localInitial := fun particle => source.trajectory start (embedding particle)
    localInitial ∉ alexanderDynamicalExceptionalSet d
        (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence.lineCount epsilon →
      ∀ time ≤ tau.1, ∀ particle,
        ((alexanderModifiedDynamicsRegularRealization r.dimension_at_least_two r.epsilon_pos
          (section5CausalReplayGoverning labels)).trajectory localInitial) time particle =
            source.trajectory (time + start) (embedding particle) := by
  dsimp only
  let start := layerStart (tau := tau) layer
  let embedding := particleEmbedding data r.moleculeWellFormed layer labels r.lineParticleEquiv
  let localInitial := fun particle => source.trajectory start (embedding particle)
  let realization := alexanderModifiedDynamicsRegularRealization r.dimension_at_least_two r.epsilon_pos
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  intro good
  let selected := realization.certificate localInitial good
  have selectedTrajectory : realization.trajectory localInitial = selected.trajectory :=
    realization.extendTrajectory_eq_certificate _ good
  have regular : RegularTrajectoryOn epsilon (layerPath r layer labels) tau.1 :=
    (actualReduction_nativeLayer_regularTrajectory r domain source.admissible layer labels).1
  have initialEq : layerPath r layer labels 0 = localInitial := by
    funext particle
    simpa only [zero_add] using
      (actualReduction_nativeLayer_regularTrajectory r domain source.admissible layer labels).2 0 zero_le particle
  have identified := selected.prefixEquivalent_of_localGoverningLaws
    (selected.regularTrajectoryOn_of_notMem_exceptional good tau.1) regular initialEq
    (layerPath_causal_collision_iff r domain source.admissible onlyC layer labels regular)
    (layerPath_disabled_flight r domain source.admissible source.originalFreeFlightTrajectory
      onlyC layer labels regular)
  intro time bounded particle
  change realization.trajectory localInitial time particle = _
  rw [selectedTrajectory]
  exact (congrFun ((trajectoryPrefixEquivalent_iff.mp identified) time bounded) particle).trans
    ((actualReduction_nativeLayer_regularTrajectory r domain source.admissible layer labels).2 time bounded particle)

end
end Boltzmann.Molecule.AssociatedTopologicalReduction.Section5LocalLayerTrajectory
