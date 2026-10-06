module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.GoverningGateNaturality
public import Boltzmann.Molecule.PrescribedReductionIsoTransport
public import Boltzmann.HardSphere.AdmissibleHistoryReindex

/-!
# Molecule isomorphisms preserve the geometric prescription

Definition 3.17 is transported using its complete geometric witnesses.
The candidate molecule, physical clock, completed first-band convention and
clipped layer assignment are retained. All ambient particle lines, including
empty lines, are transported by the given isomorphism. No comparison with
the older enabled-atom replay is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private def completedTrajectoryTransport
    {d n n' : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau terminal : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e)
    (r : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    CompletedPrescribedTopologicalReduction data epsilon gamma' tau terminal where
  dimension_at_least_two := r.dimension_at_least_two
  firstLayer_eq_one := r.firstLayer_eq_one
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  terminal_in_band := r.terminal_in_band
  moleculeWellFormed := r.moleculeWellFormed
  trajectoryAdmissible := h.admissibleTrajectoryOn_map r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv.trans h.maximalPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv.trans (h.collisionOccurrenceEquiv epsilon)
      overlapEmbedding := r.events.overlapEmbedding.trans
        (h.overlapOccurrenceEquiv epsilon).toEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := by
    intro atom segment side hincidence
    have hs := r.collision_incidence atom segment side hincidence
    exact ⟨hs.1, (h.participates_iff epsilon _ _).mp hs.2⟩
  overlap_incidence := by
    intro atom segment side hincidence
    have hs := r.overlap_incidence atom segment side hincidence
    exact ⟨hs.1, Sym2.mem_map.mpr ⟨_, hs.2, rfl⟩⟩
  parent_time_order := r.parent_time_order
  sameLine_sameParticle := by
    intro first second hline
    exact congrArg e (r.sameLine_sameParticle first second hline)
  layer_time := r.layer_time

namespace MoleculeDataIso

variable {source target : MoleculeData} (iso : MoleculeDataIso source target)

private theorem meets_map_iff (completed : AtomSubmolecule source)
    (edge : source.incidence.Edge) :
    EdgeMeetsAtomSubmolecule target (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (iso.incidenceIso.edgeEquiv edge) ↔
      EdgeMeetsAtomSubmolecule source completed edge := by
  constructor
  · rintro ⟨port, hp, hm⟩
    obtain ⟨port, rfl⟩ := iso.incidenceIso.portEquiv.surjective port
    rw [iso.incidenceIso.portEdge_map] at hp
    rw [iso.incidenceIso.portAtom_map] at hm
    exact ⟨port, iso.incidenceIso.edgeEquiv.injective hp, by simpa using hm⟩
  · rintro ⟨port, hp, hm⟩
    refine ⟨iso.incidenceIso.portEquiv port, ?_, ?_⟩
    · rw [iso.incidenceIso.portEdge_map, hp]
    · rw [iso.incidenceIso.portAtom_map]
      simpa using hm

private def retainedAtomEquiv (completed : AtomSubmolecule source) :
    RetainedSubmoleculeAtom source completed ≃
      RetainedSubmoleculeAtom target (completed.map iso.incidenceIso.atomEquiv.toEmbedding) :=
  Equiv.subtypeEquiv iso.incidenceIso.atomEquiv (by intro atom; simp)

private def retainedEdgeEquiv (completed : AtomSubmolecule source) :
    RetainedSubmoleculeEdge source completed ≃
      RetainedSubmoleculeEdge target (completed.map iso.incidenceIso.atomEquiv.toEmbedding) :=
  Equiv.subtypeEquiv iso.incidenceIso.edgeEquiv (by
    intro edge
    exact (iso.meets_map_iff completed edge).symm)

private def retainedPortEquiv (completed : AtomSubmolecule source) :
    RetainedSubmoleculePort source completed ≃
      RetainedSubmoleculePort target (completed.map iso.incidenceIso.atomEquiv.toEmbedding) :=
  Equiv.subtypeEquiv iso.incidenceIso.portEquiv (by
    intro port
    rw [iso.incidenceIso.portAtom_map]
    simp)

private theorem inducedForm_map {completed : AtomSubmolecule source}
    {edge : source.incidence.Edge} {form : EdgeForm}
    (h : AtomSubmoleculeInducedEdgeForm source completed edge form) :
    AtomSubmoleculeInducedEdgeForm target (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
      (iso.incidenceIso.edgeEquiv edge) form := by
  cases h with
  | internalBond h =>
    refine .internalBond ⟨(iso.incidenceIso.edgeForm_map edge).trans h.1, ?_⟩
    intro port hp
    obtain ⟨port, rfl⟩ := iso.incidenceIso.portEquiv.surjective port
    have hs : port ∈ source.incidence.portsOfEdge edge := by
      simpa only [RawIncidence.mem_portsOfEdge, iso.incidenceIso.portEdge_map,
        iso.incidenceIso.edgeEquiv.injective.eq_iff] using hp
    rw [iso.incidenceIso.portAtom_map]
    simpa using h.2 port hs
  | crossingBond h =>
    rcases h with ⟨hf, ⟨p, hp, hm⟩, ⟨q, hq, hn⟩⟩
    refine .crossingBond ⟨(iso.incidenceIso.edgeForm_map edge).trans hf,
      ⟨iso.incidenceIso.portEquiv p, ?_, ?_⟩,
      ⟨iso.incidenceIso.portEquiv q, ?_, ?_⟩⟩
    · simpa only [RawIncidence.mem_portsOfEdge, iso.incidenceIso.portEdge_map,
        iso.incidenceIso.edgeEquiv.injective.eq_iff] using hp
    · rw [iso.incidenceIso.portAtom_map]; simpa using hm
    · simpa only [RawIncidence.mem_portsOfEdge, iso.incidenceIso.portEdge_map,
        iso.incidenceIso.edgeEquiv.injective.eq_iff] using hq
    · rw [iso.incidenceIso.portAtom_map]; simpa using hn
  | inheritedEnd hf hm =>
    rw [← iso.incidenceIso.edgeForm_map edge]
    exact .inheritedEnd (by simpa only [iso.incidenceIso.edgeForm_map] using hf)
      ((iso.meets_map_iff completed edge).mpr hm)

private theorem retainedPort_edge (completed : AtomSubmolecule source)
    (port : RetainedSubmoleculePort source completed) :
    (iso.retainedPortEquiv completed port).edge = iso.retainedEdgeEquiv completed port.edge := by
  apply Subtype.ext
  exact iso.incidenceIso.portEdge_map port.1

private theorem retainedPort_atom (completed : AtomSubmolecule source)
    (port : RetainedSubmoleculePort source completed) :
    (iso.retainedPortEquiv completed port).atom = iso.retainedAtomEquiv completed port.atom := by
  apply Subtype.ext
  exact iso.incidenceIso.portAtom_map port.1

private def submoleculeAmbientTransport {candidate : MoleculeData}
    {completed : AtomSubmolecule source}
    (r : AtomSubmoleculeRealization source candidate completed) :
    AtomSubmoleculeRealization target candidate
      (completed.map iso.incidenceIso.atomEquiv.toEmbedding) where
  ambientWellFormed := iso.wellFormed r.ambientWellFormed
  targetWellFormed := r.targetWellFormed
  atomEquiv := (iso.retainedAtomEquiv completed).symm.trans r.atomEquiv
  edgeEquiv := (iso.retainedEdgeEquiv completed).symm.trans r.edgeEquiv
  portEquiv := (iso.retainedPortEquiv completed).symm.trans r.portEquiv
  lineSource line := iso.incidenceIso.lineEquiv (r.lineSource line)
  atomKind_map := by
    intro atom
    obtain ⟨atom, rfl⟩ := (iso.retainedAtomEquiv completed).surjective atom
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (r.atomKind_map atom).trans (iso.incidenceIso.atomKind_map atom.1).symm
  edgeForm_map := by
    intro edge
    obtain ⟨edge, rfl⟩ := (iso.retainedEdgeEquiv completed).surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact iso.inducedForm_map (r.edgeForm_map edge)
  portEdge_map := by
    intro port
    obtain ⟨port, rfl⟩ := (iso.retainedPortEquiv completed).surjective port
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, iso.retainedPort_edge]
      using r.portEdge_map port
  portAtom_map := by
    intro port
    obtain ⟨port, rfl⟩ := (iso.retainedPortEquiv completed).surjective port
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, iso.retainedPort_atom]
      using r.portAtom_map port
  portSide_map := by
    intro port
    obtain ⟨port, rfl⟩ := (iso.retainedPortEquiv completed).surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (r.portSide_map port).trans (iso.incidenceIso.portSide_map port.1).symm
  lineOfEdge_map := by
    intro edge
    obtain ⟨edge, rfl⟩ := (iso.retainedEdgeEquiv completed).surjective edge
    change iso.incidenceIso.lineEquiv
      (r.lineSource (r.edgeEquiv ((iso.retainedEdgeEquiv completed).symm
        (iso.retainedEdgeEquiv completed edge))).line) = _
    rw [Equiv.symm_apply_apply, r.lineOfEdge_map]
    exact (iso.incidenceIso.lineOfEdge_map edge.1).symm
  serialAt_map_iff := by
    intro atom bottom top
    obtain ⟨atom, rfl⟩ := (iso.retainedAtomEquiv completed).surjective atom
    obtain ⟨bottom, rfl⟩ := (iso.retainedEdgeEquiv completed).surjective bottom
    obtain ⟨top, rfl⟩ := (iso.retainedEdgeEquiv completed).surjective top
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (r.serialAt_map_iff atom bottom top).trans
      (iso.incidenceIso.serialAt_iff atom.1 bottom.1 top.1).symm

private theorem geometricPrefix_transport
    {d : ℕ} {epsilon : ℝ} {tau terminal : ℝ≥0}
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    {e : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount}
    (compatible : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) =
      e (sourceLabels line))
    {history : TrajectoryHistory d source.incidence.lineCount terminal}
    {history' : TrajectoryHistory d target.incidence.lineCount terminal}
    (conjugate : TrajectoryConjugate
      (historyFreeContinuation history) (historyFreeContinuation history') e)
    {completed : AtomSubmolecule source}
    (hprefix : Definition317GeometricPrefix (epsilon := epsilon) tau sourceLabels
      history completed) :
    Definition317GeometricPrefix (epsilon := epsilon) tau targetLabels
      history' (completed.map iso.incidenceIso.atomEquiv.toEmbedding) := by
  rcases hprefix with ⟨zero, empty⟩ | ⟨candidate, ⟨r⟩⟩
  · exact Or.inl ⟨zero, by simp only [empty, Finset.map_empty]⟩
  · let candidate' : CompletedPrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation history') tau terminal :=
      { data := candidate.data
        isCMolecule := candidate.isCMolecule
        reduction := completedTrajectoryTransport conjugate candidate.reduction }
    refine Or.inr ⟨candidate', ⟨{
      lineRealization := {
        lineEquiv := r.lineRealization.lineEquiv.trans iso.incidenceIso.lineEquiv
        particleLabel_map := ?_ }
      submoleculeRealization := iso.submoleculeAmbientTransport r.submoleculeRealization
      ambientLowestLayerPositive := ?_
      atomLayer_map := ?_
      atomIncidentLine_map := ?_ }⟩⟩
    · intro segment
      change e (candidate.reduction.segmentPieceEquiv segment).1.particle =
        targetLabels (iso.incidenceIso.lineEquiv (r.lineRealization.lineEquiv
          (candidate.data.incidence.lineOfEdge
            (candidate.data.incidence.orientedCSkeletonEdge
              candidate.reduction.moleculeWellFormed.linePathWellFormed segment).firstEdge)))
      rw [r.lineRealization.particleLabel_map, compatible]
    · rw [← iso.ellLo_eq]
      exact r.ambientLowestLayerPositive
    · intro atom
      obtain ⟨atom, rfl⟩ := (iso.retainedAtomEquiv completed).surjective atom
      change (candidate.data.layers.atomLayer
        (r.submoleculeRealization.atomEquiv ((iso.retainedAtomEquiv completed).symm
          (iso.retainedAtomEquiv completed atom)))).1 = _
      rw [Equiv.symm_apply_apply, r.atomLayer_map]
      change (source.layers.atomLayer atom.1).1 - source.layers.bounds.ellLo + 1 =
        (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom.1)).1 -
          target.layers.bounds.ellLo + 1
      rw [iso.atomLayer_map]
      exact congrArg (fun lowest =>
        (source.layers.atomLayer atom.1).1 - lowest + 1) iso.ellLo_eq
    · intro line
      exact congrArg iso.incidenceIso.lineEquiv (r.atomIncidentLine_map line)

private theorem historyContinuation_conjugate
    {d n n' : ℕ} {terminal : ℝ≥0} (e : Fin n ≃ Fin n')
    (history : TrajectoryHistory d n terminal) :
    TrajectoryConjugate (historyFreeContinuation history)
      (historyFreeContinuation (finiteLabelHistoryEquiv e terminal history)) e := by
  intro query particle
  simp only [historyFreeContinuation, finiteLabelHistoryEquiv,
    finiteLabelConfigurationEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- The literal completed prefix transports in both directions on the
mapped atom subset and reindexed closed history. This retains the full
all-line realization, induced edge forms, seriality, exact inherited layers and
partial first band; no regularity or reachable-prefix premise is needed. -/
theorem definition317GeometricPrefix_particles_iff
    {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (compatible : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    {terminal : ℝ≥0} (history : TrajectoryHistory d source.incidence.lineCount terminal)
    (completed : AtomSubmolecule source) :
    Definition317GeometricPrefix (epsilon := epsilon) tau targetLabels
        (finiteLabelHistoryEquiv particles terminal history)
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding) ↔
      Definition317GeometricPrefix (epsilon := epsilon) tau sourceLabels history completed := by
  have conjugate := historyContinuation_conjugate particles history
  constructor
  · intro hprefix
    have inverseCompatible : ∀ line,
        sourceLabels (iso.symm.incidenceIso.lineEquiv line) =
          particles.symm (targetLabels line) := by
      intro line
      apply particles.injective
      rw [Equiv.apply_symm_apply]
      have h := compatible (iso.incidenceIso.lineEquiv.symm line)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have transported := iso.symm.geometricPrefix_transport targetLabels sourceLabels
      inverseCompatible conjugate.symm hprefix
    have back : (completed.map iso.incidenceIso.atomEquiv.toEmbedding).map
        iso.symm.incidenceIso.atomEquiv.toEmbedding = completed := by
      ext atom
      simp only [Finset.mem_map_equiv]
      change iso.incidenceIso.atomEquiv.symm (iso.incidenceIso.atomEquiv atom) ∈ completed ↔ _
      rw [Equiv.symm_apply_apply]
    simpa only [back] using transported
  · exact iso.geometricPrefix_transport sourceLabels targetLabels compatible conjugate

/-- The finite next-atom gate uses the actual physical particle chart. -/
private theorem prescribedGate_particles_iff
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (naming : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    (completed : AtomSubmolecule source) (pair : DistinctParticlePair source.incidence.lineCount) :
    MoleculePrescribedGate target targetLabels (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (distinctLabelPairCongr particles pair) ↔
      MoleculePrescribedGate source sourceLabels completed pair := by
  have intersects (atom : source.incidence.Atom) :
      NormalizedParticlePairIntersectsAtAtom target targetLabels
          (distinctLabelPairCongr particles pair) (iso.incidenceIso.atomEquiv atom) ↔
        NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom := by
    constructor
    · rintro ⟨first, second, hpair, hfirst, hsecond⟩
      obtain ⟨first, rfl⟩ := iso.incidenceIso.lineEquiv.surjective first
      obtain ⟨second, rfl⟩ := iso.incidenceIso.lineEquiv.surjective second
      refine ⟨first, second, ?_,
        (iso.incidenceIso.atomOnLine_iff atom first).mp hfirst,
        (iso.incidenceIso.atomOnLine_iff atom second).mp hsecond⟩
      apply (sym2CongrEquiv particles).injective
      change Sym2.map particles pair.1 =
        Sym2.map particles (Sym2.mk (sourceLabels first) (sourceLabels second))
      simpa only [distinctLabelPairCongr_coe, Sym2.map_mk, naming first, naming second] using hpair
    · rintro ⟨first, second, hpair, hfirst, hsecond⟩
      refine ⟨iso.incidenceIso.lineEquiv first, iso.incidenceIso.lineEquiv second, ?_,
        iso.incidenceIso.atomOnLine hfirst, iso.incidenceIso.atomOnLine hsecond⟩
      change Sym2.map particles pair.1 = _
      rw [hpair, Sym2.map_mk, naming first, naming second]
  constructor
  · rintro ⟨atom, ready, onLines⟩
    obtain ⟨atom, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    exact ⟨atom, (iso.isEnabledNextCollisionAtom_map_iff completed atom).mp ready,
      (intersects atom).mp onLines⟩
  · rintro ⟨atom, ready, onLines⟩
    exact ⟨iso.incidenceIso.atomEquiv atom,
      (iso.isEnabledNextCollisionAtom_map_iff completed atom).mpr ready,
      (intersects atom).mpr onLines⟩

/-- The genuine geometric governing Boolean is covariant under the
complete molecule-data isomorphism and compatible physical line charts.
This holds for every admissible closed history and every queried pair. -/
theorem definition317GeometricGoverning_particles
    {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (compatible : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    (terminal : ℝ≥0) (history : AdmissibleHistory d source.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    definition317GeometricGoverning tau sourceLabels terminal history pair =
      definition317GeometricGoverning tau targetLabels terminal
        (admissibleHistoryEquiv particles epsilon terminal history)
        (distinctLabelPairCongr particles pair) := by
  apply Bool.eq_iff_iff.mpr
  rw [definition317GeometricGoverning_eq_true_iff,
    definition317GeometricGoverning_eq_true_iff]
  constructor
  · rintro ⟨completed, hp, hg⟩
    exact ⟨completed.map iso.incidenceIso.atomEquiv.toEmbedding,
      (iso.definition317GeometricPrefix_particles_iff tau sourceLabels targetLabels particles compatible
        history.1 completed).mpr hp,
      (iso.prescribedGate_particles_iff sourceLabels targetLabels particles compatible completed pair).mpr hg⟩
  · rintro ⟨completed, hp, hg⟩
    let original := completed.map iso.incidenceIso.atomEquiv.symm.toEmbedding
    have mapped : original.map iso.incidenceIso.atomEquiv.toEmbedding = completed := by
      ext atom
      simp only [original, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [← mapped] at hp hg
    exact ⟨original,
      (iso.definition317GeometricPrefix_particles_iff tau sourceLabels targetLabels particles compatible
        history.1 original).mp hp,
      (iso.prescribedGate_particles_iff sourceLabels targetLabels particles compatible original pair).mp hg⟩

/-- Specialization to the finite-coordinate chart induced by the molecule isomorphism. -/
theorem definition317GeometricPrefix_map_iff
    {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {terminal : ℝ≥0} (history : TrajectoryHistory d source.incidence.lineCount terminal)
    (completed : AtomSubmolecule source) :
    Definition317GeometricPrefix (epsilon := epsilon) tau targetLabels
        (finiteLabelHistoryEquiv iso.lineFinEquiv terminal history)
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding) ↔
      Definition317GeometricPrefix (epsilon := epsilon) tau sourceLabels history completed :=
  iso.definition317GeometricPrefix_particles_iff tau sourceLabels targetLabels
    iso.lineFinEquiv compatible history completed

/-- The original isomorphism-chart API is unchanged. -/
theorem definition317GeometricGoverning_iso
    {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (terminal : ℝ≥0) (history : AdmissibleHistory d source.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    definition317GeometricGoverning tau sourceLabels terminal history pair =
      definition317GeometricGoverning tau targetLabels terminal
        (admissibleHistoryEquiv iso.lineFinEquiv epsilon terminal history)
        (distinctLabelPairCongr iso.lineFinEquiv pair) :=
  iso.definition317GeometricGoverning_particles tau sourceLabels targetLabels
    iso.lineFinEquiv compatible terminal history pair

end MoleculeDataIso

end
end Boltzmann.Molecule
