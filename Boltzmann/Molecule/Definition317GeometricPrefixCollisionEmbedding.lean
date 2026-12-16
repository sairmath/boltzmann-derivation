module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricPrefixCollisionEmbedding
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem candidate_piece_particle
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling data.incidence}
    {gamma : RawTrajectory d data.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau query}
    {completed : AtomSubmolecule data}
    (realization : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (edge : RetainedSubmoleculeEdge data completed) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (realization.submoleculeRealization.edgeEquiv edge).1)).1.particle =
      labels (data.incidence.lineOfEdge edge.1) := by
  let targetEdge := realization.submoleculeRealization.edgeEquiv edge
  have read := realization.lineRealization.particleLabel_map
    (candidate.data.incidence.maximalOvSegmentOf targetEdge.1)
  have first := candidate.isCMolecule.orientedCSkeletonEdge_firstEdge
    candidate.reduction.moleculeWellFormed.linePathWellFormed
    (candidate.data.incidence.maximalOvSegmentOf targetEdge.1)
  have representative : candidate.isCMolecule.cSkeletonEdgeRepresentative
      (candidate.data.incidence.maximalOvSegmentOf targetEdge.1) = targetEdge.1 :=
    candidate.isCMolecule.cSkeletonEdgeEquivEdge.apply_symm_apply targetEdge.1
  rw [first, representative] at read
  change _ = labels (realization.lineRealization.lineEquiv targetEdge.line.1) at read
  rw [realization.atomIncidentLine_map targetEdge.line,
    realization.submoleculeRealization.lineOfEdge_map edge] at read
  exact read

private theorem candidate_event_pair
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling data.incidence}
    {gamma : RawTrajectory d data.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau query}
    {completed : AtomSubmolecule data}
    (realization : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (atom : RetainedSubmoleculeAtom data completed) :
    (candidate.reduction.events.collisionEquiv
      ⟨realization.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩).particlePair =
      Sym2.map labels (data.incidence.lineEndpoints
        realization.submoleculeRealization.ambientWellFormed.atomsHaveTwoBottomPorts atom.1) := by
  let r := realization.submoleculeRealization
  let pair := data.incidence.bottomPortPair r.ambientWellFormed.atomsHaveTwoBottomPorts atom.1
  let collisionAtom : candidate.data.incidence.CollisionAtom := ⟨r.atomEquiv atom, candidate.isCMolecule _⟩
  have participates (port : data.incidence.Port)
      (member : port ∈ data.incidence.bottomPortsAt atom.1) :
      ParticleParticipatesInCollisionAt epsilon gamma
        (candidate.reduction.events.collisionEquiv collisionAtom).time
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge port))) := by
    have base := (data.incidence.mem_bottomPortsAt atom.1 port).mp member
    let retained : RetainedSubmoleculePort data completed := ⟨port, base.1 ▸ atom.2⟩
    have atomEq : retained.atom = atom := Subtype.ext base.1
    have incident : candidate.data.incidence.EdgeAtAtomOnSide collisionAtom.1 .bottom
        (r.edgeEquiv retained.edge).1 := by
      rw [candidate.data.incidence.edgeAtAtomOnSide_iff]
      refine ⟨r.portEquiv retained, ?_, ?_, ?_⟩
      · rw [r.portAtom_map, atomEq]
      · exact (r.portSide_map retained).trans base.2
      · exact r.portEdge_map retained
    have touch := candidate.reduction.collision_incidence collisionAtom
      (candidate.data.incidence.maximalOvSegmentOf (r.edgeEquiv retained.edge).1) .bottom
      ⟨_, candidate.data.incidence.mem_maximalOvSegmentOf _, incident⟩
    have result := touch.2
    rw [candidate_piece_particle realization retained.edge] at result
    exact result
  obtain ⟨firstPartner, firstNormal, firstCollision⟩ := participates pair.first pair.first_mem
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ := participates pair.second pair.second_mem
  have different : labels (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) ≠
      labels (data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) :=
    fun equal => pair.lineOfPortEdge_ne r.ambientWellFormed.linePathWellFormed (labels.injective equal)
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact (different same.1).elim
  · have collision : CollisionAtPair epsilon gamma
        (candidate.reduction.events.collisionEquiv collisionAtom).time
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge pair.second))) firstNormal := by
      simpa only [swapped.2] using firstCollision
    rw [(candidate.reduction.events.collisionEquiv collisionAtom).particlePair_eq_of_collisionAtPair collision]
    rfl

private def strictEventEquiv
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (query : ℝ≥0) :
    {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ≃
      CollisionOccurrenceOn epsilon (historyFreeContinuation (restrictTrajectory gamma query)) query where
  toFun event := ⟨event.1.time, event.1.time_mem_window,
    (collisionAt_historyFreeContinuation_iff admissible query event.1.time).mpr
      ⟨event.2, event.1.collisionAt⟩⟩
  invFun event := ⟨⟨event.time, event.time_mem_window,
    ((collisionAt_historyFreeContinuation_iff admissible query event.time).mp event.collisionAt).2⟩,
    ((collisionAt_historyFreeContinuation_iff admissible query event.time).mp event.collisionAt).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem strictEventEquiv_pair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (query : ℝ≥0)
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    (strictEventEquiv admissible query event).particlePair = event.1.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  have same : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation _
  have contact := (same.collisionAtPair_iff_of_lt event.2 epsilon first second normal).mpr collision
  exact ((strictEventEquiv admissible query event).particlePair_eq_of_collisionAtPair contact).trans
    (event.1.particlePair_eq_of_collisionAtPair collision).symm

/-- Every actual strict-past collision is mapped injectively to its selected
ambient C atom, preserving the complete unordered physical pair. The mapping
is derived from the arbitrary geometric relative witness; it does not identify
that subset with an ambient reduction's chronological completed set. -/
theorem strictCollisionEmbedding
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {gamma : RawTrajectory d data.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed) :
    ∃ embedding : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ↪ data.incidence.Atom,
      ∀ event, embedding event ∈ completed ∧ data.incidence.atomKind (embedding event) = .C ∧
        event.1.particlePair = Sym2.map labels
          (data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts (embedding event)) := by
  rcases geometry with ⟨zero, _empty⟩ | ⟨candidate, ⟨realization⟩⟩
  · subst query
    have absent (event : {event : CollisionOccurrenceOn epsilon gamma 0 // event.time < 0}) : False :=
      not_lt_zero event.2
    exact ⟨⟨fun event => (absent event).elim, fun event => (absent event).elim⟩,
      fun event => (absent event).elim⟩
  · let atomAt := fun event => candidate.reduction.events.collisionEquiv.symm
      (strictEventEquiv admissible query event)
    let selected := fun event => realization.submoleculeRealization.atomEquiv.symm (atomAt event).1
    let embedding : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ↪ data.incidence.Atom :=
      { toFun := fun event => (selected event).1
        inj' := by
          intro first second equal
          have selectedEq : selected first = selected second := Subtype.ext equal
          have atomEq : atomAt first = atomAt second := Subtype.ext
            (realization.submoleculeRealization.atomEquiv.symm.injective selectedEq)
          exact (strictEventEquiv admissible query).injective
            (candidate.reduction.events.collisionEquiv.symm.injective atomEq) }
    refine ⟨embedding, fun event => ⟨(selected event).2, ?_, ?_⟩⟩
    · have kind := realization.submoleculeRealization.atomKind_map (selected event)
      rw [Equiv.apply_symm_apply] at kind
      exact kind.symm.trans (atomAt event).2
    · have pair := candidate_event_pair realization (selected event)
      have same : (⟨realization.submoleculeRealization.atomEquiv (selected event),
          candidate.isCMolecule _⟩ : candidate.data.incidence.CollisionAtom) = atomAt event :=
        Subtype.ext (realization.submoleculeRealization.atomEquiv.apply_symm_apply _)
      rw [same, Equiv.apply_symm_apply] at pair
      exact (strictEventEquiv_pair admissible query event).symm.trans pair

private theorem gate_pair_eq_endpoints
    {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) {atom : data.incidence.Atom}
    (incident : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    pair.1 = Sym2.map labels (data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom) := by
  obtain ⟨first, second, equal, firstOn, secondOn⟩ := incident
  have firstMember := (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom first).mpr firstOn
  have secondMember := (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom second).mpr secondOn
  simp only [RawIncidence.lineEndpoints, Sym2.mem_iff] at firstMember secondMember
  rcases firstMember with firstEq | firstEq <;> rcases secondMember with secondEq | secondEq
  · exact False.elim (pair.2 (by rw [equal, firstEq, secondEq]; exact Sym2.mk_isDiag_iff.mpr rfl))
  · simp only [equal, firstEq, secondEq, RawIncidence.lineEndpoints, Sym2.map_mk]
  · rw [equal, firstEq, secondEq, RawIncidence.lineEndpoints, Sym2.map_mk]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  · exact False.elim (pair.2 (by rw [equal, firstEq, secondEq]; exact Sym2.mk_isDiag_iff.mpr rfl))

/-- Adjoining the currently accepted pair gives a genuine spanning-edge
embedding into the ambient collision multigraph. Strict historical events
remain distinct, even for repeated pairs, and the new edge is the gate's
actual unselected atom. No equality of completed subsets is assumed. -/
theorem augmentedStrictCollisionEmbedding
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {gamma : RawTrajectory d data.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory gamma query) completed)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (gate : MoleculePrescribedGate data labels completed pair) :
    ∃ embedding : Option {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ↪ data.incidence.Atom,
      ∀ edge, data.incidence.atomKind (embedding edge) = .C ∧
        Sym2.map labels (data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts (embedding edge)) =
          match edge with | none => pair.1 | some event => event.1.particlePair := by
  obtain ⟨past, pastRead⟩ := strictCollisionEmbedding wf labels admissible geometry
  obtain ⟨atom, ready, incident⟩ := gate
  have absent (event) : past event ≠ atom := by
    intro equal
    exact ready.2.1 (equal ▸ (pastRead event).1)
  let embedding : Option {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} ↪ data.incidence.Atom :=
    { toFun := fun edge => edge.elim atom past
      inj' := by
        intro first second same
        cases first with
        | none =>
            cases second with
            | none => rfl
            | some second => exact False.elim (absent second same.symm)
        | some first =>
            cases second with
            | none => exact False.elim (absent first same)
            | some second => exact congrArg some (past.injective same) }
  refine ⟨embedding, ?_⟩
  intro edge
  cases edge with
  | none => exact ⟨ready.1, (gate_pair_eq_endpoints wf labels pair incident).symm⟩
  | some event => exact ⟨(pastRead event).2.1, (pastRead event).2.2.symm⟩

end
end Boltzmann.Molecule.Definition317GeometricPrefixCollisionEmbedding
