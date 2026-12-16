module

public import Boltzmann.HardSphere.Section5CausalReplayCertificateTransport
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# Replay transport through actual atoms, lines and parent order

The prescribed collision rule uses atom kind, parent paths and physical
line incidence. Free/fixed end decorations, initial links and displayed
layer names do not enter that rule. This is the precise transport needed
when an ordinary temporal cut frees a consumed end of a source piece.
The hypotheses are structural carrier maps, never governing or flow
identities. The constructed rule retains its strict finite history and
original non-strict physical collision test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5AtomLineTransport
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

private theorem ready_iff
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom)
    (parents : ∀ parent child, target.incidence.Parent (atoms parent) (atoms child) ↔
      source.incidence.Parent parent child)
    (completed : AtomSubmolecule source) (atom : source.incidence.Atom) :
    IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom) ↔
      IsEnabledNextCollisionAtom source completed atom := by
  have descendants (child parent : source.incidence.Atom) :
      target.incidence.IsDescendant (atoms child) (atoms parent) ↔
        source.incidence.IsDescendant child parent := by
    change Relation.ReflTransGen target.incidence.Parent (atoms parent) (atoms child) ↔
      Relation.ReflTransGen source.incidence.Parent parent child
    constructor
    · intro relation
      have back := Relation.ReflTransGen.lift atoms.symm
        (fun first second relation => by
          apply (parents (atoms.symm first) (atoms.symm second)).mp
          simpa only [Equiv.apply_symm_apply] using relation) _ _ relation
      change Relation.ReflTransGen source.incidence.Parent
        (atoms.symm (atoms parent)) (atoms.symm (atoms child)) at back
      simpa only [Equiv.symm_apply_apply] using back
    · exact fun relation => Relation.ReflTransGen.lift atoms
        (fun first second relation => (parents first second).mpr relation) _ _ relation
  have proper : (properDescendantsOf source atom).map atoms.toEmbedding =
      properDescendantsOf target (atoms atom) := by
    ext child
    obtain ⟨child, rfl⟩ := atoms.surjective child
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_properDescendantsOf,
      atoms.injective.ne_iff, descendants]
  rw [IsEnabledNextCollisionAtom, IsEnabledNextCollisionAtom, kinds, ← proper]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.map_subset_map]

private theorem pair_iff
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (lines : source.incidence.Line ≃ target.incidence.Line)
    (onLine : ∀ atom line, target.incidence.AtomOnLine (atoms atom) (lines line) ↔
      source.incidence.AtomOnLine atom line)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (naming : ∀ line, targetLabels (lines line) = particles (sourceLabels line))
    (pair : DistinctParticlePair source.incidence.lineCount) (atom : source.incidence.Atom) :
    NormalizedParticlePairIntersectsAtAtom target targetLabels
        (distinctLabelPairCongr particles pair) (atoms atom) ↔
      NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom := by
  constructor
  · rintro ⟨first, second, equal, firstOn, secondOn⟩
    obtain ⟨first, rfl⟩ := lines.surjective first
    obtain ⟨second, rfl⟩ := lines.surjective second
    refine ⟨first, second, ?_, (onLine atom first).mp firstOn, (onLine atom second).mp secondOn⟩
    apply (sym2CongrEquiv particles).injective
    change Sym2.map particles pair.1 = Sym2.map particles (Sym2.mk (sourceLabels first) (sourceLabels second))
    simpa only [distinctLabelPairCongr_coe, Sym2.map_mk, naming] using equal
  · rintro ⟨first, second, equal, firstOn, secondOn⟩
    refine ⟨lines first, lines second, ?_, (onLine atom first).mpr firstOn, (onLine atom second).mpr secondOn⟩
    change Sym2.map particles pair.1 = _
    rw [equal, Sym2.map_mk, naming, naming]

private theorem replay_forward
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (ready : ∀ completed atom, IsEnabledNextCollisionAtom source completed atom →
      IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom))
    (intersects : ∀ pair atom, NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom →
      NormalizedParticlePairIntersectsAtAtom target targetLabels (distinctLabelPairCongr particles pair) (atoms atom))
    {completed final : AtomSubmolecule source}
    {word : List (DistinctParticlePair source.incidence.lineCount)}
    (replay : Section5PrescribedAtomReplay source sourceLabels completed word final) :
    Section5PrescribedAtomReplay target targetLabels (completed.map atoms.toEmbedding)
      (word.map (distinctLabelPairCongr particles)) (final.map atoms.toEmbedding) := by
  induction replay with
  | nil => exact .nil _
  | cons pair atom isReady onLines _rest ih =>
      apply Section5PrescribedAtomReplay.cons
        (distinctLabelPairCongr particles pair) (atoms atom)
        (ready _ atom isReady) (intersects pair atom onLines)
      simpa only [Finset.map_insert, Equiv.toEmbedding_apply] using ih

private theorem finite_gate_iff
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List (DistinctParticlePair data.incidence.lineCount))
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGateForReductionView data labels (section5FiniteReplayView data labels word) pair ↔
      ∃ completed, Section5PrescribedAtomReplay data labels ∅ word completed ∧
        MoleculePrescribedGate data labels completed pair := by
  by_cases success : ∃ completed, Section5PrescribedAtomReplay data labels ∅ word completed
  · obtain ⟨completed, replay⟩ := success
    rw [section5FiniteReplayView_gate_iff_of_replay path labels replay]
    constructor
    · exact fun gate => ⟨completed, replay, gate⟩
    · rintro ⟨other, otherReplay, gate⟩
      rwa [replay.final_eq path otherReplay]
  · rw [(section5FiniteReplayView_eq_outside_iff data labels word).mpr success]
    constructor
    · exact False.elim
    · rintro ⟨completed, replay, _gate⟩
      exact success ⟨completed, replay⟩

private theorem pair_roundtrip {N N' : ℕ} (particles : Fin N ≃ Fin N')
    (pair : DistinctParticlePair N') :
    distinctLabelPairCongr particles (distinctLabelPairCongr particles.symm pair) = pair := by
  apply Subtype.ext
  change Sym2.map particles (Sym2.map particles.symm pair.1) = pair.1
  rw [Sym2.map_map]
  have inverse : particles ∘ particles.symm = id := funext particles.apply_symm_apply
  rw [inverse, Sym2.map_id]
  rfl

private theorem atoms_roundtrip {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom) (completed : AtomSubmolecule target) :
    (completed.map atoms.symm.toEmbedding).map atoms.toEmbedding = completed := by
  ext atom
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem finite_gate_forward
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (sourcePath : source.incidence.LinePathWellFormed)
    (targetPath : target.incidence.LinePathWellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (ready : ∀ completed atom, IsEnabledNextCollisionAtom source completed atom →
      IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom))
    (intersects : ∀ pair atom, NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom →
      NormalizedParticlePairIntersectsAtAtom target targetLabels (distinctLabelPairCongr particles pair) (atoms atom))
    (word : List (DistinctParticlePair source.incidence.lineCount))
    (pair : DistinctParticlePair source.incidence.lineCount)
    (gate : MoleculePrescribedGateForReductionView source sourceLabels
      (section5FiniteReplayView source sourceLabels word) pair) :
    MoleculePrescribedGateForReductionView target targetLabels
      (section5FiniteReplayView target targetLabels (word.map (distinctLabelPairCongr particles)))
        (distinctLabelPairCongr particles pair) := by
  obtain ⟨completed, replay, atom, enabled, onLines⟩ :=
    (finite_gate_iff sourcePath sourceLabels word pair).mp gate
  apply (finite_gate_iff targetPath targetLabels _ _).mpr
  refine ⟨completed.map atoms.toEmbedding, ?_, atoms atom, ready _ atom enabled, intersects pair atom onLines⟩
  simpa only [Finset.map_empty] using replay_forward atoms sourceLabels targetLabels particles ready intersects replay

private theorem finite_gate_map_iff
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (sourcePath : source.incidence.LinePathWellFormed)
    (targetPath : target.incidence.LinePathWellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (ready : ∀ completed atom, IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom) ↔
      IsEnabledNextCollisionAtom source completed atom)
    (intersects : ∀ pair atom, NormalizedParticlePairIntersectsAtAtom target targetLabels
      (distinctLabelPairCongr particles pair) (atoms atom) ↔
        NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom)
    (word : List (DistinctParticlePair source.incidence.lineCount))
    (pair : DistinctParticlePair source.incidence.lineCount) :
    MoleculePrescribedGateForReductionView target targetLabels
        (section5FiniteReplayView target targetLabels (word.map (distinctLabelPairCongr particles)))
          (distinctLabelPairCongr particles pair) ↔
      MoleculePrescribedGateForReductionView source sourceLabels
        (section5FiniteReplayView source sourceLabels word) pair := by
  constructor
  · intro gate
    have inverseReady (completed : AtomSubmolecule target) (atom : target.incidence.Atom)
        (enabled : IsEnabledNextCollisionAtom target completed atom) :
        IsEnabledNextCollisionAtom source (completed.map atoms.symm.toEmbedding) (atoms.symm atom) := by
      apply (ready _ _).mp
      simpa only [atoms_roundtrip, Equiv.apply_symm_apply] using enabled
    have inverseIntersects (pair : DistinctParticlePair target.incidence.lineCount) (atom : target.incidence.Atom)
        (onLines : NormalizedParticlePairIntersectsAtAtom target targetLabels pair atom) :
        NormalizedParticlePairIntersectsAtAtom source sourceLabels
          (distinctLabelPairCongr particles.symm pair) (atoms.symm atom) := by
      apply (intersects _ _).mp
      simpa only [pair_roundtrip, Equiv.apply_symm_apply] using onLines
    have back := finite_gate_forward atoms.symm targetPath sourcePath targetLabels sourceLabels particles.symm
      inverseReady inverseIntersects _ _ gate
    have inversePair (p : DistinctParticlePair source.incidence.lineCount) :
        distinctLabelPairCongr particles.symm (distinctLabelPairCongr particles p) = p := by
      simpa only [Equiv.symm_symm] using pair_roundtrip particles.symm p
    have wordBack : (word.map (distinctLabelPairCongr particles)).map
        (distinctLabelPairCongr particles.symm) = word := by
      simp only [List.map_map, Function.comp_def, inversePair]
      change word.map id = word
      exact List.map_id word
    simpa only [wordBack, inversePair] using back
  · exact finite_gate_forward atoms sourcePath targetPath sourceLabels targetLabels particles
      (fun completed atom => (ready completed atom).mpr)
      (fun pair atom => (intersects pair atom).mpr) word pair

private theorem actual_decision
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (sourcePath : source.incidence.LinePathWellFormed)
    (targetPath : target.incidence.LinePathWellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (ready : ∀ completed atom, IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom) ↔
      IsEnabledNextCollisionAtom source completed atom)
    (intersects : ∀ pair atom, NormalizedParticlePairIntersectsAtAtom target targetLabels
      (distinctLabelPairCongr particles pair) (atoms atom) ↔
        NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d source.incidence.lineCount}
    {delta : RawTrajectory d target.incidence.lineCount}
    (conjugacy : TrajectoryConjugate gamma delta particles)
    (sourceRegular : RegularTrajectoryOn epsilon gamma query)
    (targetRegular : RegularTrajectoryOn epsilon delta query)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    targetRegular.section5ReplayDecision targetLabels (distinctLabelPairCongr particles pair) =
      sourceRegular.section5ReplayDecision sourceLabels pair := by
  unfold RegularTrajectoryOn.section5ReplayDecision RegularTrajectoryOn.section5ReplayView
  rw [← conjugacy.section5DistinctCollisionWord_map sourceRegular targetRegular]
  congr 1
  exact propext (finite_gate_map_iff atoms sourcePath targetPath sourceLabels targetLabels particles
    ready intersects _ pair)

private theorem governing_eq
    {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (sourcePath : source.incidence.LinePathWellFormed)
    (targetPath : target.incidence.LinePathWellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (ready : ∀ completed atom, IsEnabledNextCollisionAtom target (completed.map atoms.toEmbedding) (atoms atom) ↔
      IsEnabledNextCollisionAtom source completed atom)
    (intersects : ∀ pair atom, NormalizedParticlePairIntersectsAtAtom target targetLabels
      (distinctLabelPairCongr particles pair) (atoms atom) ↔
        NormalizedParticlePairIntersectsAtAtom source sourceLabels pair atom)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (history : AdmissibleHistory d source.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    section5CausalReplayGoverning targetLabels query
        (admissibleHistoryEquiv particles epsilon query history)
        (distinctLabelPairCongr particles pair) =
      section5CausalReplayGoverning sourceLabels query history pair := by
  have gates : Section5CausalReplayGate targetLabels
      (admissibleHistoryEquiv particles epsilon query history) (distinctLabelPairCongr particles pair) ↔
        Section5CausalReplayGate sourceLabels history pair := by
    constructor
    · rintro ⟨delta, targetRegular, targetSame, targetGate⟩
      let gamma := finiteLabelTrajectoryEquiv particles.symm delta
      have conjugacy : TrajectoryConjugate gamma delta particles := fun _ _ => rfl
      let sourceRegular := conjugacy.symm.section5_regularTrajectoryOn_map targetRegular
      have sourceSame : restrictTrajectory gamma query = history.1 := by
        funext time particle
        have same := congrFun (congrFun targetSame time) (particles particle)
        change delta time.1 (particles particle) = history.1 time (particles.symm (particles particle)) at same
        change delta time.1 (particles particle) = history.1 time particle
        simpa only [Equiv.symm_apply_apply] using same
      refine ⟨gamma, sourceRegular, sourceSame, ?_⟩
      exact (actual_decision atoms sourcePath targetPath sourceLabels targetLabels particles
        ready intersects conjugacy sourceRegular targetRegular pair).symm.trans targetGate
    · rintro ⟨gamma, sourceRegular, sourceSame, sourceGate⟩
      let delta := finiteLabelTrajectoryEquiv particles gamma
      have conjugacy : TrajectoryConjugate gamma delta particles := by
        intro time particle
        change gamma time particle = gamma time (particles.symm (particles particle))
        rw [Equiv.symm_apply_apply]
      let targetRegular := conjugacy.section5_regularTrajectoryOn_map sourceRegular
      have targetSame : restrictTrajectory delta query =
          (admissibleHistoryEquiv particles epsilon query history).1 := by
        funext time particle
        exact congrFun (congrFun sourceSame time) (particles.symm particle)
      refine ⟨delta, targetRegular, targetSame, ?_⟩
      exact (actual_decision atoms sourcePath targetPath sourceLabels targetLabels particles
        ready intersects conjugacy sourceRegular targetRegular pair).trans sourceGate
  unfold section5CausalReplayGoverning
  exact congrArg (fun proposition : Prop => decide proposition) (propext gates)

/-- The actual selected replay flows are conjugate over one initial-volume
conull set before every time. Only genuine atom/line bijections, kind,
parent and incidence readers are inputs; neither end-mark preservation nor
an assumed governing/flow identity is required. -/
theorem ae_selectedReplay_of_atomLineCorrespondence
    {source target : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (lines : source.incidence.Line ≃ target.incidence.Line)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom)
    (parents : ∀ parent child, target.incidence.Parent (atoms parent) (atoms child) ↔
      source.incidence.Parent parent child)
    (onLine : ∀ atom line, target.incidence.AtomOnLine (atoms atom) (lines line) ↔
      source.incidence.AtomOnLine atom line)
    (sourcePath : source.incidence.LinePathWellFormed)
    (targetPath : target.incidence.LinePathWellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (naming : ∀ line, targetLabels (lines line) = particles (sourceLabels line))
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      ∀ time : ℝ≥0, ∀ particle : Fin source.incidence.lineCount,
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning sourceLabels)).trajectory
            (fun p => initial (particles p)) time particle =
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning targetLabels)).trajectory initial time (particles particle) := by
  let S := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) sourceLabels)
  let T := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  have preserving : MeasurePreserving
      (fun initial : Configuration d target.incidence.lineCount => fun p => initial (particles p)) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin source.incidence.lineCount => PhasePoint d) particles.symm using 1
    funext initial particle
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply particles.symm
        (β := fun _ : Fin source.incidence.lineCount => PhasePoint d) initial (particles particle)).symm
  filter_upwards
    [preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp S.exceptional_null),
     measure_eq_zero_iff_ae_notMem.mp T.exceptional_null] with initial goodS goodT
  intro time particle
  let sourceCertificate := S.certificate (fun p => initial (particles p)) goodS
  let targetCertificate := T.certificate initial goodT
  let moved : ModifiedDynamicsCertificate epsilon (section5CausalReplayGoverning targetLabels) initial := by
    apply ModifiedDynamicsCertificate.reindex_of_governing_compatibility particles sourceCertificate
    intro query historyS historyT same pair
    have historyEq : admissibleHistoryEquiv particles epsilon query historyS = historyT := by
      apply Subtype.ext
      funext time particle
      change historyS.1 time (particles.symm particle) = historyT.1 time particle
      simpa only [Equiv.apply_symm_apply] using same time (particles.symm particle)
    rw [← historyEq]
    exact (governing_eq atoms sourcePath targetPath sourceLabels targetLabels particles
      (ready_iff atoms kinds parents) (pair_iff atoms lines onLine sourceLabels targetLabels particles naming)
      historyS pair).symm
  have conjugacy : TrajectoryConjugate sourceCertificate.trajectory moved.trajectory particles := by
    intro query particle
    change sourceCertificate.trajectory query particle =
      sourceCertificate.trajectory query (particles.symm (particles particle))
    rw [Equiv.symm_apply_apply]
  have finiteS := sourceCertificate.regularTrajectoryOn_of_notMem_exceptional goodS time
  have finiteT := targetCertificate.regularTrajectoryOn_of_notMem_exceptional goodT time
  have history := moved.prefixEquivalent_of_finiteCollisions targetCertificate rfl time
    (conjugacy.section5_regularTrajectoryOn_map finiteS).collisionTimesFinite finiteT.collisionTimesFinite
  have equal := congrFun ((trajectoryPrefixEquivalent_iff.mp history) time le_rfl) (particles particle)
  have sourceTrajectory : S.trajectory (fun p => initial (particles p)) = sourceCertificate.trajectory :=
    S.extendTrajectory_eq_certificate _ goodS
  have targetTrajectory : T.trajectory initial = targetCertificate.trajectory := T.extendTrajectory_eq_certificate _ goodT
  change S.trajectory _ time particle = T.trajectory _ time (particles particle)
  rw [sourceTrajectory, targetTrajectory]
  exact (conjugacy time particle).trans equal

end
end Boltzmann.HardSphere.Section5AtomLineTransport
