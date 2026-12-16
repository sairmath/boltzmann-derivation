module

public import Boltzmann.HardSphere.Section5ComposedTrajectoryEventRegularity
public import Boltzmann.HardSphere.Definition51DisjointPairConfigurationMeasure
public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.HardSphere.AlexanderLinearBadSet
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.Statistical.ConfigurationAppendMeasure
public import Boltzmann.HardSphere.PenroseMolecules

/-!
# Actual composed trajectories and conditional interaction contexts almost everywhere

Locked source: arXiv:2408.07818v3, Definitions 3.7, 3.15, 4.3, 5.1 and 5.3,
and Remark 5.4. Actual finite histories give a countable physical-word cover
of simultaneous events. Genuine restricted word-volume laws and the
all-real-time linear-contact null set prove disjointness of the two actual
event sets on one original initial full-volume AE set. Only finite original
subset carriers are uniformized before all molecule and reduction choices.

The resulting contexts are conditional on the two complete molecule events.
This AE conclusion does not construct the old every-state context builders,
the supplied truncated realization, global covariance, or Proposition 3.25.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory Set Filter
open scoped NNReal

noncomputable section

private theorem actualCertificate_collisionTimesUpTo_finite
    {d n : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {Pro : ModifiedGoverningProperty d n epsilon}
    {initial : Configuration d n}
    (context : SemanticallyCertifiedDefinition43TruncationContext
      d n epsilon tau Lambda Gamma)
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (T : ℝ≥0) :
    (collisionTimesUpTo epsilon certificate.trajectory T).Finite := by
  classical
  have hTU : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have collisionTransfer
      (gamma : RawTrajectory d n)
      (history_eq : restrictTrajectory gamma (T + 1) =
        (certificate.history (T + 1)).1)
      {time : ℝ≥0}
      (collision : CollisionAt epsilon certificate.trajectory time)
      (htime : time ≤ T) :
      CollisionAt epsilon gamma time := by
    have hprefix :
        TrajectoryPrefixEquivalent (T + 1) certificate.trajectory gamma := by
      simpa only [TrajectoryPrefixEquivalent,
        ModifiedDynamicsCertificate.history_val] using history_eq.symm
    obtain ⟨first, second, normal, pairCollision⟩ := collision
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt
        (lt_of_le_of_lt htime hTU) epsilon first second normal).mp pairCollision⟩
  let oracle := context.toDefinition43TruncationContext.reductionOracle
  obtain ⟨witness⟩ := context.reduction_semantically_sound
    (T + 1) (certificate.history (T + 1))
    (oracle.selected (T + 1) (certificate.history (T + 1)))
    (oracle.selected_reduces (T + 1) (certificate.history (T + 1)))
  generalize oracle.selected (T + 1) (certificate.history (T + 1)) = view at witness
  cases witness with
  | zeroLayer gamma _admissible history_eq reduction =>
      refine (Set.finite_empty : (∅ : Set ℝ≥0).Finite).subset ?_
      rintro time ⟨collision, htime⟩
      exact (reduction.not_collisionOccurrence
        ⟨time, ⟨⟨zero_le, htime.trans hTU.le⟩,
          collisionTransfer gamma history_eq collision htime⟩⟩).elim
  | positiveLayers view gamma _admissible history_eq reduction _labels =>
      letI := reduction.collisionEventFintype
      refine (Set.finite_range
        (fun event : CollisionOccurrenceOn epsilon gamma (T + 1) =>
          event.time)).subset ?_
      rintro time ⟨collision, htime⟩
      exact ⟨⟨time, ⟨⟨zero_le, htime.trans hTU.le⟩,
        collisionTransfer gamma history_eq collision htime⟩⟩, rfl⟩

private theorem word_query_eq_freeTransport_zero
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Configuration d M.lineCount) (particle : Fin M.lineCount) :
    definition73PhysicalCollisionWordBranch he labels initialClock queryClock
        word initial particle =
      Kinetic.freeTransport queryClock
        (definition73PhysicalCollisionWordBranch he labels initialClock 0
          word initial particle) := by
  change (definition73PhysicalLineClockMeasurableEquiv labels queryClock).symm
      _ particle = Kinetic.freeTransport queryClock
        ((definition73PhysicalLineClockMeasurableEquiv labels 0).symm _ particle)
  rw [definition73PhysicalLineClockMeasurableEquiv_symm_apply,
    definition73PhysicalLineClockMeasurableEquiv_symm_apply,
    Kinetic.freeTransport_zero]

private theorem actualEvent_fixedWord_linearContact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (context : SemanticallyCertifiedDefinition43TruncationContext
      d M.lineCount epsilon tau Lambda Gamma)
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (he : 0 < epsilon) (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (event : query ∈ velocityDiscontinuityTimes certificate.trajectory) :
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      initial ∈ (definition73PhysicalCollisionWordBranch he labels 0 0 word).source ∧
      ∃ first second : Fin M.lineCount, first ≠ second ∧
        LinearContactAt epsilon
          (definition73PhysicalCollisionWordBranch he labels 0 0 word initial first)
          (definition73PhysicalCollisionWordBranch he labels 0 0 word initial second)
          (query : ℝ) := by
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible,
      actualCertificate_collisionTimesUpTo_finite context certificate query⟩
  obtain ⟨word, _length, member, output⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
      labels query regular
  obtain ⟨first, second, normal, collision⟩ :=
    certificate.admissible.collisionLaw event
  refine ⟨word, member, first, second, collision.precollisional.1, ?_⟩
  have contact := contactAtNormal_dist he.le collision.precollisional.2.1
  rw [← output] at contact
  rw [word_query_eq_freeTransport_zero he labels 0 (query : ℝ) word initial first,
    word_query_eq_freeTransport_zero he labels 0 (query : ℝ) word initial second] at contact
  simpa only [LinearContactAt, Boltzmann.position] using contact

private theorem appended_contacts_mem_linearMultipleContact
    {d n m : ℕ} {epsilon : ℝ}
    (first : Configuration d n) (second : Configuration d m)
    (i j : Fin n) (k l : Fin m) (hij : i ≠ j) (hkl : k ≠ l)
    (time : ℝ)
    (hfirst : LinearContactAt epsilon (first i) (first j) time)
    (hsecond : LinearContactAt epsilon (second k) (second l) time) :
    Statistical.configurationAppendMeasurableEquiv d n m (first, second) ∈
      linearMultipleContactInitialSet d (n + m) epsilon := by
  rw [Statistical.configurationAppendMeasurableEquiv_apply]
  refine ⟨Fin.castAdd m i, Fin.castAdd m j, Fin.natAdd n k, Fin.natAdd n l,
    ?_, ?_, ?_, time, ?_, ?_⟩
  · intro equal
    apply hij
    apply Fin.ext
    exact congrArg (fun index : Fin (n + m) => index.val) equal
  · intro equal
    apply hkl
    apply Fin.ext
    have values := congrArg Fin.val equal
    change n + k.val = n + l.val at values
    omega
  · rintro (⟨equal, _⟩ | ⟨equal, _⟩)
    · have values := congrArg Fin.val equal
      change i.val = n + k.val at values
      omega
    · have values := congrArg Fin.val equal
      change i.val = n + l.val at values
      omega
  · simpa only [Statistical.appendConfiguration_castAdd] using hfirst
  · simpa only [Statistical.appendConfiguration_natAdd] using hsecond

private theorem physicalWordPair_linearMultipleContact_null
    {M K : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (hd : 0 < d) (he : 0 < epsilon)
    (labelsM : NormalizedLineLabeling M) (labelsK : NormalizedLineLabeling K)
    (wordM : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (wordK : List {pair : K.Line × K.Line // pair.1 ≠ pair.2}) :
    let first := definition73PhysicalCollisionWordBranch (d := d) he labelsM 0 0 wordM
    let second := definition73PhysicalCollisionWordBranch (d := d) he labelsK 0 0 wordK
    ((volume : Measure (Configuration d M.lineCount)).prod
      (volume : Measure (Configuration d K.lineCount)))
        ((first.source ×ˢ second.source) ∩
          (fun z => Statistical.configurationAppendMeasurableEquiv d M.lineCount K.lineCount
            (first z.1, second z.2)) ⁻¹'
              linearMultipleContactInitialSet d (M.lineCount + K.lineCount) epsilon) = 0 := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Configuration d M.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Configuration d K.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let first := definition73PhysicalCollisionWordBranch (d := d) he labelsM 0 0 wordM
  let second := definition73PhysicalCollisionWordBranch (d := d) he labelsK 0 0 wordK
  let mu := (volume : Measure (Configuration d M.lineCount)).prod
    (volume : Measure (Configuration d K.lineCount))
  let append := Statistical.configurationAppendMeasurableEquiv d M.lineCount K.lineCount
  let bad := linearMultipleContactInitialSet d (M.lineCount + K.lineCount) epsilon
  change mu ((first.source ×ˢ second.source) ∩
    (fun z => append (first z.1, second z.2)) ⁻¹' bad) = 0
  have appendNull : mu (append ⁻¹' bad) = 0 :=
    (Statistical.measurePreserving_configurationAppendMeasurableEquiv
      d M.lineCount K.lineCount).quasiMeasurePreserving.preimage_null
        (volume_linearMultipleContactInitialSet he)
  have targetNull : ((volume.restrict first.target).prod
      (volume.restrict second.target)) (append ⁻¹' bad) = 0 := by
    rw [Measure.prod_restrict]
    exact Measure.absolutelyContinuous_restrict appendNull
  have firstPreserves : MeasurePreserving first (volume.restrict first.source)
      (volume.restrict first.target) :=
    measurePreserving_definition73PhysicalCollisionWordBranch_restrict
      hd he labelsM 0 0 wordM
  have secondPreserves : MeasurePreserving second (volume.restrict second.source)
      (volume.restrict second.target) :=
    measurePreserving_definition73PhysicalCollisionWordBranch_restrict
      hd he labelsK 0 0 wordK
  have sourceNull := (firstPreserves.prod secondPreserves).quasiMeasurePreserving.preimage_null
    targetNull
  rw [Measure.prod_restrict] at sourceNull
  have intersectionNull := Measure.measure_inter_eq_zero_of_restrict sourceNull
  change mu ((fun z => append (first z.1, second z.2)) ⁻¹' bad ∩
    (first.source ×ˢ second.source)) = 0 at intersectionNull
  simpa only [Set.inter_comm] using intersectionNull

private theorem actualPair_eventTimes_ae_disjoint
    {d n m : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {Pro1 : ModifiedGoverningProperty d n epsilon}
    {Pro2 : ModifiedGoverningProperty d m epsilon}
    (context1 : SemanticallyCertifiedDefinition43TruncationContext
      d n epsilon tau Lambda Gamma)
    (context2 : SemanticallyCertifiedDefinition43TruncationContext
      d m epsilon tau Lambda Gamma)
    (first : ModifiedDynamicsRealization epsilon Pro1)
    (second : ModifiedDynamicsRealization epsilon Pro2) :
    ∀ᵐ z : Configuration d n × Configuration d m
      ∂((volume : Measure (Configuration d n)).prod
        (volume : Measure (Configuration d m))),
      Disjoint (velocityDiscontinuityTimes (first.certificate z.1).trajectory)
        (velocityDiscontinuityTimes (second.certificate z.2).trajectory) := by
  classical
  let M := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin n × Fin n // pair.1 ≠ pair.2})
  let K := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin m × Fin m // pair.1 ≠ pair.2})
  let firstLabels : NormalizedLineLabeling M := Identity.equivFin
  let secondLabels : NormalizedLineLabeling K := Identity.equivFin
  have he : 0 < epsilon := (first.certificate 0).diameter_positive
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2)
    (first.certificate 0).dimension_at_least_two
  let mu := (volume : Measure (Configuration d n)).prod
    (volume : Measure (Configuration d m))
  let bad
      (word1 : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
      (word2 : List {pair : K.Line × K.Line // pair.1 ≠ pair.2}) :
      Set (Configuration d n × Configuration d m) :=
    ((definition73PhysicalCollisionWordBranch he firstLabels 0 0 word1).source ×ˢ
      (definition73PhysicalCollisionWordBranch he secondLabels 0 0 word2).source) ∩
      (fun z => Statistical.configurationAppendMeasurableEquiv d n m
        (definition73PhysicalCollisionWordBranch he firstLabels 0 0 word1 z.1,
          definition73PhysicalCollisionWordBranch he secondLabels 0 0 word2 z.2)) ⁻¹'
        linearMultipleContactInitialSet d (n + m) epsilon
  have null : mu (⋃ word1, ⋃ word2, bad word1 word2) = 0 := by
    apply measure_iUnion_null
    intro word1
    apply measure_iUnion_null
    intro word2
    exact physicalWordPair_linearMultipleContact_null
      hd he firstLabels secondLabels word1 word2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with z outside
  apply Set.disjoint_left.mpr
  intro query firstEvent secondEvent
  obtain ⟨word1, source1, i, j, hij, contact1⟩ :=
    actualEvent_fixedWord_linearContact (M := M) context1
      (first.certificate z.1) he firstLabels query firstEvent
  obtain ⟨word2, source2, k, l, hkl, contact2⟩ :=
    actualEvent_fixedWord_linearContact (M := K) context2
      (second.certificate z.2) he secondLabels query secondEvent
  apply outside
  refine Set.mem_iUnion.mpr ⟨word1, Set.mem_iUnion.mpr ⟨word2, ?_⟩⟩
  exact ⟨⟨source1, source2⟩,
    appended_contacts_mem_linearMultipleContact _ _ i j k l hij hkl
      (query : ℝ) contact1 contact2⟩

open Classical MeasureTheory

private theorem actualSubsetPair_eventTimes_ae_disjoint
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      Disjoint
        (velocityDiscontinuityTimes
          (definition51PartialDynamicsCertificate truncated.partialDynamics first
            (definition51RestrictConfiguration first z0)).trajectory)
        (velocityDiscontinuityTimes
          (definition51PartialDynamicsCertificate truncated.partialDynamics second
            (definition51RestrictConfiguration second z0)).trajectory) := by
  classical
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d first)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d second)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have charts :=
    (measurePreserving_definition51SubsetConfigurationEquiv d first).prod
      (measurePreserving_definition51SubsetConfigurationEquiv d second)
  have coordinates :=
    measurePreserving_definition51DisjointPairConfigurationMeasurableEquiv
      d first second hdisjoint
  have pullback : MeasureTheory.QuasiMeasurePreserving
      (fun z0 : Definition51FullConfiguration d N =>
        (definition51SubsetConfigurationEquiv d first
          (definition51RestrictConfiguration first z0),
        definition51SubsetConfigurationEquiv d second
          (definition51RestrictConfiguration second z0)))
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure (Boltzmann.Configuration d
        (Fintype.card (Definition51SubsetLabel first)))).prod
        (volume : Measure (Boltzmann.Configuration d
          (Fintype.card (Definition51SubsetLabel second))))) := by
    have composite := charts.quasiMeasurePreserving.comp
      (MeasureTheory.QuasiMeasurePreserving.fst
        coordinates.quasiMeasurePreserving)
    simpa only [Function.comp_def, Prod.map,
      definition51DisjointPairConfigurationMeasurableEquiv_first,
      definition51DisjointPairConfigurationMeasurableEquiv_second] using composite
  have pairwise := actualPair_eventTimes_ae_disjoint
    (truncated.truncationContext first) (truncated.truncationContext second)
    (truncated.partialDynamics.realization first)
    (truncated.partialDynamics.realization second)
  exact pullback.ae pairwise

/-- One original full-volume good set makes the same selected truncated
partial trajectories admissible after composition for every layer and every
disjoint original molecule pair. The exceptional set is chosen using only
the finite original subset carrier. -/
theorem ae_definition53ComposedUnionTrajectory_admissible_allMolecules
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell),
        AdmissibleTrajectory epsilon
          (definition53ComposedUnionTrajectory truncated molecules z0) := by
  classical
  have allPairs :
      ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
        ∀ first second : Definition51ParticleSubset N,
          Disjoint first second →
            Disjoint
              (velocityDiscontinuityTimes
                (definition51PartialDynamicsCertificate
                  truncated.partialDynamics first
                  (definition51RestrictConfiguration first z0)).trajectory)
              (velocityDiscontinuityTimes
                (definition51PartialDynamicsCertificate
                  truncated.partialDynamics second
                  (definition51RestrictConfiguration second z0)).trajectory) := by
    apply ae_all_iff.mpr
    intro first
    apply ae_all_iff.mpr
    intro second
    by_cases hdisjoint : Disjoint first second
    · filter_upwards [actualSubsetPair_eventTimes_ae_disjoint
        truncated first second hdisjoint] with z0 hz0
      intro _
      exact hz0
    · exact ae_of_all _ (fun _ impossible => (hdisjoint impossible).elim)
  filter_upwards [allPairs] with z0 hz0
  intro ell molecules
  exact definition53ComposedUnionTrajectory_admissible_of_disjoint_event_times
    truncated molecules z0
    (hz0 molecules.first.particleSet molecules.second.particleSet
      molecules.particleSets_disjoint)

/-- On one original initial-volume good set, both complete original
truncated molecule events supply their actual reductions and the composed
trajectory is admissible. The resulting genuine context is asserted only
on this good set, after all molecule and reduction choices. -/
theorem ae_definition57FixedInteractionContext_nonempty_allMolecules
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (first second : Definition53OneLayerCMolecule N ell),
        Disjoint first.particleSet second.particleSet →
        Definition53TruncatedMoleculeEvent truncated first z0 →
        Definition53TruncatedMoleculeEvent truncated second z0 →
        Nonempty (Definition57FixedInteractionContext truncated first second z0) := by
  filter_upwards [ae_definition53ComposedUnionTrajectory_admissible_allMolecules
    truncated] with z0 admissible
  intro ell first second hdisjoint firstEvent secondEvent
  obtain ⟨firstReduction⟩ := firstEvent
  obtain ⟨secondReduction⟩ := secondEvent
  exact ⟨{
    particleSets_disjoint := hdisjoint
    firstReduction := firstReduction
    secondReduction := secondReduction
    composedAdmissible := admissible ell
      (definition57DisjointMoleculePair first second hdisjoint)
  }⟩

end

end Boltzmann.HardSphere
