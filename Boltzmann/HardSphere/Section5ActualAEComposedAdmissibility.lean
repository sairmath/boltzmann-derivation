module

public import Boltzmann.HardSphere.Section5ActualAEInteractions
public import Boltzmann.HardSphere.Definition51DisjointPairConfigurationMeasure
public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.HardSphere.AlexanderLinearBadSet
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.Statistical.ConfigurationAppendMeasure
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendAdmissible
public import Boltzmann.HardSphere.Section5CausalReplayGoverningNaturality

/-!
# Actual composed subset trajectories are globally admissible almost everywhere

One original full-input conull set precedes every layer, molecule pair and
query. Actual regular certificates give countable physical collision-word
covers of every velocity event. The genuine restricted word-volume laws
exclude simultaneous events of disjoint subsets, uniformly over the finite
subset carrier. Exact particle readers identify the original composed path
with their native append. Its bounded event sections are finite, giving
full-axis admissibility and regularity at every query. No molecule event,
old total realization or semantic reduction context is an input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule MeasureTheory Set Filter
open scoped NNReal
noncomputable section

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
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (regular : ∀ query, RegularTrajectoryOn epsilon certificate.trajectory query)
    (he : 0 < epsilon) (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (event : query ∈ velocityDiscontinuityTimes certificate.trajectory) :
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      initial ∈ (definition73PhysicalCollisionWordBranch he labels 0 0 word).source ∧
      ∃ first second : Fin M.lineCount, first ≠ second ∧
        LinearContactAt epsilon
          (definition73PhysicalCollisionWordBranch he labels 0 0 word initial first)
          (definition73PhysicalCollisionWordBranch he labels 0 0 word initial second)
          (query : ℝ) := by
  obtain ⟨word, _length, member, output⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
      labels query (regular query)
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
    {d n m : ℕ} {epsilon : ℝ}
    {Pro1 : ModifiedGoverningProperty d n epsilon}
    {Pro2 : ModifiedGoverningProperty d m epsilon}
    (hd : 0 < d) (he : 0 < epsilon) :
    ∀ᵐ z : Configuration d n × Configuration d m
      ∂((volume : Measure (Configuration d n)).prod
        (volume : Measure (Configuration d m))),
      ∀ (first : ModifiedDynamicsCertificate epsilon Pro1 z.1)
        (second : ModifiedDynamicsCertificate epsilon Pro2 z.2),
        (∀ query, RegularTrajectoryOn epsilon first.trajectory query) →
        (∀ query, RegularTrajectoryOn epsilon second.trajectory query) →
        Disjoint (velocityDiscontinuityTimes first.trajectory)
          (velocityDiscontinuityTimes second.trajectory) := by
  classical
  let M := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin n × Fin n // pair.1 ≠ pair.2})
  let K := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin m × Fin m // pair.1 ≠ pair.2})
  let firstLabels : NormalizedLineLabeling M := Identity.equivFin
  let secondLabels : NormalizedLineLabeling K := Identity.equivFin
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
  intro first second firstRegular secondRegular
  apply Set.disjoint_left.mpr
  intro query firstEvent secondEvent
  obtain ⟨word1, source1, i, j, hij, contact1⟩ :=
    actualEvent_fixedWord_linearContact (M := M) first firstRegular he firstLabels query firstEvent
  obtain ⟨word2, source2, k, l, hkl, contact2⟩ :=
    actualEvent_fixedWord_linearContact (M := K) second secondRegular he secondLabels query secondEvent
  apply outside
  refine Set.mem_iUnion.mpr ⟨word1, Set.mem_iUnion.mpr ⟨word2, ?_⟩⟩
  exact ⟨⟨source1, source2⟩,
    appended_contacts_mem_linearMultipleContact _ _ i j k l hij hkl
      (query : ℝ) contact1 contact2⟩

private theorem actualSubsetPair_eventTimes_ae_disjoint
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      Disjoint
        (velocityDiscontinuityTimes
          (subsetRawTrajectory hd positive Lambda Gamma first
            (definition51RestrictConfiguration first z0)))
        (velocityDiscontinuityTimes
          (subsetRawTrajectory hd positive Lambda Gamma second
            (definition51RestrictConfiguration second z0))) := by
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
    (n := Fintype.card (Definition51SubsetLabel first))
    (m := Fintype.card (Definition51SubsetLabel second))
    (Pro1 := section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
    (Pro2 := section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
    (by omega : 0 < d) positive
  filter_upwards [pullback.ae pairwise, ae_allSubset_certificates (N := N) hd positive Lambda Gamma]
    with initial independent certificates
  obtain ⟨firstCertificate, firstSame, firstRegular⟩ := certificates first
  obtain ⟨secondCertificate, secondSame, secondRegular⟩ := certificates second
  have disjoint := independent firstCertificate secondCertificate firstRegular secondRegular
  simpa only [firstSame, secondSame] using disjoint

private theorem composedAppend_admissible
    {d leftCount rightCount : ℕ} {epsilon : ℝ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)
    (hleft : AdmissibleTrajectory epsilon left)
    (hright : AdmissibleTrajectory epsilon right)
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left)
      (velocityDiscontinuityTimes right))
    (hdiscrete : IsDiscrete
      (velocityDiscontinuityTimes left ∪ velocityDiscontinuityTimes right)) :
    AdmissibleTrajectory epsilon (toyAppendTrajectory left right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [PiecewiseAffineParticle, ParticleFreeFlightOn,
        toyAppendTrajectory_position_castAdd, toyAppendTrajectory_velocity_castAdd] using
        hleft.piecewiseAffine i
    · simpa only [PiecewiseAffineParticle, ParticleFreeFlightOn,
        toyAppendTrajectory_position_natAdd, toyAppendTrajectory_velocity_natAdd] using
        hright.piecewiseAffine i
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [toyAppendTrajectory_position_castAdd] using hleft.positionContinuous i
    · simpa only [toyAppendTrajectory_position_natAdd] using hright.positionContinuous i
  · intro particle time
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [VelocityLeftContinuousAt, toyAppendTrajectory_velocity_castAdd] using
        hleft.velocityLeftContinuous i time
    · simpa only [VelocityLeftContinuousAt, toyAppendTrajectory_velocity_natAdd] using
        hright.velocityLeftContinuous i time
  · rw [toyAppendTrajectory_discontinuityTimes]
    exact hdiscrete
  · intro time hevent
    rw [toyAppendTrajectory_discontinuityTimes] at hevent
    rcases hevent with hleftEvent | hrightEvent
    · obtain ⟨first, second, normal, hcollision⟩ := hleft.collisionLaw hleftEvent
      refine ⟨Fin.castAdd rightCount first, Fin.castAdd rightCount second, normal,
        toyAppendTrajectory_collision_castAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint hleftEvent ⟨particle, hnot⟩
    · obtain ⟨first, second, normal, hcollision⟩ := hright.collisionLaw hrightEvent
      refine ⟨Fin.natAdd leftCount first, Fin.natAdd leftCount second, normal,
        toyAppendTrajectory_collision_natAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint ⟨particle, hnot⟩ hrightEvent

private def composedLabelSumEquiv {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    (Definition51SubsetLabel molecules.first.particleSet ⊕
      Definition51SubsetLabel molecules.second.particleSet) ≃
        Definition51SubsetLabel molecules.unionParticleSet :=
  Equiv.Finset.union molecules.first.particleSet molecules.second.particleSet
    molecules.particleSets_disjoint

private def composedParticleEquiv {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell) :
    Fin (Fintype.card (Definition51SubsetLabel molecules.first.particleSet) +
      Fintype.card (Definition51SubsetLabel molecules.second.particleSet)) ≃
        Fin (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr
      (Fintype.equivFin (Definition51SubsetLabel molecules.first.particleSet)).symm
      (Fintype.equivFin (Definition51SubsetLabel molecules.second.particleSet)).symm).trans
        ((composedLabelSumEquiv molecules).trans molecules.unionLabelEquivFin))

private theorem composedEventSet_isClosed_of_finite_sections
    (events : Set ℝ≥0)
    (finite : ∀ T : ℝ≥0, (events ∩ Set.Iic T).Finite) :
    IsClosed events := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro time htime
  have outside : time ∉ events ∩ Set.Iic (time + 1) :=
    fun inside => htime inside.1
  filter_upwards [(finite (time + 1)).isClosed.compl_mem_nhds outside,
    Iio_mem_nhds (lt_add_of_pos_right time zero_lt_one)] with query hquery hbefore
  have hle : query ≤ time + 1 := le_of_lt hbefore
  exact fun event => hquery ⟨event, hle⟩

/-- The actual composition reads the original first subset coordinate. -/
theorem composedTrajectory_firstLabel
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (label : Definition51SubsetLabel molecules.first.particleSet) :
    composedUnionTrajectory hd positive Lambda Gamma molecules z0 time
        (molecules.unionLabelEquivFin (molecules.firstLabelInUnion label)) =
      (subsetRawTrajectory hd positive Lambda Gamma
        molecules.first.particleSet
        (definition51RestrictConfiguration molecules.first.particleSet z0))
          time ((Fintype.equivFin _) label) := by
  have hflow := ambientComposedPartialFlowMap_apply_mem
    hd positive Lambda Gamma molecules.composedSubsets time z0 (0 : Fin 2)
    label.1 (by
      simpa only [Definition53DisjointMoleculePair.composedSubsets_zero] using label.2)
  change ambientComposedPartialFlowMap hd positive Lambda Gamma
      molecules.composedSubsets time z0 label.1 =
    (subsetRawTrajectory hd positive Lambda Gamma
      molecules.first.particleSet
      (definition51RestrictConfiguration molecules.first.particleSet z0))
        time ((Fintype.equivFin _) label) at hflow
  simpa only [composedUnionTrajectory,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.firstLabelInUnion, Equiv.coe_fn_mk] using hflow

/-- The actual composition reads the original second subset coordinate. -/
theorem composedTrajectory_secondLabel
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (label : Definition51SubsetLabel molecules.second.particleSet) :
    composedUnionTrajectory hd positive Lambda Gamma molecules z0 time
        (molecules.unionLabelEquivFin (molecules.secondLabelInUnion label)) =
      (subsetRawTrajectory hd positive Lambda Gamma
        molecules.second.particleSet
        (definition51RestrictConfiguration molecules.second.particleSet z0))
          time ((Fintype.equivFin _) label) := by
  have hflow := ambientComposedPartialFlowMap_apply_mem
    hd positive Lambda Gamma molecules.composedSubsets time z0 (1 : Fin 2)
    label.1 (by
      simpa only [Definition53DisjointMoleculePair.composedSubsets_one] using label.2)
  change ambientComposedPartialFlowMap hd positive Lambda Gamma
      molecules.composedSubsets time z0 label.1 =
    (subsetRawTrajectory hd positive Lambda Gamma
      molecules.second.particleSet
      (definition51RestrictConfiguration molecules.second.particleSet z0))
        time ((Fintype.equivFin _) label) at hflow
  simpa only [composedUnionTrajectory,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.secondLabelInUnion, Equiv.coe_fn_mk] using hflow

private theorem composedAppend_conjugate
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (toyAppendTrajectory
        (subsetRawTrajectory hd positive Lambda Gamma
          molecules.first.particleSet
          (definition51RestrictConfiguration molecules.first.particleSet z0))
        (subsetRawTrajectory hd positive Lambda Gamma
          molecules.second.particleSet
          (definition51RestrictConfiguration molecules.second.particleSet z0)))
      (composedUnionTrajectory hd positive Lambda Gamma molecules z0)
      (composedParticleEquiv molecules) := by
  intro time index
  refine Fin.addCases (fun particle => ?_) (fun particle => ?_) index
  · have indexMap : composedParticleEquiv molecules (Fin.castAdd _ particle) =
        molecules.unionLabelEquivFin
          (molecules.firstLabelInUnion ((Fintype.equivFin _).symm particle)) := by
      simp only [composedParticleEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        composedLabelSumEquiv,
        Definition53DisjointMoleculePair.firstLabelInUnion]
      apply congrArg molecules.unionLabelEquivFin
      apply Subtype.ext
      exact congrArg Subtype.val (Equiv.Finset.union_inl
        molecules.particleSets_disjoint ((Fintype.equivFin _).symm particle))
    rw [toyAppendTrajectory_castAdd, indexMap]
    simpa only [Equiv.apply_symm_apply] using
      (composedTrajectory_firstLabel hd positive Lambda Gamma molecules z0 time
        ((Fintype.equivFin _).symm particle)).symm
  · have indexMap : composedParticleEquiv molecules (Fin.natAdd _ particle) =
        molecules.unionLabelEquivFin
          (molecules.secondLabelInUnion ((Fintype.equivFin _).symm particle)) := by
      simp only [composedParticleEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        composedLabelSumEquiv,
        Definition53DisjointMoleculePair.secondLabelInUnion]
      apply congrArg molecules.unionLabelEquivFin
      apply Subtype.ext
      exact congrArg Subtype.val (Equiv.Finset.union_inr
        molecules.particleSets_disjoint ((Fintype.equivFin _).symm particle))
    rw [toyAppendTrajectory_natAdd, indexMap]
    simpa only [Equiv.apply_symm_apply] using
      (composedTrajectory_secondLabel hd positive Lambda Gamma molecules z0 time
        ((Fintype.equivFin _).symm particle)).symm

private theorem eventSections_finite
    {d n : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    (regular : ∀ query, RegularTrajectoryOn epsilon gamma query) (query : ℝ≥0) :
    (velocityDiscontinuityTimes gamma ∩ Set.Iic query).Finite := by
  rw [← (regular query).admissible.collisionTimes_eq]
  exact (regular query).collisionTimesFinite

private theorem composedAppend_regular
    {d n m : ℕ} {epsilon : ℝ} {first : RawTrajectory d n} {second : RawTrajectory d m}
    (firstRegular : ∀ query, RegularTrajectoryOn epsilon first query)
    (secondRegular : ∀ query, RegularTrajectoryOn epsilon second query)
    (disjoint : Disjoint (velocityDiscontinuityTimes first) (velocityDiscontinuityTimes second))
    (query : ℝ≥0) :
    RegularTrajectoryOn epsilon (toyAppendTrajectory first second) query := by
  have firstClosed := composedEventSet_isClosed_of_finite_sections _ (eventSections_finite firstRegular)
  have secondClosed := composedEventSet_isClosed_of_finite_sections _ (eventSections_finite secondRegular)
  have discrete := (firstRegular 0).admissible.discontinuityTimesDiscrete.union
    (secondRegular 0).admissible.discontinuityTimesDiscrete firstClosed secondClosed
  have admissible := composedAppend_admissible first second
    (firstRegular 0).admissible (secondRegular 0).admissible disjoint discrete
  refine ⟨admissible, ?_⟩
  change (collisionTimes epsilon (toyAppendTrajectory first second) ∩ Set.Iic query).Finite
  rw [admissible.collisionTimes_eq, toyAppendTrajectory_discontinuityTimes,
    Set.union_inter_distrib_right]
  exact (eventSections_finite firstRegular query).union (eventSections_finite secondRegular query)

/-- On one original full-input conull set, every original disjoint molecule
pair has its actual composed trajectory globally admissible and regular at
ALL closed horizons. No molecule support or supplied context is required. -/
theorem ae_composedUnionTrajectory_regular_allMolecules
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
        (query : ℝ≥0),
        RegularTrajectoryOn epsilon
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) query := by
  have allPairs :
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ first second : Definition51ParticleSubset N, Disjoint first second →
          Disjoint
            (velocityDiscontinuityTimes (subsetRawTrajectory hd positive Lambda Gamma first
              (definition51RestrictConfiguration first initial)))
            (velocityDiscontinuityTimes (subsetRawTrajectory hd positive Lambda Gamma second
              (definition51RestrictConfiguration second initial))) := by
    apply ae_all_iff.mpr
    intro first
    apply ae_all_iff.mpr
    intro second
    by_cases disjoint : Disjoint first second
    · filter_upwards [actualSubsetPair_eventTimes_ae_disjoint hd positive Lambda Gamma
        first second disjoint] with initial separate
      exact fun _ => separate
    · exact ae_of_all _ (fun _ impossible => (disjoint impossible).elim)
  filter_upwards [allPairs, ae_allSubset_certificates (N := N) hd positive Lambda Gamma]
    with initial separate certificates
  intro ell molecules query
  obtain ⟨firstCertificate, firstSame, firstRegular⟩ := certificates molecules.first.particleSet
  obtain ⟨secondCertificate, secondSame, secondRegular⟩ := certificates molecules.second.particleSet
  have firstRawRegular : ∀ query, RegularTrajectoryOn epsilon
      (subsetRawTrajectory hd positive Lambda Gamma molecules.first.particleSet
        (definition51RestrictConfiguration molecules.first.particleSet initial)) query := by
    simpa only [firstSame] using firstRegular
  have secondRawRegular : ∀ query, RegularTrajectoryOn epsilon
      (subsetRawTrajectory hd positive Lambda Gamma molecules.second.particleSet
        (definition51RestrictConfiguration molecules.second.particleSet initial)) query := by
    simpa only [secondSame] using secondRegular
  apply (composedAppend_conjugate hd positive Lambda Gamma molecules initial).section5_regularTrajectoryOn_map
  exact composedAppend_regular firstRawRegular secondRawRegular
    (separate molecules.first.particleSet molecules.second.particleSet
      molecules.particleSets_disjoint) query

/-- The same unconditional original-input AE producer supplies the native
admissible prefix domain for every positive or negative edge event and every
AL(F) factor, uniformly over all original molecule presentations. -/
theorem ae_composedUnionTrajectory_admissible_allMolecules
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell),
        AdmissibleTrajectory epsilon
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) := by
  filter_upwards [ae_composedUnionTrajectory_regular_allMolecules hd positive Lambda Gamma]
    with initial regular
  exact fun ell molecules => (regular ell molecules 0).admissible

end
end Boltzmann.HardSphere.Section5ActualAE
