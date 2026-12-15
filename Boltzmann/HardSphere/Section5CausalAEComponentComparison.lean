module

public import Boltzmann.HardSphere.Section5CausalPairSubsystemNoCross
public import Boltzmann.HardSphere.AlexanderWellDefinedness
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure
public import Boltzmann.HardSphere.ClusterExpansion

/-!
# Causal component trajectories on a common conull initial domain

For the selected Alexander realization of the concrete causal governing rule,
pair-union noninteraction implies closed-prefix component comparison on one
original-volume good set, before every query and complete component family.
The proof supplies genuine certificates and finite histories internally.
Legacy total-certificate families, molecule events and weighted identities
remain separate interfaces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

private theorem causalAE_allCanonicalInitials_good
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      definition51FullConfigurationEquiv d N z0 ∉
        alexanderDynamicalExceptionalSet d N epsilon ∧
      ∀ lambda : Definition51ParticleSubset N,
        definition51SubsetConfigurationEquiv d lambda
            (definition51RestrictConfiguration lambda z0) ∉
          alexanderDynamicalExceptionalSet d
            (Fintype.card (Definition51SubsetLabel lambda)) epsilon := by
  classical
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  have regularAE (M : ℕ) :
      ∀ᵐ Z : Boltzmann.Configuration d M ∂volume,
        Z ∉ alexanderDynamicalExceptionalSet d M epsilon := by
    exact measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet
        (d := d) (N := M) hepsilon)
  have projectedQMP (lambda : Definition51ParticleSubset N) :
      MeasureTheory.QuasiMeasurePreserving
        (fun z : Definition51FullConfiguration d N =>
          definition51SubsetConfigurationEquiv d lambda
            (definition51RestrictConfiguration lambda z))
        (volume : Measure (Definition51FullConfiguration d N))
        (volume : Measure (Boltzmann.Configuration d
          (Fintype.card (Definition51SubsetLabel lambda)))) := by
    letI : SigmaFinite
        (volume : Measure (Definition51PartialConfiguration d lambda)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    letI : SigmaFinite
        (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    have splitQMP :=
      (measurePreserving_definition51SplitConfigurationMeasurableEquiv
        d lambda).quasiMeasurePreserving
    have selectedQMP := MeasureTheory.QuasiMeasurePreserving.fst splitQMP
    have composed :=
      (measurePreserving_definition51SubsetConfigurationEquiv
        d lambda).quasiMeasurePreserving.comp selectedQMP
    simpa only [Function.comp_def,
      definition51SplitConfigurationMeasurableEquiv_apply,
      definition51SplitConfiguration, Equiv.coe_fn_mk] using composed
  have fullAE :
      ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
        definition51FullConfigurationEquiv d N z0 ∉
          alexanderDynamicalExceptionalSet d N epsilon :=
    (measurePreserving_definition51FullConfigurationEquiv
      d N).quasiMeasurePreserving.ae (regularAE N)
  have everySubset :
      ∀ lambda : Definition51ParticleSubset N,
        ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
          definition51SubsetConfigurationEquiv d lambda
              (definition51RestrictConfiguration lambda z0) ∉
            alexanderDynamicalExceptionalSet d
              (Fintype.card (Definition51SubsetLabel lambda)) epsilon := by
    intro lambda
    exact (projectedQMP lambda).ae
      (regularAE (Fintype.card (Definition51SubsetLabel lambda)))
  have subsetsAE :
      ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
        ∀ lambda : Definition51ParticleSubset N,
          definition51SubsetConfigurationEquiv d lambda
              (definition51RestrictConfiguration lambda z0) ∉
            alexanderDynamicalExceptionalSet d
              (Fintype.card (Definition51SubsetLabel lambda)) epsilon :=
    ae_all_iff.mpr everySubset
  filter_upwards [fullAE, subsetsAE] with z0 fullGood subsetsGood
  exact ⟨fullGood, subsetsGood⟩


private theorem causalAE_canonicalSubsetEmbedding
    {d N : ℕ} {epsilon : ℝ}
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51FullConfiguration d N)
    (Pro : ModifiedGoverningProperty d
      (Fintype.card (Definition51SubsetLabel lambda)) epsilon)
    (certificate : ModifiedDynamicsCertificate epsilon Pro
      (definition51SubsetConfigurationEquiv d lambda
        (definition51RestrictConfiguration lambda z0))) :
    ∃ embedding :
        Fin (Fintype.card (Definition51SubsetLabel lambda)) ↪ Fin N,
      (embedding : Fin (Fintype.card (Definition51SubsetLabel lambda)) → Fin N) =
        (fun i => definition46ParticleLabelEquivFin N
          (((Fintype.equivFin (Definition51SubsetLabel lambda)).symm i).1)) ∧
      (∀ particle : Fin N,
        particle ∈ Set.range embedding ↔
          (definition46ParticleLabelEquivFin N).symm particle ∈ lambda) ∧
      (fun i => definition51FullConfigurationEquiv d N z0 (embedding i)) =
        definition51SubsetConfigurationEquiv d lambda
          (definition51RestrictConfiguration lambda z0) ∧
      ∃ literalCertificate : ModifiedDynamicsCertificate epsilon Pro
          (fun i => definition51FullConfigurationEquiv d N z0 (embedding i)),
        literalCertificate.trajectory = certificate.trajectory := by
  classical
  let labels := Fintype.equivFin (Definition51SubsetLabel lambda)
  let fullLabels := definition46ParticleLabelEquivFin N
  let embedding :
      Fin (Fintype.card (Definition51SubsetLabel lambda)) ↪ Fin N :=
    ⟨fun i => fullLabels (labels.symm i).1, by
      intro i j same
      apply labels.symm.injective
      apply Subtype.ext
      exact fullLabels.injective same⟩
  have range_eq (particle : Fin N) :
      particle ∈ Set.range embedding ↔
        fullLabels.symm particle ∈ lambda := by
    constructor
    · rintro ⟨i, rfl⟩
      change fullLabels.symm (fullLabels (labels.symm i).1) ∈ lambda
      simpa only [Equiv.symm_apply_apply] using (labels.symm i).property
    · intro member
      refine ⟨labels ⟨fullLabels.symm particle, member⟩, ?_⟩
      change fullLabels
        (labels.symm (labels ⟨fullLabels.symm particle, member⟩)).1 = particle
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have initial_eq :
      (fun i => definition51FullConfigurationEquiv d N z0 (embedding i)) =
        definition51SubsetConfigurationEquiv d lambda
          (definition51RestrictConfiguration lambda z0) := by
    funext i
    change z0 (fullLabels.symm (fullLabels (labels.symm i).1)) =
      z0 (labels.symm i).1
    rw [Equiv.symm_apply_apply]
  have transportTrajectory
      (A B : Boltzmann.Configuration d
        (Fintype.card (Definition51SubsetLabel lambda)))
      (same : A = B) (c : ModifiedDynamicsCertificate epsilon Pro B) :
      (Eq.mpr
        (congrArg (fun Z => ModifiedDynamicsCertificate epsilon Pro Z) same)
        c).trajectory = c.trajectory := by
    cases same
    rfl
  let literalCertificate : ModifiedDynamicsCertificate epsilon Pro
      (fun i => definition51FullConfigurationEquiv d N z0 (embedding i)) :=
    Eq.mpr
      (congrArg (fun Z => ModifiedDynamicsCertificate epsilon Pro Z) initial_eq)
      certificate
  refine ⟨embedding, rfl, range_eq, initial_eq, literalCertificate, ?_⟩
  exact transportTrajectory _ _ initial_eq certificate

private theorem causalAE_componentOwner
    {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient) :
    ∃ block : Fin N → Fin k, ∀ (particle : Fin N) (index : Fin k),
      block particle = index ↔
        (definition46ParticleLabelEquivFin N).symm particle ∈
          (family.componentAtFin index).particleSet := by
  classical
  have covered (particle : Fin N) :
      ∃ index : Fin k,
        (definition46ParticleLabelEquivFin N).symm particle ∈
          family.particleSubsets.subset index := by
    have member : (definition46ParticleLabelEquivFin N).symm particle ∈
        definition51FullParticleSubset N := by
      simp only [definition51FullParticleSubset, Finset.mem_univ]
    rw [← family.particleSubsets_cover] at member
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using member
  let block : Fin N → Fin k := fun particle => Classical.choose (covered particle)
  have belongs (particle : Fin N) :
      (definition46ParticleLabelEquivFin N).symm particle ∈
        family.particleSubsets.subset (block particle) :=
    Classical.choose_spec (covered particle)
  refine ⟨block, ?_⟩
  intro particle index
  constructor
  · intro same
    rw [← same]
    exact belongs particle
  · intro member
    exact family.particleSubsets.index_unique (belongs particle) member

/-- On one common conull set, pair-union noninteraction gives closed-prefix
comparison with every component of a complete geometric family. -/
theorem section5Causal_ae_component_prefixEquivalent_of_pairNoCross
    {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    let trajectory : (M : ℕ) → Configuration d M → RawTrajectory d M :=
      fun M =>
        (alexanderModifiedDynamicsRegularRealization hd hepsilon
          (section4CausalHistoryGoverning reading Lambda Gamma :
            ModifiedGoverningProperty d M epsilon)).trajectory
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      let initial : (lambda : Definition51ParticleSubset N) →
          Configuration d (Fintype.card (Definition51SubsetLabel lambda)) :=
        fun lambda => definition51SubsetConfigurationEquiv d lambda
          (definition51RestrictConfiguration lambda z0)
      let label := fun (lambda : Definition51ParticleSubset N)
        (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
          ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm particle).1
      let embed := fun (lambda : Definition51ParticleSubset N)
        (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
          definition46ParticleLabelEquivFin N (label lambda particle)
      ∀ (query : ℝ≥0) (ell k : ℕ)
        (IsComponent : Definition55ComponentRealizationPredicate N ell)
        (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient),
        let subset : Fin k → Definition51ParticleSubset N :=
          fun index => (family.componentAtFin index).particleSet
        (∀ (first second : Fin k) (_different : first ≠ second)
          (time : ℝ≥0), time ∈ Set.Icc 0 query →
          ∀ (left right : Fin (Fintype.card
            (Definition51SubsetLabel (subset first ∪ subset second))))
            (normal : Velocity d),
            label (subset first ∪ subset second) left ∈ subset first →
            label (subset first ∪ subset second) right ∈ subset second →
            ¬ CollisionAtPair epsilon
              (trajectory
                (Fintype.card (Definition51SubsetLabel
                  (subset first ∪ subset second)))
                (initial (subset first ∪ subset second)))
              time left right normal) →
        ∀ index : Fin k,
          TrajectoryPrefixEquivalent query
            (trajectory (Fintype.card (Definition51SubsetLabel (subset index)))
              (initial (subset index)))
            (fun time particle =>
              trajectory N (definition51FullConfigurationEquiv d N z0)
                time (embed (subset index) particle)) := by
  classical
  dsimp only
  filter_upwards [causalAE_allCanonicalInitials_good (N := N) hepsilon]
    with z0 good
  rcases good with ⟨fullGood, subsetsGood⟩
  intro query ell k IsComponent ambient family pairNoCross
  let realization (M : ℕ) : ModifiedDynamicsRegularRealization epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma :
        ModifiedGoverningProperty d M epsilon) :=
    alexanderModifiedDynamicsRegularRealization hd hepsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
  let trajectory : (M : ℕ) → Configuration d M → RawTrajectory d M :=
    fun M => (realization M).trajectory
  let initial : (lambda : Definition51ParticleSubset N) →
      Configuration d (Fintype.card (Definition51SubsetLabel lambda)) :=
    fun lambda => definition51SubsetConfigurationEquiv d lambda
      (definition51RestrictConfiguration lambda z0)
  let label := fun (lambda : Definition51ParticleSubset N)
    (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
      ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm particle).1
  let embed := fun (lambda : Definition51ParticleSubset N)
    (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
      definition46ParticleLabelEquivFin N (label lambda particle)
  let subset : Fin k → Definition51ParticleSubset N :=
    fun index => (family.componentAtFin index).particleSet
  let source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (definition51FullConfigurationEquiv d N z0) :=
    (realization N).certificate _ fullGood
  have sourceTrajectory : source.trajectory =
      trajectory N (definition51FullConfigurationEquiv d N z0) :=
    ((realization N).extendTrajectory_eq_certificate _ fullGood).symm
  have sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite :=
    (source.regularTrajectoryOn_of_notMem_exceptional fullGood query).collisionTimesFinite
  have selected (lambda : Definition51ParticleSubset N) :
      ∃ embedding :
          Fin (Fintype.card (Definition51SubsetLabel lambda)) ↪ Fin N,
        (embedding : Fin (Fintype.card (Definition51SubsetLabel lambda)) → Fin N) =
          embed lambda ∧
        (∀ particle : Fin N,
          particle ∈ Set.range embedding ↔
            (definition46ParticleLabelEquivFin N).symm particle ∈ lambda) ∧
        ∃ certificate : ModifiedDynamicsCertificate epsilon
            (section4CausalHistoryGoverning reading Lambda Gamma)
            (fun particle => definition51FullConfigurationEquiv d N z0
              (embedding particle)),
          certificate.trajectory = trajectory
            (Fintype.card (Definition51SubsetLabel lambda)) (initial lambda) ∧
          ∀ time : ℝ≥0,
            (collisionTimesUpTo epsilon certificate.trajectory time).Finite := by
    let M := Fintype.card (Definition51SubsetLabel lambda)
    let canonical : ModifiedDynamicsCertificate epsilon
        (section4CausalHistoryGoverning reading Lambda Gamma)
        (initial lambda) :=
      (realization M).certificate (initial lambda) (subsetsGood lambda)
    obtain ⟨embedding, exactFunction, exactRange, _initialEq,
        literalCertificate, literalTrajectory⟩ :=
      causalAE_canonicalSubsetEmbedding lambda z0
        (section4CausalHistoryGoverning reading Lambda Gamma) canonical
    have canonicalTrajectory : canonical.trajectory =
        trajectory M (initial lambda) :=
      ((realization M).extendTrajectory_eq_certificate _ (subsetsGood lambda)).symm
    refine ⟨embedding, exactFunction, exactRange, literalCertificate,
      literalTrajectory.trans canonicalTrajectory, ?_⟩
    intro time
    rw [literalTrajectory]
    exact (canonical.regularTrajectoryOn_of_notMem_exceptional
      (subsetsGood lambda) time).collisionTimesFinite
  choose embedding embeddingFunction embeddingRange certificate certificateTrajectory
    certificateFinite using selected
  have embeddingLabel (lambda : Definition51ParticleSubset N)
      (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) :
      (definition46ParticleLabelEquivFin N).symm (embedding lambda particle) =
        label lambda particle := by
    rw [congrFun (embeddingFunction lambda) particle]
    exact (definition46ParticleLabelEquivFin N).symm_apply_apply _
  have labelMember (lambda : Definition51ParticleSubset N)
      (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) :
      label lambda particle ∈ lambda :=
    ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm particle).property
  obtain ⟨block, owns⟩ := causalAE_componentOwner family
  have ownerOfMember (lambda : Definition51ParticleSubset N)
      (particle : Fin (Fintype.card (Definition51SubsetLabel lambda)))
      (index : Fin k) (member : label lambda particle ∈ subset index) :
      block (embedding lambda particle) = index := by
    apply (owns (embedding lambda particle) index).mpr
    rw [embeddingLabel]
    exact member
  let pairSize : (first second : Fin k) → first ≠ second → ℕ :=
    fun first second _ =>
      Fintype.card (Definition51SubsetLabel (subset first ∪ subset second))
  let pairEmbedding : (first second : Fin k) → (different : first ≠ second) →
      Fin (pairSize first second different) ↪ Fin N :=
    fun first second _ => embedding (subset first ∪ subset second)
  let pairCertificate : (first second : Fin k) → (different : first ≠ second) →
      ModifiedDynamicsCertificate epsilon
        (section4CausalHistoryGoverning reading Lambda Gamma)
        (fun particle => definition51FullConfigurationEquiv d N z0
          (pairEmbedding first second different particle)) :=
    fun first second _ => certificate (subset first ∪ subset second)
  have pairRange : ∀ (first second : Fin k) (different : first ≠ second)
      (particle : Fin N),
      particle ∈ Set.range (pairEmbedding first second different) ↔
        block particle = first ∨ block particle = second := by
    intro first second different particle
    change particle ∈ Set.range (embedding (subset first ∪ subset second)) ↔
      block particle = first ∨ block particle = second
    rw [embeddingRange (subset first ∪ subset second) particle, Finset.mem_union]
    exact or_congr (owns particle first).symm (owns particle second).symm
  have pairFinite : ∀ (first second : Fin k) (different : first ≠ second),
      (collisionTimesUpTo epsilon
        (pairCertificate first second different).trajectory query).Finite := by
    intro first second different
    exact certificateFinite (subset first ∪ subset second) query
  have pairBlockNoCross : ∀ (first second : Fin k) (different : first ≠ second)
      (time : ℝ≥0), time ∈ Set.Icc 0 query →
      ∀ (left right : Fin (pairSize first second different)) (normal : Velocity d),
        CollisionAtPair epsilon (pairCertificate first second different).trajectory
          time left right normal →
        block (pairEmbedding first second different left) =
          block (pairEmbedding first second different right) := by
    intro first second different time inClosed left right normal collision
    have rawCollision : CollisionAtPair epsilon
        (trajectory
          (Fintype.card (Definition51SubsetLabel (subset first ∪ subset second)))
          (initial (subset first ∪ subset second)))
        time left right normal := by
      change CollisionAtPair epsilon
        (certificate (subset first ∪ subset second)).trajectory
        time left right normal at collision
      rw [certificateTrajectory (subset first ∪ subset second)] at collision
      exact collision
    rcases Finset.mem_union.mp
      (labelMember (subset first ∪ subset second) left) with leftFirst | leftSecond
    · rcases Finset.mem_union.mp
        (labelMember (subset first ∪ subset second) right) with rightFirst | rightSecond
      · exact (ownerOfMember _ left first leftFirst).trans
          (ownerOfMember _ right first rightFirst).symm
      · exact False.elim
          (pairNoCross first second different time inClosed left right normal
            leftFirst rightSecond rawCollision)
    · rcases Finset.mem_union.mp
        (labelMember (subset first ∪ subset second) right) with rightFirst | rightSecond
      · exact False.elim
          (pairNoCross first second different time inClosed right left (-normal)
            rightFirst leftSecond rawCollision.swap)
      · exact (ownerOfMember _ left second leftSecond).trans
          (ownerOfMember _ right second rightSecond).symm
  have noCross := section5Causal_noCross_of_pairSubsystems reading Lambda Gamma
    source block pairSize pairEmbedding pairRange pairCertificate query sourceFinite
    pairFinite pairBlockNoCross
  intro index
  have isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin (Fintype.card (Definition51SubsetLabel (subset index))))
        (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding (subset index) first) other normal →
            other ∈ Set.range (embedding (subset index)) := by
    intro time inClosed first other normal collision
    have firstOwner : block (embedding (subset index) first) = index :=
      ownerOfMember (subset index) first index (labelMember (subset index) first)
    have sameOwner := noCross time inClosed (embedding (subset index) first)
      other normal collision
    apply (embeddingRange (subset index) other).mpr
    exact (owns other index).mp (sameOwner.symm.trans firstOwner)
  have comparison := section4Causal_subsystem_prefixEquivalent reading Lambda Gamma
    source (embedding (subset index)) (certificate (subset index)) query
    sourceFinite (certificateFinite (subset index) query) isolated
  rw [certificateTrajectory (subset index), sourceTrajectory] at comparison
  simpa only [embeddingFunction (subset index)] using comparison

end Boltzmann.HardSphere

end
