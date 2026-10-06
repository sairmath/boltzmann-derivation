module

public import Boltzmann.HardSphere.Section14ActualSingleOContact
public import Boltzmann.HardSphere.AlexanderFirstEvent
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure
public import Boltzmann.Molecule.Definition73RadialContactMeasure

/-!
# Strict incoming contact for the original single-O physical input

The two fixed free-flight endpoint contact sets and the existential-real-time
grazing set are null in the original full configuration volume. Outside
their union, the original closed-window weak contact is the same strict
incoming radius contact in the open time window. Exact whole-configuration
relabeling retains the paper's physical labels. The existing actual
single-O ordered-contact reader then supplies the physical event on that
same ordinary input volume; no singular contact or fixed-end slice is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOIncoming

open Classical MeasureTheory Boltzmann.Molecule Section5ActualAE
open scoped NNReal InnerProductSpace

noncomputable section

private theorem free_relativePosition
    {d : ℕ} (first second : PhasePoint d) (time : ℝ) :
    (Kinetic.freeTransport time first).1 - (Kinetic.freeTransport time second).1 =
      first.1 - second.1 + time • (first.2 - second.2) := by
  unfold Kinetic.freeTransport
  module

private theorem freePrecollisional_of_strictIncoming
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (first second : PhasePoint d) (time : ℝ)
    (incoming : time ∈ definition73IncomingTimes
      (first.1 - second.1) (first.2 - second.2))
    (radius : ‖first.1 - second.1 + time • (first.2 - second.2)‖ = epsilon) :
    Precollisional epsilon (Kinetic.freeTransport time first)
      (Kinetic.freeTransport time second) := by
  let normal := epsilon⁻¹ • (first.1 - second.1 + time • (first.2 - second.2))
  refine ⟨normal, ⟨?_, ?_⟩, ?_⟩
  · change (Kinetic.freeTransport time first).1 -
      (Kinetic.freeTransport time second).1 = epsilon • normal
    rw [free_relativePosition]
    dsimp only [normal]
    rw [smul_smul, mul_inv_cancel₀ positive.ne', one_smul]
  · change ‖normal‖ = 1
    dsimp only [normal]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
      radius, inv_mul_cancel₀ positive.ne']
  · change ⟪first.2 - second.2, normal⟫_ℝ ≤ 0
    dsimp only [normal]
    rw [real_inner_smul_right]
    change ⟪first.2 - second.2,
      first.1 - second.1 + time • (first.2 - second.2)⟫_ℝ < 0 at incoming
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr positive.le) incoming.le

/-- On the original full configuration volume, a closed-window weak free
contact of distinct particles is exactly a strict incoming interior contact.
Both endpoints and all real-time grazing contacts are removed by proved
ordinary-input null sets. -/
theorem ae_configuration_freeContact_iff_strictIncoming
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)
    (first second : Fin N) (distinct : first ≠ second) :
    ∀ᵐ initial : Configuration d N ∂volume,
      (∃ query : ℝ≥0, query ≤ tau ∧ Precollisional epsilon
        (Kinetic.freeTransport (query : ℝ) (initial first))
        (Kinetic.freeTransport (query : ℝ) (initial second))) ↔
      ∃ time ∈ Set.Ioo (0 : ℝ) (tau : ℝ),
        time ∈ definition73IncomingTimes
          ((initial first).1 - (initial second).1)
          ((initial first).2 - (initial second).2) ∧
        ‖(initial first).1 - (initial second).1 +
          time • ((initial first).2 - (initial second).2)‖ = epsilon := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_configurationFreeTransport_contact (d := d) (N := N) positive 0),
    measure_eq_zero_iff_ae_notMem.mp
      (volume_configurationFreeTransport_contact (d := d) (N := N) positive (tau : ℝ)),
    measure_eq_zero_iff_ae_notMem.mp
      (volume_linearGrazingInitialSet (d := d) (N := N) positive)]
    with initial initialAvoidance terminalAvoidance grazingAvoidance
  constructor
  · rintro ⟨query, bounded, contact⟩
    obtain ⟨normal, pre⟩ := contact
    have distance := contactAtNormal_dist positive.le pre.1
    have lower : 0 < (query : ℝ) := by
      by_contra notPositive
      have same : (query : ℝ) = 0 :=
        le_antisymm (le_of_not_gt notPositive) query.property
      apply initialAvoidance
      change ∃ i j : Fin N,
        dist (Kinetic.freeTransport 0 (initial i)).1
          (Kinetic.freeTransport 0 (initial j)).1 = epsilon
      exact ⟨first, second, by simpa only [same, Boltzmann.position] using distance⟩
    have boundedReal : (query : ℝ) ≤ (tau : ℝ) := by exact_mod_cast bounded
    have upper : (query : ℝ) < (tau : ℝ) := by
      by_contra notInterior
      have same : (query : ℝ) = (tau : ℝ) :=
        le_antisymm boundedReal (le_of_not_gt notInterior)
      apply terminalAvoidance
      change ∃ i j : Fin N,
        dist (Kinetic.freeTransport (tau : ℝ) (initial i)).1
          (Kinetic.freeTransport (tau : ℝ) (initial j)).1 = epsilon
      exact ⟨first, second, by simpa only [same, Boltzmann.position] using distance⟩
    have coefficient := linearPrecollisional_coefficient_lt_zero
      positive initial grazingAvoidance distinct pre
    have relative : (initial first).1 - (initial second).1 +
        (query : ℝ) • ((initial first).2 - (initial second).2) = epsilon • normal :=
      (free_relativePosition (initial first) (initial second) (query : ℝ)).symm.trans pre.1.1
    refine ⟨(query : ℝ), ⟨lower, upper⟩, ?_, ?_⟩
    · change ⟪(initial first).2 - (initial second).2,
        (initial first).1 - (initial second).1 +
          (query : ℝ) • ((initial first).2 - (initial second).2)⟫_ℝ < 0
      rw [relative, real_inner_smul_right]
      simpa only [collisionCoefficient] using
        mul_neg_of_pos_of_neg positive coefficient
    · rw [relative, norm_smul, pre.1.2, mul_one, Real.norm_eq_abs,
        abs_of_pos positive]
  · rintro ⟨time, window, incoming, radius⟩
    let query : ℝ≥0 := ⟨time, window.1.le⟩
    refine ⟨query, ?_, ?_⟩
    · have boundedReal : (query : ℝ) ≤ (tau : ℝ) := window.2.le
      exact_mod_cast boundedReal
    · exact freePrecollisional_of_strictIncoming positive
        (initial first) (initial second) time incoming radius

/-- The same full-volume bridge in the paper's literal one-based labels.
The existing whole-configuration equivalence preserves volume and reads
each original phase at exactly its supplied label. -/
theorem ae_fullConfiguration_freeContact_iff_strictIncoming
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)
    (first second : Definition46ParticleLabel N) (distinct : first ≠ second) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∃ query : ℝ≥0, query ≤ tau ∧ Precollisional epsilon
        (Kinetic.freeTransport (query : ℝ) (initial first))
        (Kinetic.freeTransport (query : ℝ) (initial second))) ↔
      ∃ time ∈ Set.Ioo (0 : ℝ) (tau : ℝ),
        time ∈ definition73IncomingTimes
          ((initial first).1 - (initial second).1)
          ((initial first).2 - (initial second).2) ∧
        ‖(initial first).1 - (initial second).1 +
          time • ((initial first).2 - (initial second).2)‖ = epsilon := by
  have nativeDistinct : definition46ParticleLabelEquivFin N first ≠
      definition46ParticleLabelEquivFin N second := by
    intro same
    exact distinct ((definition46ParticleLabelEquivFin N).injective same)
  have native := ae_configuration_freeContact_iff_strictIncoming (d := d) positive tau
    (definition46ParticleLabelEquivFin N first)
    (definition46ParticleLabelEquivFin N second) nativeDistinct
  filter_upwards [(measurePreserving_definition51FullConfigurationEquiv d N).quasiMeasurePreserving.ae
    native] with initial read
  simpa only [definition51FullConfigurationEquiv_apply, Equiv.symm_apply_apply] using read

private theorem sameDeletedCluster_line_eq
    {raw : RawIncidence}
    (noC : ∀ atom : raw.Atom, raw.atomKind atom ≠ .C)
    {first second : raw.Edge} (same : raw.SameDeletedCluster first second) :
    raw.lineOfEdge first = raw.lineOfEdge second := by
  induction same with
  | rel first second adjacent =>
      rcases adjacent with collision | serial
      · obtain ⟨atom, _, _, kind, _, _⟩ := collision
        exact (noC atom kind).elim
      · exact raw.lineOfEdge_eq_of_oSerialAdjacent serial
  | refl edge => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem clusterOfLine_injective
    (M : LabeledMolecule)
    (noC : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom ≠ .C) :
    Function.Injective (definition57ExactClusterOfLine M) := by
  intro first second same
  have connected := (M.data.incidence.deletedClusterOfEdge_eq_iff
    (M.wellFormed.lineEndWellFormed.bottomEndOf first).1
    (M.wellFormed.lineEndWellFormed.bottomEndOf second).1).mp same
  have owners := sameDeletedCluster_line_eq noC connected
  simpa only [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using owners

/-- The genuine original C-atom and line equivalences of an all-O
deleted cluster supply both geometric instances, without replacing its
actual reconstructed carrier. -/
private theorem actualAllO_cluster_geometry
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (noC : ∀ atom : M.molecule.data.incidence.Atom,
      M.molecule.data.incidence.atomKind atom ≠ .C)
    (cluster : Definition57ExactCluster M.molecule) :
    IsEmpty (boundary.clusters.molecule cluster).data.incidence.Atom ∧
      Subsingleton (boundary.clusters.molecule cluster).data.incidence.Line := by
  let localM := boundary.clusters.molecule cluster
  let realizes := boundary.clusters.realizes cluster
  constructor
  · exact ⟨fun atom => by
      let source := (realizes.cAtomEquiv ⟨atom, localM.isCMolecule atom⟩).1
      exact noC source.1 source.2⟩
  · exact ⟨fun first second => by
      apply realizes.lineEquiv.injective
      apply Subtype.ext
      apply clusterOfLine_injective M.molecule noC
      exact (realizes.lineEquiv first).property.trans (realizes.lineEquiv second).property.symm⟩

section ActualContact

variable {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  [singleAtom : Subsingleton M.molecule.data.incidence.Atom]
  (index : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M)

variable [firstAtoms : IsEmpty (joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.Atom]
  [secondAtoms : IsEmpty (joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.Atom]
  [firstLines : Subsingleton (joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.Line]
  [secondLines : Subsingleton (joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.Line]

include singleAtom firstAtoms secondAtoms firstLines secondLines

/-- The actual single-O ordered event reads the same strict incoming
radius event at its original two physical labels, almost everywhere on
the original full input volume. Actual disjoint particle sets produce
their distinctness; the canonical family and all original objects remain. -/
private theorem ae_actualSingleO_paperOrderedContactEvent_iff_strictIncoming_of_clusterGeometry
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      Topological.paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial ↔
      ∃ time ∈ Set.Ioo (0 : ℝ) (tau.1 : ℝ),
        time ∈ definition73IncomingTimes
          ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).1 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).1)
          ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).2 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).2) ∧
        ‖(initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
            ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
              (boundary.joinedPair (index.joinedPair atom)).firstEdge))).1 -
          (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
            ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
              (boundary.joinedPair (index.joinedPair atom)).secondEdge))).1 +
          time • ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).2 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).2)‖ = epsilon := by
  let pairM := joinedPairMolecules M boundary (index.joinedPair atom)
  let firstLabel := pairM.first.particleLabel
    (pairM.first.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).firstEdge)
  let secondLabel := pairM.second.particleLabel
    (pairM.second.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge)
  have distinct : firstLabel ≠ secondLabel := by
    intro same
    have firstMember : firstLabel ∈ pairM.first.particleSet :=
      pairM.first.particleLabel_mem
        (pairM.first.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).firstEdge)
    have secondMember : firstLabel ∈ pairM.second.particleSet := by
      rw [same]
      exact pairM.second.particleLabel_mem
        (pairM.second.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge)
    exact (Finset.disjoint_left.mp pairM.particleSets_disjoint) firstMember secondMember
  filter_upwards [Section14ActualSingleOContact.ae_actualSingleO_paperOrderedContactEvent_iff_freeContact
    M boundary index atom hd positive Lambda Gamma cap tau,
    ae_fullConfiguration_freeContact_iff_strictIncoming (d := d)
      positive tau.1 firstLabel secondLabel distinct]
    with initial actualContact incomingContact
  exact actualContact.trans incomingContact

end ActualContact

/-- A sole original O-atom supplies the actual empty-atom, single-line
geometry of both reconstructed clusters. Its original ordered event is
therefore the strict incoming interior radius event on the same full
physical input volume, without any external cluster-geometry premise. -/
theorem ae_actualSingleO_paperOrderedContactEvent_iff_strictIncoming
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    [singleAtom : Subsingleton M.molecule.data.incidence.Atom]
    (index : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      Topological.paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial ↔
      ∃ time ∈ Set.Ioo (0 : ℝ) (tau.1 : ℝ),
        time ∈ definition73IncomingTimes
          ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).1 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).1)
          ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).2 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).2) ∧
        ‖(initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
            ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
              (boundary.joinedPair (index.joinedPair atom)).firstEdge))).1 -
          (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
            ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
              (boundary.joinedPair (index.joinedPair atom)).secondEdge))).1 +
          time • ((initial ((joinedPairMolecules M boundary (index.joinedPair atom)).first.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).firstEdge))).2 -
            (initial ((joinedPairMolecules M boundary (index.joinedPair atom)).second.particleLabel
              ((joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.lineOfEdge
                (boundary.joinedPair (index.joinedPair atom)).secondEdge))).2)‖ = epsilon := by
  have noC (other : M.molecule.data.incidence.Atom) :
      M.molecule.data.incidence.atomKind other ≠ .C := by
    have same : other = atom.1.1 := Subsingleton.elim _ _
    rw [same, atom.1.2]
    simp
  have firstGeometry := actualAllO_cluster_geometry M boundary noC
    (boundary.joinedPair (index.joinedPair atom)).first.1
  have secondGeometry := actualAllO_cluster_geometry M boundary noC
    (boundary.joinedPair (index.joinedPair atom)).second.1
  letI : IsEmpty (joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.Atom :=
    firstGeometry.1
  letI : IsEmpty (joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.Atom :=
    secondGeometry.1
  letI : Subsingleton (joinedPairMolecules M boundary (index.joinedPair atom)).first.data.incidence.Line :=
    firstGeometry.2
  letI : Subsingleton (joinedPairMolecules M boundary (index.joinedPair atom)).second.data.incidence.Line :=
    secondGeometry.2
  exact ae_actualSingleO_paperOrderedContactEvent_iff_strictIncoming_of_clusterGeometry
    M boundary index atom hd positive Lambda Gamma cap tau

end
end Boltzmann.HardSphere.Section14ActualSingleOIncoming
