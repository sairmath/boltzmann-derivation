module

public import Boltzmann.Estimates.Section6ActualFirstBadPhysicalSource
public import Boltzmann.Molecule.Section15ExactTruncationRootFinite
public import Boltzmann.Molecule.Section15RootPaddingFull
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.Definition73MoleculeIsoInitialLinkFactor
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The actual first bad source in its finite exact-root classes

The already proved uniform original-input first-bad source is transported
through its genuine Definition-3.3 complete data isomorphism to the SAME
exact truncation quotient's out representative. The physical initial tuple
is still the literal restriction of the original ambient configuration.
Every root, including an empty root spectator, keeps its original label.

The resulting source carrier uses true root-fixed ambient particle
injections. Fullness, absence of initial links and physical source membership
are produced from the original root-padded word; they are not source-law
premises. No Definition-5.11 identification, source marginal, class rate,
geometric-flow equality, or legacy realization is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerExactRootCover
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open MoleculeData
open scoped NNReal BigOperators
noncomputable section

/-- Actual ambient particles with every original root fixed pointwise. -/
abbrev RootFixedPlacement (N : ℕ) (M : LabeledMolecule) :=
  {placement : M.data.incidence.Line ↪ Fin N //
    ∀ line, M.data.layers.IsRootLine line → (placement line).val + 1 = M.labels line}

instance rootFixedPlacement_finite (N : ℕ) (M : LabeledMolecule) :
    Finite (RootFixedPlacement N M) := inferInstance

/-- The actual class/ambient-placement union is finite by the published
exact-root fiber theorem and the genuine finite injection carrier. -/
instance exactRootPlacementCarrier_finite (parameters : Definition320Parameters) (s N : ℕ) :
    Finite (Σ fiber : Section15ExactTruncationRootFiber parameters (paperParticleLabelSet s),
      RootFixedPlacement N (Quotient.out fiber.1).1) := by
  letI := section15ExactTruncationRootFiber_finite parameters (paperParticleLabelSet s)
  infer_instance

private def rootIndex (M : LabeledMolecule) (s : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s) :
    RootLine M.data.layers ≃ Fin s :=
  (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)

private theorem rootIndex_label (M : LabeledMolecule) (s : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (line : RootLine M.data.layers) :
    (rootIndex M s roots line).val + 1 = M.labels line.1 := by
  have member : M.labels line.1 ∈ Finset.Icc 1 s := by
    change M.labels line.1 ∈ paperParticleLabelSet s
    rw [← roots]
    exact (M.labels.mem_rootLabelSet M.data.layers _).mpr ⟨line.1, line.2, rfl⟩
  change M.labels line.1 - 1 + 1 = M.labels line.1
  have lower := (Finset.mem_Icc.mp member).1
  omega

private theorem placement_nonroot_lower
    {s n : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (placement : RootFixedPlacement (s + n) M) (line : NonrootLine M.data.layers) :
    s ≤ (placement.1 line.1).val := by
  by_contra denied
  have small : (placement.1 line.1).val < s := lt_of_not_ge denied
  let root := (rootIndex M s roots).symm ⟨(placement.1 line.1).val, small⟩
  have named := rootIndex_label M s roots root
  have index : rootIndex M s roots root = ⟨(placement.1 line.1).val, small⟩ :=
    (rootIndex M s roots).apply_symm_apply _
  have fixed := placement.2 root.1 root.2
  have same : placement.1 root.1 = placement.1 line.1 := by
    apply Fin.ext
    rw [index] at named
    change (placement.1 line.1).val + 1 = M.labels root.1 at named
    omega
  have equal := placement.1.injective same
  exact line.2 (equal ▸ root.2)

private def placementOfExternal
    {s n : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (external : NonrootLine M.data.layers ↪ Fin n) : RootFixedPlacement (s + n) M :=
  ⟨{ toFun := fun line => if root : M.data.layers.IsRootLine line then
        Fin.castAdd n (rootIndex M s roots ⟨line, root⟩)
      else Fin.natAdd s (external ⟨line, root⟩)
     inj' := by
       intro first second equal
       dsimp only at equal
       by_cases firstRoot : M.data.layers.IsRootLine first
       · by_cases secondRoot : M.data.layers.IsRootLine second
         · rw [dite_eq_left firstRoot, dite_eq_left secondRoot] at equal
           apply M.labels.injective
           have namesFirst := rootIndex_label M s roots ⟨first, firstRoot⟩
           have namesSecond := rootIndex_label M s roots ⟨second, secondRoot⟩
           change (rootIndex M s roots ⟨first, firstRoot⟩).val + 1 = M.labels first at namesFirst
           change (rootIndex M s roots ⟨second, secondRoot⟩).val + 1 = M.labels second at namesSecond
           have values := congrArg Fin.val equal
           change (rootIndex M s roots ⟨first, firstRoot⟩).val =
             (rootIndex M s roots ⟨second, secondRoot⟩).val at values
           omega
         · rw [dite_eq_left firstRoot, dite_eq_right secondRoot] at equal
           have values := congrArg Fin.val equal
           have small := (rootIndex M s roots ⟨first, firstRoot⟩).isLt
           change (rootIndex M s roots ⟨first, firstRoot⟩).val =
             s + (external ⟨second, secondRoot⟩).val at values
           omega
       · by_cases secondRoot : M.data.layers.IsRootLine second
         · rw [dite_eq_right firstRoot, dite_eq_left secondRoot] at equal
           have values := congrArg Fin.val equal
           have small := (rootIndex M s roots ⟨second, secondRoot⟩).isLt
           change s + (external ⟨first, firstRoot⟩).val =
             (rootIndex M s roots ⟨second, secondRoot⟩).val at values
           omega
         · rw [dite_eq_right firstRoot, dite_eq_right secondRoot] at equal
           have values := congrArg Fin.val equal
           change s + (external ⟨first, firstRoot⟩).val =
             s + (external ⟨second, secondRoot⟩).val at values
           have same : external ⟨first, firstRoot⟩ = external ⟨second, secondRoot⟩ := by
             apply Fin.ext
             omega
           exact congrArg Subtype.val (external.injective same) }, by
      intro line root
      change (if root : M.data.layers.IsRootLine line then
        Fin.castAdd n (rootIndex M s roots ⟨line, root⟩)
        else Fin.natAdd s (external ⟨line, root⟩)).val + 1 = M.labels line
      rw [dite_eq_left root]
      exact rootIndex_label M s roots ⟨line, root⟩⟩

private def externalOfPlacement
    {s n : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (placement : RootFixedPlacement (s + n) M) : NonrootLine M.data.layers ↪ Fin n where
  toFun line := ⟨(placement.1 line.1).val - s, by
    have lower := placement_nonroot_lower M roots placement line
    have upper := (placement.1 line.1).isLt
    omega⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    apply placement.1.injective
    apply Fin.ext
    have firstLower := placement_nonroot_lower M roots placement first
    have secondLower := placement_nonroot_lower M roots placement second
    have values := congrArg Fin.val equal
    change (placement.1 first.1).val - s = (placement.1 second.1).val - s at values
    omega

/-- The original root-fixed particle placements are exactly injections of
the genuine nonroot line carrier into the original external tail. Empty
root spectators and the zero-nonroot case are included. -/
def rootFixedPlacementEquivExternal
    {s n : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s) :
    RootFixedPlacement (s + n) M ≃ (NonrootLine M.data.layers ↪ Fin n) where
  toFun := externalOfPlacement M roots
  invFun := placementOfExternal M roots
  left_inv placement := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro line
    by_cases root : M.data.layers.IsRootLine line
    · change (if root : M.data.layers.IsRootLine line then
        Fin.castAdd n (rootIndex M s roots ⟨line, root⟩)
      else Fin.natAdd s (externalOfPlacement M roots placement ⟨line, root⟩)) = placement.1 line
      rw [dite_eq_left root]
      apply Fin.ext
      have named := rootIndex_label M s roots ⟨line, root⟩
      have fixed := placement.2 line root
      change (rootIndex M s roots ⟨line, root⟩).val + 1 = M.labels line at named
      change (rootIndex M s roots ⟨line, root⟩).val = (placement.1 line).val
      omega
    · change (if root : M.data.layers.IsRootLine line then
        Fin.castAdd n (rootIndex M s roots ⟨line, root⟩)
      else Fin.natAdd s (externalOfPlacement M roots placement ⟨line, root⟩)) = placement.1 line
      rw [dite_eq_right root]
      apply Fin.ext
      have lower := placement_nonroot_lower M roots placement ⟨line, root⟩
      change s ≤ (placement.1 line).val at lower
      change s + ((placement.1 line).val - s) = (placement.1 line).val
      omega
  right_inv external := by
    apply Function.Embedding.ext
    intro line
    apply Fin.ext
    change (if root : M.data.layers.IsRootLine line.1 then
      Fin.castAdd n (rootIndex M s roots ⟨line.1, root⟩)
      else Fin.natAdd s (external ⟨line.1, root⟩)).val - s = (external line).val
    rw [dite_eq_right line.2]
    change s + (external line).val - s = (external line).val
    omega

/-- The TRUE placement cardinality supplies precisely the original
factorial times binomial numerator, with no representative or source-law
assumption and including unsupported m > n (both sides then zero). -/
theorem rootFixedPlacement_card
    {s n : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s) :
    Nat.card (RootFixedPlacement (s + n) M) =
      M.data.layers.nonrootLineNumber.factorial * n.choose M.data.layers.nonrootLineNumber := by
  calc
    _ = Nat.card (NonrootLine M.data.layers ↪ Fin n) :=
      Nat.card_congr (rootFixedPlacementEquivExternal M roots)
    _ = n.descFactorial M.data.layers.nonrootLineNumber := by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
        Fintype.card_fin, fintypeCard_nonrootLine]
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

private theorem transported_labels
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d source.incidence.lineCount}
    {delta : RawTrajectory d target.incidence.lineCount}
    {particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount}
    (conjugate : TrajectoryConjugate gamma delta particles)
    (targetWF : target.WellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (naming : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    (actual : AssociatedTopologicalReduction source epsilon gamma tau)
    (named : actual.lineParticleEquiv = sourceLabels) :
    (actual.isoTransport iso conjugate targetWF).lineParticleEquiv = targetLabels := by
  apply Equiv.ext
  intro targetLine
  obtain ⟨line, rfl⟩ := iso.incidenceIso.lineEquiv.surjective targetLine
  let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    iso conjugate targetWF actual (source.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
    (actual.isoTransport iso conjugate targetWF).segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle, iso.incidenceIso.lineOfEdge_map] at moved
  have owner : source.incidence.lineOfEdge edge = line :=
    actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  rw [owner] at moved
  change (actual.isoTransport iso conjugate targetWF).lineParticleEquiv
    (iso.incidenceIso.lineEquiv line) = particles (actual.lineParticleEquiv line) at moved
  rw [named] at moved
  exact moved.trans (naming line).symm

/-- A genuine original associated source transports pointwise along the
complete data isomorphism and the actual particle-name equivalence. All
absolute atom clocks and the whole original strict time domain are kept. -/
theorem physicalLabeledReductionSource_iso
    {d : ℕ} {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (targetWF : target.WellFormed) {epsilon : ℝ} (tau : PositiveLayerWidth)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (naming : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    (initial : Configuration d source.incidence.lineCount)
    (member : initial ∈ definition73PhysicalLabeledReductionTimeSet source epsilon tau sourceLabels
      (definition73RealAssociatedTimeDomain source.layers tau)) :
    (fun particle => initial (particles.symm particle)) ∈
      definition73PhysicalLabeledReductionTimeSet target epsilon tau targetLabels
        (definition73RealAssociatedTimeDomain target.layers tau) := by
  obtain ⟨gamma, actual, initialized, named, domain⟩ := member
  let delta := finiteLabelTrajectoryEquiv particles gamma
  have conjugate : TrajectoryConjugate gamma delta particles := by
    intro time particle
    change gamma time particle = gamma time (particles.symm (particles particle))
    rw [particles.symm_apply_apply]
  let moved := actual.isoTransport iso conjugate targetWF
  have clock (atom : source.incidence.Atom) :
      moved.absoluteClockAtomTimes (iso.incidenceIso.atomEquiv atom) = actual.absoluteClockAtomTimes atom := by
    change (moved.events.eventTime (iso.incidenceIso.atomEquiv atom) : ℝ) +
      (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) =
      (actual.events.eventTime atom : ℝ) + (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    rw [AssociatedTopologicalReduction.isoTransport_eventTime, ← iso.bounds_eq]
  have times : moved.absoluteClockAtomTimes =
      (iso.incidenceIso.definition73RealStateMeasurableEquiv d
        (actual.absoluteClockEdgePhase, actual.absoluteClockAtomTimes)).2 := by
    funext atom
    obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    rw [clock, iso.incidenceIso.definition73RealStateMeasurableEquiv_time]
  refine ⟨delta, moved, ?_, transported_labels iso conjugate targetWF
    sourceLabels targetLabels naming actual named, ?_⟩
  · funext particle
    change gamma 0 (particles.symm particle) = initial (particles.symm particle)
    rw [initialized]
  · rw [times]
    exact (iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau
      (actual.absoluteClockEdgePhase, actual.absoluteClockAtomTimes)).mpr domain

/-- On ONE original input conull set, the first physical bad event has
an actual root-fixed ambient injection into a member of the already finite
exact-root truncation fiber. The out representative's source is the SAME
physical initial restriction, with every root spectator still present. -/
theorem ae_firstLayer_physicalBadSource_exactRootCover
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (tau : PositiveLayerWidth) (_localBound : query ≤ tau.1)
        (parameters : Definition320Parameters) (_first : parameters.ell = 1)
        (_lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
        (_gammaPositive : 1 ≤ parameters.recollisionCap)
        (s : ℕ) (_rootBound : s ≤ parameters.clusterCap parameters.ell)
        (_ambientRoots : s ≤ N),
        initial ∈ Section15.section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (parameters.clusterCap parameters.ell) parameters.recollisionCap (query : ℝ) →
        ∃ fiber : Section15ExactTruncationRootFiber parameters (paperParticleLabelSet s),
          let M := (Quotient.out fiber.1).1
          M.data.IsFull ∧ M.data.incidence.linkCount = 0 ∧
          ∃ placement : RootFixedPlacement N M,
            (fun internal => initial (placement.1 (Identity.equivFin.symm internal))) ∈
              definition73PhysicalLabeledReductionTimeSet M.data epsilon tau Identity.equivFin
                (definition73RealAssociatedTimeDomain M.data.layers tau) := by
  filter_upwards [section6_ae_firstLayer_physicalBadSource dimension positive] with initial source
  intro certificate query regular tau localBound parameters first lambdaPositive gammaPositive
    s rootBound ambientRoots bad
  obtain ⟨index, _prior, exactClass, roots, physical⟩ := source certificate query regular tau localBound
    parameters first lambdaPositive gammaPositive s rootBound ambientRoots bad
  let early := regular.section15AfterEventRegular index
  let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
    simpa only [Nat.cast_one, one_mul] using
      (regular.section15AfterEventQuery_lt_query index).le.trans localBound
  let particle := (regular.strictPastCollisionOrderedPair index).1.1
  let padded := early.section15ActualRootPadding 1 le_rfl tau earlyBound particle parameters.ell s
  let fiber : Section15ExactTruncationRootFiber parameters (paperParticleLabelSet s) :=
    ⟨Quotient.mk _ ⟨padded, exactClass⟩, roots⟩
  let M := (Quotient.out fiber.1).1
  have represented : (Quotient.mk _ ⟨padded, exactClass⟩ : ExactDefinition320FTruncationError parameters) =
      Quotient.mk _ (Quotient.out fiber.1) := (Quotient.out_eq fiber.1).symm
  obtain ⟨iso⟩ : Nonempty (LabeledMoleculeIso padded M) := Quotient.exact represented
  let particles := finCongr iso.dataIso.definition73LineCount_eq
  let labels : NormalizedLineLabeling padded.data.incidence :=
    iso.dataIso.incidenceIso.lineEquiv.trans (Identity.equivFin.trans particles.symm)
  let original := certificate.section15ActualRootPaddingParticle early 1 le_rfl tau earlyBound
    particle parameters.ell s ambientRoots
  let placement : RootFixedPlacement N M :=
    ⟨iso.dataIso.incidenceIso.lineEquiv.symm.toEmbedding.trans original, by
      intro line root
      have originalRoot : padded.data.layers.IsRootLine (iso.dataIso.incidenceIso.lineEquiv.symm line) :=
        (iso.dataIso.symm.isRootLine_iff line).mpr root
      have named := iso.rootLabel_map (iso.dataIso.incidenceIso.lineEquiv.symm line) originalRoot
      rw [Equiv.apply_symm_apply] at named
      exact (certificate.section15ActualRootPaddingParticle_label early 1 le_rfl tau earlyBound
        particle parameters.ell s ambientRoots _).trans named.symm⟩
  have full : padded.data.IsFull := by
    unfold padded RegularTrajectoryOn.section15ActualRootPadding
    exact section15WordComponentRootPadding_full _ _ _ _ _ _ _ _ _ _
  have noLinks : padded.data.incidence.linkCount = 0 := by
    change (section15RootPadding _ _ _ _).data.incidence.linkCount = 0
    exact (section15RootPadding_raw_counts _ _ _ _).2.2
  have linkCount : padded.data.incidence.linkCount = M.data.incidence.linkCount := by
    simpa only [Identity.card] using Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv
  refine ⟨fiber, iso.dataIso.isFull_iff.mpr full, linkCount.symm.trans noLinks, placement, ?_⟩
  have moved := physicalLabeledReductionSource_iso iso.dataIso M.wellFormed tau labels Identity.equivFin
    particles (by intro line; simp only [labels, Equiv.trans_apply, Equiv.apply_symm_apply])
    _ (physical labels)
  convert moved using 1
  funext internal
  simp only [placement, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    labels, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

end
end Boltzmann.Estimates.Section6ActualFirstLayerExactRootCover
