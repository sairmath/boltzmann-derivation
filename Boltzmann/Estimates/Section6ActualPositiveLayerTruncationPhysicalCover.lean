module

public import Boltzmann.Estimates.Section6ActualFullTruncationHistorySource
public import Boltzmann.HardSphere.Section15FirstBadTruncationTopClause
public import Boltzmann.Molecule.Section15ExactTruncationLayerCount
public import Boltzmann.Molecule.Section15RootPaddingFull
public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite
public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.Definition73MoleculeIsoInitialLinkFactor
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Boltzmann.HardSphere.Section15PhysicalBadWordIdentity
public import Boltzmann.HardSphere.Section15PhysicalSectorAgreement
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The actual positive bad source in its finite qualified top classes

The genuine first bad index supplies the same full single top layer,
original top clause and every missing empty root spectator. Its literal
ambient injection is produced on one original-volume conull set before
all actual certificates. Complete molecule/root-label isomorphisms move
that injection to the finite qualified quotient's out representative.

The finite code keeps all raw carriers, the original single layer and
initial links, and precisely the original root labels. Each attained class
retains its genuine first-bad core from the SAME original E certificate,
including its cut index; no E certificate for arbitrary padded top data is
assumed or asserted. The physical event is the same canonical source used
by the positive preceding-correlation PAPER consumer.

The general placement and physical-isomorphism proofs are extracted from
the existing first-layer author draft and reused without changing their
mathematics. This module does not assert the complete whole-class image,
a source marginal law, numerical rate, or a multilevel FTrc qualification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere MoleculeData
open scoped NNReal BigOperators
noncomputable section

/-- Actual ambient particles with every original root fixed pointwise. -/
abbrev RootFixedPlacement (N : ℕ) (M : LabeledMolecule) :=
  {placement : M.data.incidence.Line ↪ Fin N //
    ∀ line, M.data.layers.IsRootLine line → (placement line).val + 1 = M.labels line}

instance rootFixedPlacement_finite (N : ℕ) (M : LabeledMolecule) :
    Finite (RootFixedPlacement N M) := inferInstance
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
private def rootFixedPlacementEquivExternal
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

/-- Exactly the full, empty-link, genuinely qualified original top objects. -/
abbrev topRepresentative (parameters : Definition320Parameters) (s : ℕ) :=
  {M : Definition57OneLayerMolecule parameters.ell //
    M.molecule.data.IsFull ∧
      M.molecule.data.incidence.linkCount = 0 ∧
      Definition320TruncationTopClause parameters M.molecule.data M.molecule.wellFormed ∧
      M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s}

/-- The same structure/root-label equivalence, restricted to the actual top. -/
abbrev topClass (parameters : Definition320Parameters) (s : ℕ) :=
  Quotient (Setoid.comap
    (fun M : topRepresentative parameters s => M.1.molecule) labeledMoleculeSetoid)

private theorem top_atomsAt_eq_univ {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  apply M.molecule.data.layers.mem_atomsAt _ atom |>.mpr
  apply Subtype.ext
  have lower := AtomLayer.lower_le (M.molecule.data.layers.atomLayer atom)
  have upper := AtomLayer.le_upper (M.molecule.data.layers.atomLayer atom)
  change (M.molecule.data.layers.atomLayer atom).1 = M.molecule.data.layers.bounds.ellHi
  have single := M.lowestLayer_eq.trans M.highestLayer_eq.symm
  omega

private theorem top_linesOccurringAt_eq_univ {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    M.molecule.data.layers.linesOccurringAt M.molecule.data.layers.bounds.top = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro line
  apply M.molecule.data.layers.mem_linesOccurringAt _ line |>.mpr
  have single := M.lowestLayer_eq.trans M.highestLayer_eq.symm
  have start : M.molecule.data.layers.startLayer line = M.molecule.data.layers.bounds.top := by
    apply Subtype.ext
    have lower := AtomLayer.lower_le (M.molecule.data.layers.startLayer line)
    have upper := AtomLayer.le_upper (M.molecule.data.layers.startLayer line)
    change (M.molecule.data.layers.startLayer line).1 = M.molecule.data.layers.bounds.ellHi
    omega
  have coverage := M.molecule.data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi
    single line
  rw [start] at coverage
  exact ⟨by rw [start], coverage⟩

private def topLineBound (parameters : Definition320Parameters) : ℕ :=
  3 * parameters.clusterCap parameters.ell

private def topAtomBound (parameters : Definition320Parameters) : ℕ :=
  3 * parameters.clusterCap parameters.ell + 2 * parameters.recollisionCap

private theorem top_raw_counts {parameters : Definition320Parameters} {s : ℕ}
    (M : topRepresentative parameters s) :
    M.1.molecule.data.incidence.atomCount ≤ topAtomBound parameters ∧
      M.1.molecule.data.incidence.edgeCount ≤
        4 * topAtomBound parameters + topLineBound parameters ∧
      M.1.molecule.data.incidence.portCount ≤ 4 * topAtomBound parameters ∧
      M.1.molecule.data.incidence.lineCount ≤ topLineBound parameters ∧
      M.1.molecule.data.incidence.linkCount ≤ 0 := by
  rcases M.2 with ⟨_full, noLinks, top, _roots⟩
  have lines : M.1.molecule.data.incidence.lineCount ≤ topLineBound parameters := by
    have bound := top.2.2.1
    rw [top_linesOccurringAt_eq_univ M.1] at bound
    simpa only [topLineBound, Finset.card_univ, Identity.card] using bound
  have atoms : M.1.molecule.data.incidence.atomCount ≤ topAtomBound parameters := by
    have localCount := M.1.molecule.data.section15ExactLayer_atom_count_le_lines_add_rank
      M.1.molecule.wellFormed M.1.molecule.data.layers.bounds.top
    have rank := top.2.2.2.1
    rw [top_atomsAt_eq_univ M.1, top_linesOccurringAt_eq_univ M.1] at localCount
    rw [top_atomsAt_eq_univ M.1] at rank
    simp only [Finset.card_univ, Identity.card] at localCount
    dsimp only [topAtomBound, topLineBound] at lines ⊢
    omega
  have ports : M.1.molecule.data.incidence.portCount ≤ 4 * topAtomBound parameters := by
    rw [M.1.molecule.data.incidence.portCount_eq_four_mul_atomCount
      M.1.molecule.wellFormed.atomsHaveTwoTopPorts M.1.molecule.wellFormed.atomsHaveTwoBottomPorts]
    exact Nat.mul_le_mul_left 4 atoms
  refine ⟨atoms, ?_, ports, lines, ?_⟩
  · exact (M.1.molecule.data.incidence.edgeCount_le_portCount_add_lineCount
      M.1.molecule.wellFormed.linePathWellFormed).trans (Nat.add_le_add ports lines)
  · exact noLinks.le

private def topBounds (parameters : Definition320Parameters) : LayerBounds :=
  ⟨parameters.ell, parameters.ell, le_rfl⟩

private abbrev topBoundedRaw (parameters : Definition320Parameters) :=
  RawIncidenceWithBoundedCounts (topAtomBound parameters)
    (4 * topAtomBound parameters + topLineBound parameters)
    (4 * topAtomBound parameters) (topLineBound parameters) 0

private abbrev topCode (parameters : Definition320Parameters) (s : ℕ) :=
  Σ raw : topBoundedRaw parameters,
    LayerDataWithBounds raw.1 (topBounds parameters) × InitialLinkData raw.1 ×
      (raw.1.Line → Option {label : ℕ // label ∈ Finset.Icc 1 s})

private theorem topCode_finite (parameters : Definition320Parameters) (s : ℕ) :
    Finite (topCode parameters s) := by
  letI : Finite (topBoundedRaw parameters) := rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : topBoundedRaw parameters) : Finite (LayerDataWithBounds raw.1 (topBounds parameters)) :=
    layerDataWithBounds_finite raw.1 (topBounds parameters)
  letI (raw : topBoundedRaw parameters) : Finite (InitialLinkData raw.1) :=
    initialLinkData_finite raw.1
  infer_instance

private def topRepresentativeCode {parameters : Definition320Parameters} {s : ℕ}
    (M : topRepresentative parameters s) : topCode parameters s :=
  ⟨⟨M.1.molecule.data.incidence, top_raw_counts M⟩,
    ⟨M.1.molecule.data.layers, LayerBounds.ext' M.1.lowestLayer_eq M.1.highestLayer_eq⟩,
    M.1.molecule.data.links,
    fun line => if root : M.1.molecule.data.layers.IsRootLine line then
      some ⟨M.1.molecule.labels line, by
        have named := Finset.mem_image_of_mem M.1.molecule.labels.toEmbedding
          ((M.1.molecule.data.layers.mem_rootLines line).mpr root)
        change M.1.molecule.labels line ∈
          M.1.molecule.labels.rootLabelSet M.1.molecule.data.layers at named
        have roots : M.1.molecule.labels.rootLabelSet M.1.molecule.data.layers =
            Finset.Icc 1 s := M.2.2.2.2
        simpa only [roots] using named⟩
    else none⟩

private theorem top_equivalent_of_code_eq {parameters : Definition320Parameters} {s : ℕ}
    (M N : topRepresentative parameters s)
    (equal : topRepresentativeCode M = topRepresentativeCode N) :
    LabeledMoleculeEquivalent M.1.molecule N.1.molecule := by
  rcases M with ⟨⟨⟨⟨rawM, layersM, linksM⟩, wfM, labelsM⟩, posM, loM, hiM⟩, hM⟩
  rcases N with ⟨⟨⟨⟨rawN, layersN, linksN⟩, wfN, labelsN⟩, posN, loN, hiN⟩, hN⟩
  unfold topRepresentativeCode at equal
  obtain ⟨rawEq, restEq⟩ := Sigma.mk.inj_iff.mp equal
  have incidence : rawM = rawN := Subtype.ext_iff.mp rawEq
  subst incidence
  have rest := eq_of_heq restEq
  obtain ⟨layerEq, tailEq⟩ := Prod.mk.inj rest
  have layers : layersM = layersN := Subtype.ext_iff.mp layerEq
  subst layers
  obtain ⟨links, labels⟩ := Prod.mk.inj tailEq
  subst links
  apply labeledMoleculeEquivalent_of_eq_data_of_rootLabels
  intro line root
  have atLine := congrFun labels line
  simp only [dite_eq_left root, Option.some.injEq, Subtype.mk.injEq] at atLine
  exact atLine.symm

private def topClassCode {parameters : Definition320Parameters} {s : ℕ}
    (cls : topClass parameters s) : topCode parameters s :=
  topRepresentativeCode (Quotient.out cls)

private theorem topClassCode_injective (parameters : Definition320Parameters) (s : ℕ) :
    Function.Injective (topClassCode (parameters := parameters) (s := s)) := by
  intro first second equal
  have equivalent := top_equivalent_of_code_eq (Quotient.out first) (Quotient.out second) equal
  calc
    first = Quotient.mk _ (Quotient.out first) := (Quotient.out_eq first).symm
    _ = Quotient.mk _ (Quotient.out second) := Quotient.sound equivalent
    _ = second := Quotient.out_eq second

/-- Finite top classes, from their actual parameter-only raw and root codes. -/
theorem topClass_finite (parameters : Definition320Parameters) (s : ℕ) :
    Finite (topClass parameters s) := by
  letI := topCode_finite parameters s
  exact Finite.of_injective _ (topClassCode_injective parameters s)

/-- A top comes from a genuine first-bad component of ONE original E
certificate. Its original word and cut index remain coupled; this records
the actual core plus empty-root padding, not a new padded E certificate. -/
def originalExtendedTopProvenance (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (parameters : Definition320Parameters) (s : ℕ) (M : LabeledMolecule) : Prop :=
  ∃ (N : ℕ) (current : Configuration d N)
    (certificate : ExtendedDynamicsCertificate epsilon current)
    (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (localBound : query ≤ tau.1) (index : Fin regular.strictPastCollisionCount),
    let early := regular.section15AfterEventRegular index
    let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
      simpa only [Nat.cast_one, one_mul] using
        (regular.section15AfterEventQuery_lt_query index).le.trans localBound
    let particle := (regular.strictPastCollisionOrderedPair index).1.1
    s ≤ N ∧
    (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
      (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
        (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
    ¬ (orderedPhysicalCollisionWordGraph
      (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps
        (parameters.clusterCap parameters.ell) parameters.recollisionCap ∧
      Nonempty (LabeledMoleculeIso
        (early.section15ActualRootPadding 1 le_rfl tau earlyBound particle parameters.ell s) M)

/-- Only the finite qualified top classes actually attained from the
same original E word construction. Provenance is produced in the cover. -/
abbrev actualSourceTopClass (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (parameters : Definition320Parameters) (s : ℕ) :=
  {cls : topClass parameters s //
    originalExtendedTopProvenance d epsilon tau parameters s (Quotient.out cls).1.molecule}

instance actualSourceTopClass_finite (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (parameters : Definition320Parameters) (s : ℕ) :
    Finite (actualSourceTopClass d epsilon tau parameters s) := by
  letI := topClass_finite parameters s
  infer_instance

/-- Keep the genuine including-event failure before transporting its
bounds to the SAME component. Separate elaboration avoids unfolding the
physical placement construction while selecting the original index. -/
private theorem actualExtendedHistory_bad_topClause
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (parameters : Definition320Parameters)
    (lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (s : ℕ) (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      (parameters.clusterCap parameters.ell) parameters.recollisionCap) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let component := regular.section15FirstBadRootComponent tau localBound index
      let padded := section15RootPadding component parameters.ell (paperParticleLabelSet s)
        (regular.section15FirstBadRootComponent_noLinks tau localBound index)
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
      ¬ (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap ∧
      Definition320TruncationTopClause parameters padded.data padded.wellFormed ∧
      padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s := by
  obtain ⟨index, _before, _collision, prior, bounds⟩ :=
    section15ExtendedHistory_first_bad_prefix certificate regular
      (parameters.clusterCap parameters.ell) parameters.recollisionCap
      lambdaPositive gammaPositive bad
  have prefixBad : ¬ (orderedPhysicalCollisionWordGraph
      (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps
        (parameters.clusterCap parameters.ell) parameters.recollisionCap := by
    intro caps
    have bounded := caps (regular.strictPastCollisionOrderedPair index).1.1
    rcases bounds.2.2 with particles | rank
    · exact (not_lt_of_ge bounded.1) particles
    · exact (not_lt_of_ge bounded.2) rank
  let component := regular.section15FirstBadRootComponent tau localBound index
  have size := regular.section15FirstBadWordCuttingData_particle_count 1 le_rfl tau
    (by simpa only [Nat.cast_one, one_mul] using localBound) index
  have rank := regular.section15FirstBadWordCuttingData_recollision 1 le_rfl tau
    (by simpa only [Nat.cast_one, one_mul] using localBound) index
  change component.data.incidence.particleLineNumber = _ at size
  change component.data.incidence.recollisionNumber component.wellFormed.bondOrientation Finset.univ = _
    at rank
  dsimp only at bounds
  rw [← size, ← rank] at bounds
  have topClause := regular.section15FirstBadRootPadding_truncationTopClause tau localBound
    index parameters s rootBound bounds.1
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using bounds.2.1) bounds.2.2
  exact ⟨index, prior, prefixBad, topClause,
    section15RootPadding_paper_roots component parameters.ell
      (regular.section15FirstBadRootComponent_noLinks tau localBound index) s⟩

/-- Assemble the same first-bad top and its actual restricted physical
source. The initial exclusion here is an internal input subsequently
produced uniformly by the public original-volume AE statement. -/
private theorem actualExtendedHistory_bad_topPhysicalSource
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (parameters : Definition320Parameters) (outputPositive : 1 ≤ parameters.ell)
    (lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (s : ℕ) (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (ambientRoots : s ≤ N) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (noZero : ¬ CollisionAt epsilon certificate.trajectory 0)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      (parameters.clusterCap parameters.ell) parameters.recollisionCap) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let early := regular.section15AfterEventRegular index
      let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
        simpa only [Nat.cast_one, one_mul] using
          (regular.section15AfterEventQuery_lt_query index).le.trans localBound
      let particle := (regular.strictPastCollisionOrderedPair index).1.1
      let M : Definition57OneLayerMolecule parameters.ell :=
        { molecule := early.section15ActualRootPadding 1 le_rfl tau earlyBound
            particle parameters.ell s
          layer_positive := outputPositive
          lowestLayer_eq := rfl
          highestLayer_eq := rfl }
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
      ¬ (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap ∧
      M.molecule.data.IsFull ∧
      M.molecule.data.incidence.linkCount = 0 ∧
      Definition320TruncationTopClause parameters M.molecule.data M.molecule.wellFormed ∧
      M.molecule.labels.rootLabelSet M.molecule.data.layers = paperParticleLabelSet s ∧
      ∃ placement : RootFixedPlacement N M.molecule,
        (∀ line, (placement.1 line).val + 1 = M.molecule.labels line) ∧
        ∀ labels : NormalizedLineLabeling M.molecule.data.incidence,
          (fun internal => initial (placement.1 (labels.symm internal))) ∈
            definition73PhysicalLabeledReductionTimeSet M.molecule.data epsilon tau labels
              (definition73RealAssociatedTimeDomain M.molecule.data.layers tau) := by
  obtain ⟨index, prior, prefixBad, topClause, rootLabels⟩ :=
    actualExtendedHistory_bad_topClause certificate regular tau localBound parameters
      lambdaPositive gammaPositive s rootBound bad
  let early := regular.section15AfterEventRegular index
  let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
    simpa only [Nat.cast_one, one_mul] using
      (regular.section15AfterEventQuery_lt_query index).le.trans localBound
  let particle := (regular.strictPastCollisionOrderedPair index).1.1
  let M : Definition57OneLayerMolecule parameters.ell :=
    { molecule := early.section15ActualRootPadding 1 le_rfl tau earlyBound
        particle parameters.ell s
      layer_positive := outputPositive
      lowestLayer_eq := rfl
      highestLayer_eq := rfl }
  have full : M.molecule.data.IsFull := by
    change (early.section15ActualRootPadding 1 le_rfl tau earlyBound
      particle parameters.ell s).data.IsFull
    unfold RegularTrajectoryOn.section15ActualRootPadding
    exact section15WordComponentRootPadding_full _ _ _ _ _ _ _ _ _ _
  have noLinks : M.molecule.data.incidence.linkCount = 0 := by
    change (section15RootPadding _ _ _ _).data.incidence.linkCount = 0
    exact (section15RootPadding_raw_counts _ _ _ _).2.2
  let placement : RootFixedPlacement N M.molecule :=
    ⟨certificate.section15ActualRootPaddingParticle early 1 le_rfl tau earlyBound
        particle parameters.ell s ambientRoots, by
      intro line _root
      exact certificate.section15ActualRootPaddingParticle_label early 1 le_rfl tau
        earlyBound particle parameters.ell s ambientRoots line⟩
  refine ⟨index, prior, prefixBad, full, noLinks, topClause, rootLabels, placement, ?_, ?_⟩
  · intro line
    exact certificate.section15ActualRootPaddingParticle_label early 1 le_rfl tau
      earlyBound particle parameters.ell s ambientRoots line
  · intro labels
    exact certificate.section6ActualRootPaddingInitial_mem_physicalLabeledSource
      early 1 le_rfl tau earlyBound particle parameters.ell s ambientRoots dimension positive
      outputPositive ((regular.section15AfterEventQuery_lt_query index).le.trans localBound)
      noZero labels

/-- One original current-volume conull set produces the genuine qualified
top source from the literal physical bad-word event, uniformly over all
E certificates and local horizons. The same actual first-bad index is used
for the top clause, root padding, placement and every normalized particle
reader. This is a top-source cover, not a multilayer FTrc class sum. -/
private theorem ae_actualPositiveLayer_physicalBadSource_topPhysicalSource
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
        (parameters : Definition320Parameters) (outputPositive : 1 ≤ parameters.ell)
        (_lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
        (_gammaPositive : 1 ≤ parameters.recollisionCap)
        (s : ℕ) (_rootBound : s ≤ parameters.clusterCap parameters.ell)
        (_ambientRoots : s ≤ N),
        initial ∈ Section15.section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (parameters.clusterCap parameters.ell) parameters.recollisionCap (query : ℝ) →
        ∃ index : Fin regular.strictPastCollisionCount,
          let early := regular.section15AfterEventRegular index
          let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
            simpa only [Nat.cast_one, one_mul] using
              (regular.section15AfterEventQuery_lt_query index).le.trans localBound
          let particle := (regular.strictPastCollisionOrderedPair index).1.1
          let M : Definition57OneLayerMolecule parameters.ell :=
            { molecule := early.section15ActualRootPadding 1 le_rfl tau earlyBound
                particle parameters.ell s
              layer_positive := outputPositive
              lowestLayer_eq := rfl
              highestLayer_eq := rfl }
          (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
            (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
              (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
          ¬ (orderedPhysicalCollisionWordGraph
            (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps
              (parameters.clusterCap parameters.ell) parameters.recollisionCap ∧
          M.molecule.data.IsFull ∧
          M.molecule.data.incidence.linkCount = 0 ∧
          Definition320TruncationTopClause parameters M.molecule.data M.molecule.wellFormed ∧
          M.molecule.labels.rootLabelSet M.molecule.data.layers = paperParticleLabelSet s ∧
          ∃ placement : RootFixedPlacement N M.molecule,
            (∀ line, (placement.1 line).val + 1 = M.molecule.labels line) ∧
            ∀ labels : NormalizedLineLabeling M.molecule.data.incidence,
              (fun internal => initial (placement.1 (labels.symm internal))) ∈
                definition73PhysicalLabeledReductionTimeSet M.molecule.data epsilon tau labels
                  (definition73RealAssociatedTimeDomain M.molecule.data.layers tau) := by
  filter_upwards [Section15.section15_ae_physicalBadWordSource_iff_actual_bad
      (M := section15PhysicalSectorCarrier N) (by omega : 0 < d) positive,
    ae_allTrajectories_noInitialCollision (d := d) (N := N) positive]
    with initial actual noZero
  intro certificate query regular tau localBound parameters outputPositive lambdaPositive gammaPositive
    s rootBound ambientRoots member
  have bad := (actual certificate query regular (section15PhysicalSectorLabels N)
    (parameters.clusterCap parameters.ell) parameters.recollisionCap).mp member
  exact actualExtendedHistory_bad_topPhysicalSource certificate regular tau localBound parameters
    outputPositive lambdaPositive gammaPositive s rootBound ambientRoots dimension positive
    (noZero certificate.trajectory certificate.initial) bad

/-- The literal physical bad current has a genuine root-fixed injection
into a member of the finite qualified top quotient. The SAME canonical
physical source used by the positive PAPER consumer is retained. -/
theorem ae_actualPositiveLayer_physicalBadSource_topClassCover
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
        (parameters : Definition320Parameters) (_outputPositive : 1 ≤ parameters.ell)
        (_lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
        (_gammaPositive : 1 ≤ parameters.recollisionCap)
        (s : ℕ) (_rootBound : s ≤ parameters.clusterCap parameters.ell)
        (_ambientRoots : s ≤ N),
        initial ∈ Section15.section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (parameters.clusterCap parameters.ell) parameters.recollisionCap (query : ℝ) →
        ∃ (index : Fin regular.strictPastCollisionCount)
          (fiber : actualSourceTopClass d epsilon tau parameters s),
          let early := regular.section15AfterEventRegular index
          let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
            simpa only [Nat.cast_one, one_mul] using
              (regular.section15AfterEventQuery_lt_query index).le.trans localBound
          let particle := (regular.strictPastCollisionOrderedPair index).1.1
          let M := (Quotient.out fiber.1).1
          let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s (Quotient.out fiber.1).2.2.2.2
          Nonempty (LabeledMoleculeIso
            (early.section15ActualRootPadding 1 le_rfl tau earlyBound particle parameters.ell s) M.molecule) ∧
          ∃ placement : RootFixedPlacement N M.molecule,
            (fun internal => initial (placement.1 (labels.symm internal))) ∈
              definition73PhysicalLabeledReductionTimeSet M.molecule.data epsilon tau labels
                (definition73RealAssociatedTimeDomain M.molecule.data.layers tau) := by
  filter_upwards [ae_actualPositiveLayer_physicalBadSource_topPhysicalSource dimension positive]
    with initial source
  intro certificate query regular tau localBound parameters outputPositive lambdaPositive gammaPositive
    s rootBound ambientRoots bad
  obtain ⟨index, prior, prefixBad, full, noLinks, topClause, roots, originalPlacement, _allLabels, physical⟩ :=
    source certificate query regular tau localBound parameters outputPositive lambdaPositive
      gammaPositive s rootBound ambientRoots bad
  let early := regular.section15AfterEventRegular index
  let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
    simpa only [Nat.cast_one, one_mul] using
      (regular.section15AfterEventQuery_lt_query index).le.trans localBound
  let particle := (regular.strictPastCollisionOrderedPair index).1.1
  let M : Definition57OneLayerMolecule parameters.ell :=
    { molecule := early.section15ActualRootPadding 1 le_rfl tau earlyBound
        particle parameters.ell s
      layer_positive := outputPositive
      lowestLayer_eq := rfl
      highestLayer_eq := rfl }
  let original : topRepresentative parameters s := ⟨M, full, noLinks, topClause, roots⟩
  let cls : topClass parameters s := Quotient.mk _ original
  let target := (Quotient.out cls).1
  let targetLabels := remark513CanonicalPhysicalNormalizedLineLabeling
    target s (Quotient.out cls).2.2.2.2
  have represented : (Quotient.mk _ original : topClass parameters s) =
      Quotient.mk _ (Quotient.out cls) := (Quotient.out_eq cls).symm
  obtain ⟨iso⟩ : Nonempty (LabeledMoleculeIso M.molecule target.molecule) := Quotient.exact represented
  let particles := finCongr iso.dataIso.definition73LineCount_eq
  let sourceLabels : NormalizedLineLabeling M.molecule.data.incidence :=
    iso.dataIso.incidenceIso.lineEquiv.trans (targetLabels.trans particles.symm)
  let placement : RootFixedPlacement N target.molecule :=
    ⟨iso.dataIso.incidenceIso.lineEquiv.symm.toEmbedding.trans originalPlacement.1, by
      intro line root
      have originalRoot : M.molecule.data.layers.IsRootLine
          (iso.dataIso.incidenceIso.lineEquiv.symm line) :=
        (iso.dataIso.symm.isRootLine_iff line).mpr root
      have named := iso.rootLabel_map (iso.dataIso.incidenceIso.lineEquiv.symm line) originalRoot
      rw [Equiv.apply_symm_apply] at named
      exact (originalPlacement.2 _ originalRoot).trans named.symm⟩
  have provenance : originalExtendedTopProvenance d epsilon tau parameters s target.molecule :=
    ⟨N, initial, certificate, query, regular, localBound, index, ambientRoots, prior, prefixBad, ⟨iso⟩⟩
  let fiber : actualSourceTopClass d epsilon tau parameters s := ⟨cls, provenance⟩
  refine ⟨index, fiber, ⟨iso⟩, placement, ?_⟩
  have moved := physicalLabeledReductionSource_iso iso.dataIso target.molecule.wellFormed
    tau sourceLabels targetLabels particles
    (by intro line; simp only [sourceLabels, Equiv.trans_apply, Equiv.apply_symm_apply])
    _ (physical sourceLabels)
  convert moved using 1
  funext internal
  simp only [placement, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    sourceLabels, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
