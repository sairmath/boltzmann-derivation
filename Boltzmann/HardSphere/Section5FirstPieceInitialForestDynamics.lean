module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestAttachment
public import Boltzmann.HardSphere.Section5NativePaperGeometricMajorant

/-!
# The original O-deletion chain after attaching the initial forest

Every original deletion step is retained, on the same C/O atoms, ports,
edges and particle lines.  Its newly attached links follow the same literal
forest pairs through the original bottom-end map.  The final geometric
predicate reads the same relative candidates and the same next-atom gate.
This does not identify the old and new full molecule quotient classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics
open Classical Boltzmann.Molecule MeasureTheory
open Section5FirstPieceInitialForestAttachment Definition317ActualGeometricDynamics
open Definition322323GeometricDynamicsIntegral Section5ActualAE.Topological
open scoped NNReal
noncomputable section

private def changedSite (source : Definition57OneLayerMolecule 1)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (included : H0 ⊆ source.molecule.labels.labelSet)
    (noLinks : source.molecule.data.incidence.linkCount = 0)
    (site : ODeletionSite source.molecule.data.incidence) :
    ODeletionSite (attached source forest included noLinks).molecule.data.incidence where
  atom := site.atom
  isO := site.isO
  first := ⟨site.first.lower, site.first.upper, site.first.serial⟩
  second := ⟨site.second.lower, site.second.upper, site.second.serial⟩
  bottom_edges := site.bottom_edges
  top_edges := site.top_edges
  four_edges := site.four_edges
  distinct_lines := site.distinct_lines

private def attachedLinkEquiv (source target : Definition57OneLayerMolecule 1)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (sourceIncluded : H0 ⊆ source.molecule.labels.labelSet)
    (targetIncluded : H0 ⊆ target.molecule.labels.labelSet)
    (sourceEmpty : source.molecule.data.incidence.linkCount = 0)
    (targetEmpty : target.molecule.data.incidence.linkCount = 0) :
    (attached source forest sourceIncluded sourceEmpty).molecule.data.incidence.Link ≃
      (attached target forest targetIncluded targetEmpty).molecule.data.incidence.Link :=
  (forest.linkEquivOfRealizes _ (attached_realizes source forest sourceIncluded sourceEmpty)).symm.trans
    (forest.linkEquivOfRealizes _ (attached_realizes target forest targetIncluded targetEmpty))

private theorem labelPair_endMap (M : LabeledMolecule) (link : M.data.incidence.Link) :
    equation571InitialLinkLabelPair M link =
      Sym2.map (fun bottom : M.data.incidence.BottomEnd =>
        M.labels (M.data.incidence.lineOfEdge bottom.1)) (M.data.links.linkEnds link) := by
  change Sym2.map M.labels
    (Sym2.map M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm (M.data.links.linkEnds link)) = _
  rw [Sym2.map_map]
  rfl

private theorem linkedEnds (source target : Definition57OneLayerMolecule 1)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (sourceIncluded : H0 ⊆ source.molecule.labels.labelSet)
    (targetIncluded : H0 ⊆ target.molecule.labels.labelSet)
    (sourceEmpty : source.molecule.data.incidence.linkCount = 0)
    (targetEmpty : target.molecule.data.incidence.linkCount = 0)
    (deletion : ODeletion source.molecule.data target.molecule.data)
    (names : ∀ line, target.molecule.labels (deletion.lineEquiv line) = source.molecule.labels line)
    (link : (attached source forest sourceIncluded sourceEmpty).molecule.data.incidence.Link) :
    (attached target forest targetIncluded targetEmpty).molecule.data.links.linkEnds
        (attachedLinkEquiv source target forest sourceIncluded targetIncluded sourceEmpty targetEmpty link) =
      Sym2.map deletion.bottomEndEquiv
        ((attached source forest sourceIncluded sourceEmpty).molecule.data.links.linkEnds link) := by
  let sourceLinked := (attached source forest sourceIncluded sourceEmpty).molecule
  let targetLinked := (attached target forest targetIncluded targetEmpty).molecule
  let readTarget := fun bottom : target.molecule.data.incidence.BottomEnd =>
    target.molecule.labels (target.molecule.data.incidence.lineOfEdge bottom.1)
  have faithful : Function.Injective readTarget := by
    intro first second equal
    exact target.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      (target.molecule.labels.injective equal)
  apply Sym2.map.injective faithful
  obtain ⟨edge, rfl⟩ := (forest.linkEquivOfRealizes sourceLinked
    (attached_realizes source forest sourceIncluded sourceEmpty)).surjective link
  have same : equation571InitialLinkLabelPair targetLinked
      (attachedLinkEquiv source target forest sourceIncluded targetIncluded sourceEmpty targetEmpty
        (forest.linkEquivOfRealizes sourceLinked
          (attached_realizes source forest sourceIncluded sourceEmpty) edge)) =
      equation571InitialLinkLabelPair sourceLinked
        (forest.linkEquivOfRealizes sourceLinked
          (attached_realizes source forest sourceIncluded sourceEmpty) edge) := by
    change equation571InitialLinkLabelPair targetLinked
      ((forest.linkEquivOfRealizes targetLinked (attached_realizes target forest targetIncluded targetEmpty))
        ((forest.linkEquivOfRealizes sourceLinked (attached_realizes source forest sourceIncluded sourceEmpty)).symm
          ((forest.linkEquivOfRealizes sourceLinked (attached_realizes source forest sourceIncluded sourceEmpty)) edge))) = _
    rw [Equiv.symm_apply_apply, forest.linkEquivOfRealizes_labelPair,
      forest.linkEquivOfRealizes_labelPair]
  have sameEnds := ((labelPair_endMap targetLinked _).symm.trans same).trans
    (labelPair_endMap sourceLinked _)
  refine sameEnds.trans ?_
  change Sym2.map (fun bottom : source.molecule.data.incidence.BottomEnd =>
    source.molecule.labels (source.molecule.data.incidence.lineOfEdge bottom.1)) _ = _
  induction sourceLinked.data.links.linkEnds
      (forest.linkEquivOfRealizes sourceLinked
        (attached_realizes source forest sourceIncluded sourceEmpty) edge) using Sym2.inductionOn with
  | _ first second =>
    change Sym2.mk _ _ = Sym2.mk _ _
    congr 1 <;> simp only [readTarget, deletion.bottomEndEquiv_edge,
      deletion.lineOfEdge_map, names]

private def linkedStep (source target : Definition57OneLayerMolecule 1)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (sourceIncluded : H0 ⊆ source.molecule.labels.labelSet)
    (targetIncluded : H0 ⊆ target.molecule.labels.labelSet)
    (sourceEmpty : source.molecule.data.incidence.linkCount = 0)
    (targetEmpty : target.molecule.data.incidence.linkCount = 0)
    (deletion : ODeletion source.molecule.data target.molecule.data)
    (names : ∀ line, target.molecule.labels (deletion.lineEquiv line) = source.molecule.labels line) :
    ODeletion (attached source forest sourceIncluded sourceEmpty).molecule.data
      (attached target forest targetIncluded targetEmpty).molecule.data where
  sourceWellFormed := (attached source forest sourceIncluded sourceEmpty).molecule.wellFormed
  targetWellFormed := (attached target forest targetIncluded targetEmpty).molecule.wellFormed
  site := changedSite source forest sourceIncluded sourceEmpty deletion.site
  firstReplacement := deletion.firstReplacement
  secondReplacement := deletion.secondReplacement
  replacements_ne := deletion.replacements_ne
  edgeMap := deletion.edgeMap
  edgeMap_first_lower := deletion.edgeMap_first_lower
  edgeMap_first_upper := deletion.edgeMap_first_upper
  edgeMap_second_lower := deletion.edgeMap_second_lower
  edgeMap_second_upper := deletion.edgeMap_second_upper
  edgeMap_surjective := deletion.edgeMap_surjective
  edgeMap_eq_iff := deletion.edgeMap_eq_iff
  atomEquiv := deletion.atomEquiv
  survivingEdgeEquiv := deletion.survivingEdgeEquiv
  survivingEdgeEquiv_coe := deletion.survivingEdgeEquiv_coe
  portEquiv := deletion.portEquiv
  lineEquiv := deletion.lineEquiv
  linkEquiv := attachedLinkEquiv source target forest sourceIncluded targetIncluded sourceEmpty targetEmpty
  atomKind_map := deletion.atomKind_map
  survivingEdgeForm_map := deletion.survivingEdgeForm_map
  firstReplacementForm := deletion.firstReplacementForm
  secondReplacementForm := deletion.secondReplacementForm
  portAtom_map := deletion.portAtom_map
  portSide_map := deletion.portSide_map
  portEdge_map := deletion.portEdge_map
  lineOfEdge_map := deletion.lineOfEdge_map
  bounds_eq := deletion.bounds_eq
  atomLayer_map := deletion.atomLayer_map
  startLayer_map := deletion.startLayer_map
  finishLayer_map := deletion.finishLayer_map
  bottomEndEquiv := deletion.bottomEndEquiv
  bottomEndEquiv_edge := deletion.bottomEndEquiv_edge
  topEndEquiv := deletion.topEndEquiv
  topEndEquiv_edge := deletion.topEndEquiv_edge
  linkEnds_map := linkedEnds source target forest sourceIncluded targetIncluded sourceEmpty targetEmpty deletion names
  sameMaximalOvSegment_iff := deletion.sameMaximalOvSegment_iff

private theorem chainBounds {source target : MoleculeData} (deletion : AllODeletion source target) :
    source.layers.bounds = target.layers.bounds := by
  induction deletion with
  | done => rfl
  | step first _ ih => exact first.bounds_eq.trans ih

private theorem chainNoLinks {source target : MoleculeData} (deletion : AllODeletion source target)
    (empty : source.incidence.linkCount = 0) : target.incidence.linkCount = 0 := by
  induction deletion with
  | done => exact empty
  | @step source middle _ first _ ih =>
    apply ih
    have same : source.incidence.linkCount = middle.incidence.linkCount := by
      simpa only [RawIncidence.Link, Identity.card] using Fintype.card_congr first.linkEquiv
    exact same.symm.trans empty

private def sourcePiece (source : MoleculeData) (wellFormed : source.WellFormed)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1) :
    Definition57OneLayerMolecule 1 :=
  ⟨⟨source, wellFormed, labels⟩, le_rfl, low, high⟩

private def targetPiece {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1) :
    Definition57OneLayerMolecule 1 :=
  sourcePiece target deletion.target_wellFormed
    ⟨deletion.lineEquiv.symm.toEmbedding.trans labels.toEmbedding⟩
    ((congrArg LayerBounds.ellLo (chainBounds deletion)).symm.trans low)
    ((congrArg LayerBounds.ellHi (chainBounds deletion)).symm.trans high)

private theorem targetIncluded {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1)
    {H0 : Finset ℕ} (included : H0 ⊆ labels.labelSet) :
    H0 ⊆ (targetPiece deletion labels low high).molecule.labels.labelSet := by
  intro label member
  obtain ⟨line, equal⟩ := (labels.mem_labelSet label).mp (included member)
  apply ((targetPiece deletion labels low high).molecule.labels.mem_labelSet label).mpr
  refine ⟨deletion.lineEquiv line, ?_⟩
  change labels (deletion.lineEquiv.symm (deletion.lineEquiv line)) = label
  exact (congrArg labels (deletion.lineEquiv.symm_apply_apply line)).trans equal

private def linkedChain {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1)
    (empty : source.incidence.linkCount = 0)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) (included : H0 ⊆ labels.labelSet) :
    AllODeletion
      (attached (sourcePiece source deletion.source_wellFormed labels low high) forest included empty).molecule.data
      (attached (targetPiece deletion labels low high) forest (targetIncluded deletion labels low high included)
        (chainNoLinks deletion empty)).molecule.data := by
  induction deletion with
  | done source wf isC =>
    exact AllODeletion.done
      (attached (sourcePiece source wf labels low high) forest included empty).molecule.data
      (attached (sourcePiece source wf labels low high) forest included empty).molecule.wellFormed isC
  | @step source middle target first rest ih =>
    let middleLabels : LineLabeling middle.incidence ℕ :=
      ⟨first.lineEquiv.symm.toEmbedding.trans labels.toEmbedding⟩
    have middleLow : middle.layers.bounds.ellLo = 1 :=
      (congrArg LayerBounds.ellLo first.bounds_eq).symm.trans low
    have middleHigh : middle.layers.bounds.ellHi = 1 :=
      (congrArg LayerBounds.ellHi first.bounds_eq).symm.trans high
    have middleEmpty : middle.incidence.linkCount = 0 := by
      have same : source.incidence.linkCount = middle.incidence.linkCount := by
        simpa only [RawIncidence.Link, Identity.card] using Fintype.card_congr first.linkEquiv
      exact same.symm.trans empty
    have middleIncluded : H0 ⊆ middleLabels.labelSet := by
      intro label member
      obtain ⟨line, equal⟩ := (labels.mem_labelSet label).mp (included member)
      apply (middleLabels.mem_labelSet label).mpr
      refine ⟨first.lineEquiv line, ?_⟩
      exact (congrArg labels (first.lineEquiv.symm_apply_apply line)).trans equal
    exact .step
      (linkedStep (sourcePiece source first.sourceWellFormed labels low high)
        (sourcePiece middle first.targetWellFormed middleLabels middleLow middleHigh)
        forest included middleIncluded empty middleEmpty first (fun line =>
          congrArg labels (first.lineEquiv.symm_apply_apply line)))
      (ih middleLabels middleLow middleHigh middleEmpty middleIncluded)

private theorem linkedChain_lines {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1)
    (empty : source.incidence.linkCount = 0)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) (included : H0 ⊆ labels.labelSet) :
    (linkedChain deletion labels low high empty forest included).lineEquiv = deletion.lineEquiv := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
    exact congrArg (first.lineEquiv.trans ·) (ih _ _ _ _ _)

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0) (included : H0 ⊆ M.molecule.labels.labelSet)
  (noLinks : M.molecule.data.incidence.linkCount = 0)

/-- The same original complete O-deletion, with the same literal forest
attached along every step.  Its C terminal and all line maps are constructed
from the supplied deletion, without a new deletion oracle. -/
def attachedDeleted (deleted : AllODeletedCMolecule M.molecule.data) :
    AllODeletedCMolecule (attached M forest included noLinks).molecule.data where
  target := (attached (targetPiece deleted.deletion M.molecule.labels M.lowestLayer_eq M.highestLayer_eq)
    forest (targetIncluded deleted.deletion M.molecule.labels M.lowestLayer_eq M.highestLayer_eq included)
    (chainNoLinks deleted.deletion noLinks)).molecule.data
  deletion := linkedChain deleted.deletion M.molecule.labels M.lowestLayer_eq M.highestLayer_eq
    noLinks forest included

private theorem toInduced {completed : AtomSubmolecule M.molecule.data}
    {edge : M.molecule.data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm M.molecule.data completed edge form) :
    AtomSubmoleculeInducedEdgeForm (attached M forest included noLinks).molecule.data completed edge form := by
  cases induced with
  | internalBond belongs => exact .internalBond belongs
  | crossingBond crosses => exact .crossingBond crosses
  | inheritedEnd form meets => exact .inheritedEnd form meets

private theorem fromInduced {completed : AtomSubmolecule M.molecule.data}
    {edge : M.molecule.data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm
      (attached M forest included noLinks).molecule.data completed edge form) :
    AtomSubmoleculeInducedEdgeForm M.molecule.data completed edge form := by
  cases induced with
  | internalBond belongs => exact .internalBond belongs
  | crossingBond crosses => exact .crossingBond crosses
  | inheritedEnd form meets => exact .inheritedEnd form meets

private def toRelative {candidate : MoleculeData} {completed : AtomSubmolecule M.molecule.data}
    (relative : AtomSubmoleculeRealization M.molecule.data candidate completed) :
    AtomSubmoleculeRealization (attached M forest included noLinks).molecule.data candidate completed where
  ambientWellFormed := (attached M forest included noLinks).molecule.wellFormed
  targetWellFormed := relative.targetWellFormed
  atomEquiv := relative.atomEquiv
  edgeEquiv := relative.edgeEquiv
  portEquiv := relative.portEquiv
  lineSource := relative.lineSource
  atomKind_map := relative.atomKind_map
  edgeForm_map edge := toInduced M forest included noLinks (relative.edgeForm_map edge)
  portEdge_map := relative.portEdge_map
  portAtom_map := relative.portAtom_map
  portSide_map := relative.portSide_map
  lineOfEdge_map := relative.lineOfEdge_map
  serialAt_map_iff := relative.serialAt_map_iff

private def fromRelative {candidate : MoleculeData} {completed : AtomSubmolecule M.molecule.data}
    (relative : AtomSubmoleculeRealization (attached M forest included noLinks).molecule.data candidate completed) :
    AtomSubmoleculeRealization M.molecule.data candidate completed where
  ambientWellFormed := M.molecule.wellFormed
  targetWellFormed := relative.targetWellFormed
  atomEquiv := relative.atomEquiv
  edgeEquiv := relative.edgeEquiv
  portEquiv := relative.portEquiv
  lineSource := relative.lineSource
  atomKind_map := relative.atomKind_map
  edgeForm_map edge := fromInduced M forest included noLinks (relative.edgeForm_map edge)
  portEdge_map := relative.portEdge_map
  portAtom_map := relative.portAtom_map
  portSide_map := relative.portSide_map
  lineOfEdge_map := relative.lineOfEdge_map
  serialAt_map_iff := relative.serialAt_map_iff

private theorem prefix_iff {d : ℕ} {epsilon : ℝ} (width : ℝ≥0)
    (labels : NormalizedLineLabeling M.molecule.data.incidence) {query : ℝ≥0}
    (history : TrajectoryHistory d M.molecule.data.incidence.lineCount query)
    (completed : AtomSubmolecule M.molecule.data) :
    Definition317GeometricPrefix (data := (attached M forest included noLinks).molecule.data)
        (epsilon := epsilon) width labels history completed ↔
      Definition317GeometricPrefix (epsilon := epsilon) width labels history completed := by
  constructor
  · rintro (⟨zero, empty⟩ | ⟨candidate, ⟨relative⟩⟩)
    · exact Or.inl ⟨zero, empty⟩
    · exact Or.inr ⟨candidate, ⟨{
        lineRealization := ⟨relative.lineRealization.lineEquiv, relative.lineRealization.particleLabel_map⟩
        submoleculeRealization := fromRelative M forest included noLinks relative.submoleculeRealization
        ambientLowestLayerPositive := relative.ambientLowestLayerPositive
        atomLayer_map := relative.atomLayer_map
        atomIncidentLine_map := relative.atomIncidentLine_map }⟩⟩
  · rintro (⟨zero, empty⟩ | ⟨candidate, ⟨relative⟩⟩)
    · exact Or.inl ⟨zero, empty⟩
    · exact Or.inr ⟨candidate, ⟨{
        lineRealization := ⟨relative.lineRealization.lineEquiv, relative.lineRealization.particleLabel_map⟩
        submoleculeRealization := toRelative M forest included noLinks relative.submoleculeRealization
        ambientLowestLayerPositive := relative.ambientLowestLayerPositive
        atomLayer_map := relative.atomLayer_map
        atomIncidentLine_map := relative.atomIncidentLine_map }⟩⟩

private theorem governing_eq {d : ℕ} {epsilon : ℝ} (width : ℝ≥0)
    (labels : NormalizedLineLabeling M.molecule.data.incidence) :
    definition317GeometricGoverning (data := (attached M forest included noLinks).molecule.data)
        (d := d) (epsilon := epsilon) width labels =
      definition317GeometricGoverning (data := M.molecule.data) width labels := by
  funext query history pair
  apply Bool.eq_iff_iff.mpr
  simp only [definition317GeometricGoverning_eq_true_iff, prefix_iff M forest included noLinks]
  rfl

/-- Exact equality of the genuine history-dependent governing decisions
after the original C/O chain has been synchronously decorated with H0's
forest.  Query times, strict prefixes, and the original next-atom test stay
unchanged; no assumption about the actual trajectory is supplied. -/
theorem attached_allOGeometricGoverning (deleted : AllODeletedCMolecule M.molecule.data)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) :
    allOGeometricGoverning (attachedDeleted M forest included noLinks deleted)
        labels (d := d) (epsilon := epsilon) tau =
      allOGeometricGoverning deleted labels tau := by
  have names : (attachedDeleted M forest included noLinks deleted).deletion.transportNormalizedLineLabeling labels =
      deleted.deletion.transportNormalizedLineLabeling labels := by
    unfold AllODeletion.transportNormalizedLineLabeling
    rw [show (attachedDeleted M forest included noLinks deleted).deletion.lineEquiv =
      deleted.deletion.lineEquiv from linkedChain_lines deleted.deletion M.molecule.labels
        M.lowestLayer_eq M.highestLayer_eq noLinks forest included]
    rfl
  unfold allOGeometricGoverning
  rw [names]
  exact congrArg (reindexGoverningPropertyParticleCount deleted.deletion.lineCount_eq)
    (governing_eq (targetPiece deleted.deletion M.molecule.labels M.lowestLayer_eq M.highestLayer_eq)
      forest (targetIncluded deleted.deletion M.molecule.labels M.lowestLayer_eq M.highestLayer_eq included)
      (chainNoLinks deleted.deletion noLinks) tau.1 _)

/-- The selected original-coordinate flow, including its exceptional
fallback, is the same function.  Fullness and every Definition-5.7 cap are
already retained by the attachment producer and are not new premises here. -/
theorem attached_geometricTrajectory (deleted : AllODeletedCMolecule M.molecule.data)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricTrajectory (attachedDeleted M forest included noLinks deleted) labels hd positive tau =
      geometricTrajectory deleted labels hd positive tau := by
  unfold geometricTrajectory geometricRealization
  rw [attached_allOGeometricGoverning]
  rfl

private def toReduction {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount} {width : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.molecule.data epsilon gamma width) :
    AssociatedTopologicalReduction (attached M forest included noLinks).molecule.data epsilon gamma width where
  dimension_at_least_two := reduction.dimension_at_least_two
  lowestLayerPositive := reduction.lowestLayerPositive
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := (attached M forest included noLinks).molecule.wellFormed
  trajectoryAdmissible := reduction.trajectoryAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv
  events := {
    eventTime := reduction.events.eventTime
    collisionEquiv := reduction.events.collisionEquiv
    overlapEmbedding := reduction.events.overlapEmbedding
    collision_time := reduction.events.collision_time
    overlap_time := reduction.events.overlap_time }
  collision_incidence := reduction.collision_incidence
  overlap_incidence := reduction.overlap_incidence
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := reduction.sameLine_sameParticle
  layer_time := reduction.layer_time

private def fromReduction {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount} {width : ℝ≥0}
    (reduction : AssociatedTopologicalReduction
      (attached M forest included noLinks).molecule.data epsilon gamma width) :
    AssociatedTopologicalReduction M.molecule.data epsilon gamma width where
  dimension_at_least_two := reduction.dimension_at_least_two
  lowestLayerPositive := reduction.lowestLayerPositive
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := M.molecule.wellFormed
  trajectoryAdmissible := reduction.trajectoryAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv
  events := {
    eventTime := reduction.events.eventTime
    collisionEquiv := reduction.events.collisionEquiv
    overlapEmbedding := reduction.events.overlapEmbedding
    collision_time := reduction.events.collision_time
    overlap_time := reduction.events.overlap_time }
  collision_incidence := reduction.collision_incidence
  overlap_incidence := reduction.overlap_incidence
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := reduction.sameLine_sameParticle
  layer_time := reduction.layer_time

private theorem allOTrajectory_eq (deleted : AllODeletedCMolecule M.molecule.data)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricAllOTrajectory (attachedDeleted M forest included noLinks deleted) labels hd positive tau =
      geometricAllOTrajectory deleted labels hd positive tau := by
  have actual :
      geometricTrajectory (attachedDeleted M forest included noLinks deleted) labels hd positive tau =
        geometricTrajectory deleted labels hd positive tau :=
    attached_geometricTrajectory M forest included noLinks deleted labels hd positive tau
  funext initial
  have firstRead := geometricAllOTrajectory_eq
    (data := (attached M forest included noLinks).molecule.data)
    (attachedDeleted M forest included noLinks deleted) labels hd positive tau initial
  have secondRead := geometricAllOTrajectory_eq (data := M.molecule.data)
    deleted labels hd positive tau initial
  exact firstRead.trans ((congrFun actual initial).trans secondRead.symm)

private theorem support_eq (deleted : AllODeletedCMolecule M.molecule.data)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricReductionSupport (attachedDeleted M forest included noLinks deleted) labels hd positive tau =
      geometricReductionSupport deleted labels hd positive tau := by
  apply Set.ext
  intro initial
  change (∃ reduction : AssociatedTopologicalReduction (attached M forest included noLinks).molecule.data
      epsilon (geometricAllOTrajectory (attachedDeleted M forest included noLinks deleted)
        labels hd positive tau initial) tau.1, reduction.lineParticleEquiv = labels) ↔
    (∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
      (geometricAllOTrajectory deleted labels hd positive tau initial) tau.1,
      reduction.lineParticleEquiv = labels)
  rw [allOTrajectory_eq M forest included noLinks deleted labels hd positive tau]
  constructor
  · rintro ⟨reduction, named⟩
    exact ⟨fromReduction M forest included noLinks reduction, named⟩
  · rintro ⟨reduction, named⟩
    exact ⟨toReduction M forest included noLinks reduction, named⟩

private theorem unsigned_eq (deleted : AllODeletedCMolecule M.molecule.data)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (output : Configuration d M.molecule.data.incidence.lineCount) :
    geometricUnsignedOperator (attachedDeleted M forest included noLinks deleted) labels hd positive tau density output =
      geometricUnsignedOperator deleted labels hd positive tau density output := by
  let rawSum := fun
    (flow : Configuration d M.molecule.data.incidence.lineCount → RawTrajectory d M.molecule.data.incidence.lineCount)
    (support : Set (Configuration d M.molecule.data.incidence.lineCount)) =>
      ∑' initial : {initial // flow initial (associatedTransportTime M.molecule.data tau.1) = output},
        support.indicator density initial.1
  exact congrArg₂ rawSum
    (allOTrajectory_eq M forest included noLinks deleted labels hd positive tau)
    (support_eq M forest included noLinks deleted labels hd positive tau)

/-- The ORIGINAL native PAPER operator is bounded by the genuinely
attached first-piece geometric operator, before every nonnegative input
density.  The original PAPER multiplier, original finite raw fiber and
original L1 history kernel remain intact; no PAPER or geometric L1
invariance is assumed. -/
theorem ae_originalPaperOperator_attached_geometric_bounds
    (deleted : AllODeletedCMolecule M.molecule.data) {N : ℕ}
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    {caps : Definition57Parameters} (clusterBounds : Definition57ExactEveryClusterWithinBounds caps M.molecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ output : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d M.molecule.data.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        0 ≤ phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M deleted bounds hd positive caps.Lambda caps.Gamma
            tau index initial * density initial) output ∧
        phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M deleted bounds hd positive caps.Lambda caps.Gamma
            tau index initial * density initial) output ≤
          geometricUnsignedOperator (attachedDeleted M forest included noLinks deleted)
            Identity.equivFin hd positive tau density output := by
  filter_upwards [ae_canonicalNativePaperOperator_geometric_bounds M deleted bounds clusterBounds hd positive tau index]
    with output bounded
  intro density nonnegative
  rw [unsigned_eq]
  exact bounded density nonnegative

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics
open Classical Boltzmann.Molecule
open Section5FirstPieceInitialForestAttachment
noncomputable section

private theorem linkedChain_clusters {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1)
    (empty : source.incidence.linkCount = 0)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (included : H0 ⊆ labels.labelSet) :
    definition57AllODeletionClusterEquiv
        (linkedChain deletion labels low high empty forest included) =
      definition57AllODeletionClusterEquiv deletion := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
    exact congrArg (first.deletedClusterEquiv.trans ·) (ih _ _ _ _ _)

private theorem linkedChain_edges {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (labels : LineLabeling source.incidence ℕ)
    (low : source.layers.bounds.ellLo = 1) (high : source.layers.bounds.ellHi = 1)
    (empty : source.incidence.linkCount = 0)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (included : H0 ⊆ labels.labelSet) :
    definition57AllODeletionEdgeMap
        (linkedChain deletion labels low high empty forest included) =
      definition57AllODeletionEdgeMap deletion := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
    exact congrArg (fun map => fun edge => map (first.edgeMap edge)) (ih _ _ _ _ _)

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)
  (noLinks : M.molecule.data.incidence.linkCount = 0)

/-- Synchronous initial-link attachment retains the supplied deletion's
literal particle-line map. The canonical BODY reader consumes this identity. -/
theorem attachedDeleted_lineEquiv (deleted : AllODeletedCMolecule M.molecule.data) :
    (attachedDeleted M forest included noLinks deleted).deletion.lineEquiv =
      deleted.deletion.lineEquiv :=
  linkedChain_lines deleted.deletion M.molecule.labels M.lowestLayer_eq
    M.highestLayer_eq noLinks forest included

/-- Synchronous initial-link attachment retains the supplied deletion's
literal C-cluster map. No isomorphism on initial links is asserted. -/
theorem attachedDeleted_clusterEquiv (deleted : AllODeletedCMolecule M.molecule.data) :
    definition57AllODeletionClusterEquiv
        (attachedDeleted M forest included noLinks deleted).deletion =
      definition57AllODeletionClusterEquiv deleted.deletion :=
  linkedChain_clusters deleted.deletion M.molecule.labels M.lowestLayer_eq
    M.highestLayer_eq noLinks forest included

/-- The edge reader used by ordered contact is the original deletion map. -/
theorem attachedDeleted_edgeMap (deleted : AllODeletedCMolecule M.molecule.data) :
    definition57AllODeletionEdgeMap
        (attachedDeleted M forest included noLinks deleted).deletion =
      definition57AllODeletionEdgeMap deleted.deletion :=
  linkedChain_edges deleted.deletion M.molecule.labels M.lowestLayer_eq
    M.highestLayer_eq noLinks forest included

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics
