module

public import Boltzmann.Molecule.EndpointDecorationReduction
public import Boltzmann.Molecule.Definition317GeometricPrescription

/-!
# Geometric prefixes retain their truth under end redecoration

Definitions 3.8 and 3.17, Footnote 6, arXiv:2408.07818v3, pp.28--30.
Freeing the ambient ends requires freeing the candidate's inherited ends;
restoring them requires the actual retained-edge equivalence. Both relative
witnesses are constructed on the same physical history and all particle
lines. This is not a molecule-data isomorphism or a source-class quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317EndDecoration
open Classical Boltzmann.HardSphere FixedEndMarkMoleculeData EndpointDecorationReduction
open scoped NNReal
noncomputable section

private def freeForm : EdgeForm → EdgeForm
  | .nonemptyEnd _ => .nonemptyEnd .free
  | form => form

private theorem freeBond (data : MoleculeData) (edge : data.incidence.Edge) :
    data.definition73FreeEndRetag.incidence.edgeForm edge = .bond ↔
      data.incidence.edgeForm edge = .bond := by
  cases h : data.incidence.edgeForm edge <;>
    simp [MoleculeData.definition73FreeEndRetag, RawIncidence.definition73FreeEndRetag, h]

private theorem freeInduced {data : MoleculeData} {completed : AtomSubmolecule data}
    {edge : data.incidence.Edge} {form : EdgeForm}
    (h : AtomSubmoleculeInducedEdgeForm data completed edge form) :
    AtomSubmoleculeInducedEdgeForm data.definition73FreeEndRetag completed edge (freeForm form) := by
  cases h with
  | internalBond h => exact .internalBond ⟨(freeBond data edge).mpr h.1, h.2⟩
  | crossingBond h => exact .crossingBond ⟨(freeBond data edge).mpr h.1, h.2⟩
  | inheritedEnd h meets =>
    exact .inheritedEnd (fun bond => h ((freeBond data edge).mp bond)) meets

private def freeRelative {ambient candidate : MoleculeData}
    {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient candidate completed) :
    AtomSubmoleculeRealization ambient.definition73FreeEndRetag
      candidate.definition73FreeEndRetag completed where
  ambientWellFormed := r.ambientWellFormed.definition73FreeEndRetag
  targetWellFormed := r.targetWellFormed.definition73FreeEndRetag
  atomEquiv := r.atomEquiv
  edgeEquiv := r.edgeEquiv
  portEquiv := r.portEquiv
  lineSource := r.lineSource
  atomKind_map := r.atomKind_map
  edgeForm_map edge := freeInduced (r.edgeForm_map edge)
  portEdge_map := r.portEdge_map
  portAtom_map := r.portAtom_map
  portSide_map := r.portSide_map
  lineOfEdge_map := r.lineOfEdge_map
  serialAt_map_iff := r.serialAt_map_iff

private def inheritedMarks {ambient candidate : MoleculeData}
    {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient.definition73FreeEndRetag candidate completed) :
    Finset candidate.incidence.Edge :=
  Finset.univ.filter fun edge => ∃ original : RetainedSubmoleculeEdge ambient completed,
    ambient.incidence.edgeForm original.1 = .nonemptyEnd .fixed ∧
      (r.edgeEquiv original).1 = edge

private theorem mem_inheritedMarks {ambient candidate : MoleculeData}
    {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient.definition73FreeEndRetag candidate completed)
    (original : RetainedSubmoleculeEdge ambient completed) :
    (r.edgeEquiv original).1 ∈ inheritedMarks r ↔
      ambient.incidence.edgeForm original.1 = .nonemptyEnd .fixed := by
  simp only [inheritedMarks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨other, fixed, same⟩
    have equal : other = original := r.edgeEquiv.injective (Subtype.ext same)
    exact equal ▸ fixed
  · intro fixed
    exact ⟨original, fixed, rfl⟩

private theorem inheritedMarks_free {ambient candidate : MoleculeData}
    {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient.definition73FreeEndRetag candidate completed)
    (edge : candidate.incidence.Edge) (member : edge ∈ inheritedMarks r) :
    candidate.incidence.edgeForm edge = .nonemptyEnd .free := by
  simp only [inheritedMarks, Finset.mem_filter, Finset.mem_univ, true_and] at member
  rcases member with ⟨original, fixed, rfl⟩
  have originalForm : AtomSubmoleculeInducedEdgeForm ambient completed original.1
      (ambient.incidence.edgeForm original.1) :=
    .inheritedEnd (by rw [fixed]; intro h; cases h) original.2
  have same := (r.edgeForm_map original).unique (freeInduced originalForm)
  simpa only [fixed, freeForm] using same

private def restoreRelative {ambient candidate : MoleculeData}
    (wellFormed : ambient.WellFormed) {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient.definition73FreeEndRetag candidate completed) :
    AtomSubmoleculeRealization ambient
      (markedData candidate (inheritedMarks r) (inheritedMarks_free r)) completed where
  ambientWellFormed := wellFormed
  targetWellFormed := markedData_wellFormed _ _ _ r.targetWellFormed
  atomEquiv := r.atomEquiv
  edgeEquiv := r.edgeEquiv
  portEquiv := r.portEquiv
  lineSource := r.lineSource
  atomKind_map := r.atomKind_map
  edgeForm_map edge := by
    obtain ⟨form, original, _⟩ := atomSubmoleculeInducedEdgeForm_existsUnique completed edge.1 edge.2
    have same := (r.edgeForm_map edge).unique (freeInduced original)
    change AtomSubmoleculeInducedEdgeForm ambient completed edge.1
      (if (r.edgeEquiv edge).1 ∈ inheritedMarks r then .nonemptyEnd .fixed else _)
    by_cases fixed : ambient.incidence.edgeForm edge.1 = .nonemptyEnd .fixed
    · rw [ite_eq_left ((mem_inheritedMarks r edge).mpr fixed)]
      rw [← fixed]
      exact .inheritedEnd (by rw [fixed]; intro h; cases h) edge.2
    · rw [ite_eq_right (fun member => fixed ((mem_inheritedMarks r edge).mp member))]
      apply (congrArg (AtomSubmoleculeInducedEdgeForm ambient completed edge.1) same).mpr
      cases original with
      | internalBond h => exact .internalBond h
      | crossingBond h => exact .crossingBond h
      | inheritedEnd h meets =>
        have unchanged : freeForm (ambient.incidence.edgeForm edge.1) =
            ambient.incidence.edgeForm edge.1 := by
          cases form : ambient.incidence.edgeForm edge.1 with
          | bond => rfl
          | emptyEnd => rfl
          | nonemptyEnd status =>
            cases status with
            | free => rfl
            | fixed => exact False.elim (fixed form)
        rw [unchanged]
        exact .inheritedEnd h meets
  portEdge_map := r.portEdge_map
  portAtom_map := r.portAtom_map
  portSide_map := r.portSide_map
  lineOfEdge_map := r.lineOfEdge_map
  serialAt_map_iff := r.serialAt_map_iff

private theorem freeFirstOwner {data : MoleculeData} (wf : data.WellFormed)
    (segment : data.incidence.MaximalOvSegment) :
    data.incidence.lineOfEdge (data.definition73FreeEndRetag.incidence.orientedCSkeletonEdge
      wf.definition73FreeEndRetag.linePathWellFormed segment).firstEdge =
    data.incidence.lineOfEdge (data.incidence.orientedCSkeletonEdge
      wf.linePathWellFormed segment).firstEdge :=
  data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    (data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment
      (data.definition73FreeEndRetag.incidence.firstEdge_mem_segment
        wf.definition73FreeEndRetag.linePathWellFormed segment)
      (data.incidence.firstEdge_mem_segment wf.linePathWellFormed segment))

private theorem markedFirstOwner {data : MoleculeData} (wf : data.WellFormed)
    (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    (segment : data.incidence.MaximalOvSegment) :
    data.incidence.lineOfEdge ((markedData data marks free).incidence.orientedCSkeletonEdge
      (markedData_wellFormed data marks free wf).linePathWellFormed segment).firstEdge =
    data.incidence.lineOfEdge (data.incidence.orientedCSkeletonEdge
      wf.linePathWellFormed segment).firstEdge :=
  data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    (data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment
      ((markedData data marks free).incidence.firstEdge_mem_segment
        (markedData_wellFormed data marks free wf).linePathWellFormed segment)
      (data.incidence.firstEdge_mem_segment wf.linePathWellFormed segment))

/-- The same actual history has a relative geometric prefix before and
 after freeing ambient end decorations. Reverse transport restores exactly
 the inherited fixed ends via the witness's retained-edge equivalence. -/
theorem geometricPrefix_freeEndRetag_iff {data : MoleculeData}
    (wellFormed : data.WellFormed) {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) {terminal : ℝ≥0}
    (history : TrajectoryHistory d data.incidence.lineCount terminal)
    (completed : AtomSubmolecule data) :
    Definition317GeometricPrefix (data := data.definition73FreeEndRetag)
        (epsilon := epsilon) tau labels history completed ↔
      Definition317GeometricPrefix (epsilon := epsilon) tau labels history completed := by
  constructor
  · rintro (zero | ⟨candidate, ⟨witness⟩⟩)
    · exact Or.inl zero
    · let relative := witness.submoleculeRealization
      let restored : CompletedPrescribedCMoleculeReductionCandidate epsilon
          (historyFreeContinuation history) tau terminal :=
        { data := markedData candidate.data (inheritedMarks relative) (inheritedMarks_free relative)
          isCMolecule := candidate.isCMolecule
          reduction := markCompleted _ _ candidate.reduction }
      refine Or.inr ⟨restored, ⟨{
        lineRealization := { lineEquiv := witness.lineRealization.lineEquiv, particleLabel_map := ?_ }
        submoleculeRealization := restoreRelative wellFormed relative
        ambientLowestLayerPositive := witness.ambientLowestLayerPositive
        atomLayer_map := witness.atomLayer_map
        atomIncidentLine_map := witness.atomIncidentLine_map }⟩⟩
      intro segment
      change (candidate.reduction.segmentPieceEquiv segment).1.particle =
        labels (witness.lineRealization.lineEquiv _)
      exact (witness.lineRealization.particleLabel_map segment).trans
        (congrArg (fun line => labels (witness.lineRealization.lineEquiv line))
          (markedFirstOwner candidate.reduction.moleculeWellFormed
            (inheritedMarks relative) (inheritedMarks_free relative) segment).symm)
  · rintro (zero | ⟨candidate, ⟨witness⟩⟩)
    · exact Or.inl zero
    · let freed : CompletedPrescribedCMoleculeReductionCandidate epsilon
          (historyFreeContinuation history) tau terminal :=
        { data := candidate.data.definition73FreeEndRetag
          isCMolecule := candidate.isCMolecule
          reduction := freeCompleted candidate.reduction }
      refine Or.inr ⟨freed, ⟨{
        lineRealization := { lineEquiv := witness.lineRealization.lineEquiv, particleLabel_map := ?_ }
        submoleculeRealization := freeRelative witness.submoleculeRealization
        ambientLowestLayerPositive := witness.ambientLowestLayerPositive
        atomLayer_map := witness.atomLayer_map
        atomIncidentLine_map := witness.atomIncidentLine_map }⟩⟩
      intro segment
      change (candidate.reduction.segmentPieceEquiv segment).1.particle =
        labels (witness.lineRealization.lineEquiv _)
      exact (witness.lineRealization.particleLabel_map segment).trans
        (congrArg (fun line => labels (witness.lineRealization.lineEquiv line))
          (freeFirstOwner candidate.reduction.moleculeWellFormed segment).symm)

private theorem freeGate (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGate data.definition73FreeEndRetag labels completed pair ↔
      MoleculePrescribedGate data labels completed pair := by
  have parents : data.definition73FreeEndRetag.incidence.Parent = data.incidence.Parent := by
    funext parent child
    exact propext (data.incidence.definition73FreeEndRetag_parent_iff parent child)
  have descendants (atom : data.incidence.Atom) :
      properDescendantsOf data.definition73FreeEndRetag atom = properDescendantsOf data atom := by
    ext child
    have same : data.definition73FreeEndRetag.incidence.IsDescendant child atom ↔
        data.incidence.IsDescendant child atom := by
      change Relation.ReflTransGen _ atom child ↔ Relation.ReflTransGen _ atom child
      rw [parents]
    exact (mem_properDescendantsOf data.definition73FreeEndRetag atom child).trans
      ((and_congr Iff.rfl same).trans (mem_properDescendantsOf data atom child).symm)
  simp only [MoleculePrescribedGate, IsEnabledNextCollisionAtom, descendants]
  rfl

/-- The actual history-dependent Boolean of Definition 3.17 is identical
on every history, query and pair after freeing end decorations. The result
uses transported geometric witnesses, not the older atom-word replay. -/
theorem geometricGoverning_freeEndRetag {data : MoleculeData}
    (wellFormed : data.WellFormed) {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) :
    definition317GeometricGoverning (d := d) (epsilon := epsilon)
        (data := data.definition73FreeEndRetag) tau labels =
      definition317GeometricGoverning tau labels := by
  funext terminal history pair
  apply Bool.eq_iff_iff.mpr
  simp only [definition317GeometricGoverning_eq_true_iff,
    geometricPrefix_freeEndRetag_iff wellFormed, freeGate]
  rfl

end
end Boltzmann.Molecule.Definition317EndDecoration
