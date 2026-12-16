module

public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.Definition73OneCollisionFullReduction
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
public import Boltzmann.Molecule.CompletedPrescribedReduction

/-!
# End decorations and the actual geometric reduction

Definitions 3.1--3.3, 3.8 and 3.17, including Footnote 6, and equation
(3.8), arXiv:2408.07818v3, pp.25--30 and 33. The literal segments,
occurrences, clocks and physical line owners are retained when admissible
free ends are marked fixed or all ends are freed. Both directions of the
associated reduction are constructed. This compares reductions of the SAME
trajectory; equality of separately prescribed trajectories is not assumed.
No source class is identified or removed from (5.87).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.EndpointDecorationReduction

open Classical Boltzmann.HardSphere FixedEndMarkMoleculeData
open scoped NNReal
noncomputable section

private theorem markedParent (data : MoleculeData) (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    (parent child : data.incidence.Atom) :
    (markedData data marks free).incidence.Parent parent child ↔
      data.incidence.Parent parent child := by
  change (∃ edge, (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else
      data.incidence.edgeForm edge) = .bond ∧ _ ∧ _) ↔ _
  constructor <;> rintro ⟨edge, bond, bottom, top⟩
  · by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, reduceCtorEq] at bond
    · exact ⟨edge, by simpa only [ite_eq_right member] using bond, bottom, top⟩
  · refine ⟨edge, ?_, bottom, top⟩
    have absent : edge ∉ marks := by
      intro member
      rw [free edge member] at bond
      cases bond
    simpa only [ite_eq_right absent] using bond

/-- Mark selected free ends in an actual associated reduction. Every
segment/event map and the trajectory itself stay literal. -/
def markAssociated {data : MoleculeData} (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction (markedData data marks free) epsilon gamma tau where
  dimension_at_least_two := r.dimension_at_least_two
  lowestLayerPositive := r.lowestLayerPositive
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  moleculeWellFormed := markedData_wellFormed data marks free r.moleculeWellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv
      overlapEmbedding := r.events.overlapEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := fun {parent child} hp =>
    r.parent_time_order ((markedParent data marks free parent child).mp hp)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Restore the original decorations using their existing well-formedness
certificate. No trajectory-support or flow identity is a premise. -/
def unmarkAssociated {data : MoleculeData} (wellFormed : data.WellFormed)
    (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction (markedData data marks free) epsilon gamma tau) :
    AssociatedTopologicalReduction data epsilon gamma tau where
  dimension_at_least_two := r.dimension_at_least_two
  lowestLayerPositive := r.lowestLayerPositive
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  moleculeWellFormed := wellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv
      overlapEmbedding := r.events.overlapEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := fun {parent child} hp =>
    r.parent_time_order ((markedParent data marks free parent child).mpr hp)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Free end decorations in the completed positive-band geometry without
altering its band, event times or the authorized partial first layer. -/
def freeCompleted {data : MoleculeData} {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    CompletedPrescribedTopologicalReduction data.definition73FreeEndRetag
      epsilon gamma tau terminal where
  dimension_at_least_two := r.dimension_at_least_two
  firstLayer_eq_one := r.firstLayer_eq_one
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  terminal_in_band := r.terminal_in_band
  moleculeWellFormed := r.moleculeWellFormed.definition73FreeEndRetag
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv
      overlapEmbedding := r.events.overlapEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := fun {parent child} hp =>
    r.parent_time_order ((data.incidence.definition73FreeEndRetag_parent_iff parent child).mp hp)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Marking free ends also preserves the complete positive-band geometry.
This is used to restore inherited fixed ends in a relative prefix witness. -/
def markCompleted {data : MoleculeData} (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    CompletedPrescribedTopologicalReduction (markedData data marks free)
      epsilon gamma tau terminal where
  dimension_at_least_two := r.dimension_at_least_two
  firstLayer_eq_one := r.firstLayer_eq_one
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  terminal_in_band := r.terminal_in_band
  moleculeWellFormed := markedData_wellFormed data marks free r.moleculeWellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv
      overlapEmbedding := r.events.overlapEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := fun {parent child} hp =>
    r.parent_time_order ((markedParent data marks free parent child).mp hp)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Marking keeps the induced physical owner of every original line. The
proof uses a common actual edge, so no choice of bottom-end proofs matters. -/
theorem markAssociated_lineParticleEquiv {data : MoleculeData}
    (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    (markAssociated marks free r).lineParticleEquiv = r.lineParticleEquiv := by
  apply Equiv.ext
  intro line
  let edge := (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have owner : data.incidence.lineOfEdge edge = line :=
    r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  exact (congrArg (markAssociated marks free r).lineParticle owner).symm.trans
    (((markAssociated marks free r).segmentPiece_particle_eq_lineParticle edge).symm.trans
      ((r.segmentPiece_particle_eq_lineParticle edge).trans (congrArg r.lineParticle owner)))

/-- The literal named reduction support of equation (3.8) is unchanged on
any fixed trajectory, including exceptional inputs and empty lines. -/
theorem namedAssociated_iff_marked {data : MoleculeData} (wellFormed : data.WellFormed)
    (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence) :
    (∃ r : AssociatedTopologicalReduction (markedData data marks free) epsilon gamma tau,
      r.lineParticleEquiv = labels) ↔
    (∃ r : AssociatedTopologicalReduction data epsilon gamma tau,
      r.lineParticleEquiv = labels) := by
  constructor
  · rintro ⟨r, named⟩
    let original := unmarkAssociated wellFormed marks free r
    refine ⟨original, ?_⟩
    have same := markAssociated_lineParticleEquiv marks free original
    have back : markAssociated marks free original = r := by
      cases r
      rfl
    rw [back] at same
    exact same.symm.trans named
  · rintro ⟨r, named⟩
    exact ⟨markAssociated marks free r, (markAssociated_lineParticleEquiv marks free r).trans named⟩

/-- Restore every original end decoration after a free retag. The
original molecule's well-formedness is the only additional certificate. -/
def unfreeAssociated {data : MoleculeData} (wellFormed : data.WellFormed)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data.definition73FreeEndRetag epsilon gamma tau) :
    AssociatedTopologicalReduction data epsilon gamma tau where
  dimension_at_least_two := r.dimension_at_least_two
  lowestLayerPositive := r.lowestLayerPositive
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  moleculeWellFormed := wellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events :=
    { eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv
      overlapEmbedding := r.events.overlapEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := fun {parent child} hp =>
    r.parent_time_order ((data.incidence.definition73FreeEndRetag_parent_iff parent child).mpr hp)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Free retagging retains the actual named physical line map. -/
theorem freeAssociated_lineParticleEquiv {data : MoleculeData}
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    r.definition73FreeEndRetag.lineParticleEquiv = r.lineParticleEquiv := by
  apply Equiv.ext
  intro line
  let edge := (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have owner : data.incidence.lineOfEdge edge = line :=
    r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  exact (congrArg r.definition73FreeEndRetag.lineParticle owner).symm.trans
    ((r.definition73FreeEndRetag.segmentPiece_particle_eq_lineParticle edge).symm.trans
      ((r.segmentPiece_particle_eq_lineParticle edge).trans (congrArg r.lineParticle owner)))

/-- On a fixed trajectory, the original named (3.8) predicate is exactly
the named predicate for the full retag. This does not identify classes. -/
theorem namedAssociated_iff_freeEndRetag {data : MoleculeData} (wellFormed : data.WellFormed)
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence) :
    (∃ r : AssociatedTopologicalReduction data.definition73FreeEndRetag epsilon gamma tau,
      r.lineParticleEquiv = labels) ↔
    (∃ r : AssociatedTopologicalReduction data epsilon gamma tau,
      r.lineParticleEquiv = labels) := by
  constructor
  · rintro ⟨r, named⟩
    let original := unfreeAssociated wellFormed r
    refine ⟨original, ?_⟩
    have same := freeAssociated_lineParticleEquiv original
    have back : original.definition73FreeEndRetag = r := by
      cases r
      rfl
    rw [back] at same
    exact same.symm.trans named
  · rintro ⟨r, named⟩
    exact ⟨r.definition73FreeEndRetag, (freeAssociated_lineParticleEquiv r).trans named⟩

end
end Boltzmann.Molecule.EndpointDecorationReduction
