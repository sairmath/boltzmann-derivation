module

public import Boltzmann.Molecule.Definition73FreeEndRetagMolecule
public import Boltzmann.Molecule.OneCollisionReductionFixedBottom

/-!
# A genuine full single-collision molecule and associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.2, 3.8 and 3.12,
printed pages 25--29, and the full-molecule setting of Proposition 7.5,
printed pages 65--67. Free-end retagging creates a NEW full molecule on
the original identities. The actual associated reduction is transported
using its literal unchanged segment, event, particle and layer carriers,
with well-formedness and parent-step preservation proved by the retagging
construction. No segment or event correspondence is supplied as a premise.

Applied to the existing fixed-bottom one-C example, this constructs a full
single-C source and a genuine associated reduction of the explicitly
constructed admissible two-particle trajectory, including initial and
terminal collision germs. The old fixed-end molecule is left unchanged.
This is not an incidence isomorphism preserving end status, nor equality
between the fixed-end and full associated operators: their star-edge
integration carriers are different. No prescribed governing flow, matching
initial label theorem, physical-indicator equivalence or Proposition 7.5
is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Boltzmann.HardSphere.SingleCollisionFixedEnd
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- Retag the ends of an actual reduction, retaining the same trajectory,
actual complete segment/event maps, particle ownership and layer times. -/
def definition73FreeEndRetag
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction data.definition73FreeEndRetag epsilon gamma tau where
  dimension_at_least_two := r.dimension_at_least_two
  lowestLayerPositive := r.lowestLayerPositive
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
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
  parent_time_order := fun {parent child} hparent ↦
    r.parent_time_order
      ((data.incidence.definition73FreeEndRetag_parent_iff parent child).mp hparent)
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

end AssociatedTopologicalReduction

/-- A new full single-C molecule, constructed from the original fixed-end
example by the explicit end and initial-link transport. -/
def definition73OneCollisionFullMoleculeData (layer : ℕ) : MoleculeData :=
  (singleCollisionFixedBottomMolecule layer).data.definition73FreeEndRetag

/-- The new single-C object is full and satisfies the complete original
molecular well-formedness predicate; its atom kind is still C. -/
theorem definition73OneCollisionFullMoleculeData_spec (layer : ℕ) :
    (definition73OneCollisionFullMoleculeData layer).IsFull ∧
      (definition73OneCollisionFullMoleculeData layer).WellFormed ∧
      (definition73OneCollisionFullMoleculeData layer).IsCMolecule := by
  refine ⟨(singleCollisionFixedBottomMolecule layer).data.definition73FreeEndRetag_isFull,
    (singleCollisionFixedBottomMolecule layer).wellFormed.definition73FreeEndRetag, ?_⟩
  intro atom
  rfl

/-- An actual full-molecule reduction of the genuine one-collision path.
The only contact premises are its positive diameter, strict incoming sign
and exact radius equation. Endpoints and the absolute layer are retained. -/
def definition73OneCollisionFullReduction
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (hd : 2 ≤ d) (layer : ℕ) (hlayer : 1 ≤ layer)
    (tau : ℝ≥0) (htau : 0 < tau) (htime : time ≤ tau) :
    AssociatedTopologicalReduction (definition73OneCollisionFullMoleculeData layer) epsilon
      (definition73OneCollisionTrajectory epsilon incoming time) tau :=
  (definition73OneCollisionFixedBottomReduction hepsilon incoming time hstrict hradius
    hd layer hlayer tau htau htime).definition73FreeEndRetag

end

end Boltzmann.Molecule
