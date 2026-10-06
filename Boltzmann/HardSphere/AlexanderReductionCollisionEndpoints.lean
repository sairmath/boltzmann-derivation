module

public import Boltzmann.HardSphere.AlexanderReductionLineParticles
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Physical endpoints of a represented collision

Two distinct lines incident to the same collision from the same temporal
side represent distinct physical particles. Otherwise same-particle maximal
piece uniqueness identifies their actual pieces, and the genuine segment
equivalence identifies their segments, contradicting their line owners.

The two bottom ports therefore give exactly the physical unordered collision
pair. This is pointwise endpoint commutation, not an assumption of global
line-particle injectivity. Both collision orientations and normals are
retained, as is the existing incoming-value convention at time zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ : ℝ≥0}

/-- A raw side incidence gives the same side approach for its actual maximal
trajectory piece, with physical collision participation. -/
theorem edgePiece_touchesCollisionOnSide
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom) {side : Side} {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide atom.1 side edge) :
    (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.TouchesCollisionOnSide
      side (reduction.events.collisionEquiv atom) :=
  reduction.collision_incidence atom _ side
    ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, incident⟩

/-- Distinct incident line owners on one temporal side cannot represent one
physical particle; this uses maximal-piece equality, not a cardinality bound. -/
theorem lineParticle_ne_of_collision_same_side
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom) {side : Side}
    {first second : data.incidence.Edge}
    (firstIncident : data.incidence.EdgeAtAtomOnSide atom.1 side first)
    (secondIncident : data.incidence.EdgeAtAtomOnSide atom.1 side second)
    (different : data.incidence.lineOfEdge first ≠ data.incidence.lineOfEdge second) :
    reduction.lineParticle (data.incidence.lineOfEdge first) ≠
      reduction.lineParticle (data.incidence.lineOfEdge second) := by
  intro sameParticle
  rw [reduction.lineParticle_lineOfEdge, reduction.lineParticle_lineOfEdge] at sameParticle
  have firstTouches := reduction.edgePiece_touchesCollisionOnSide atom firstIncident
  have secondTouches := reduction.edgePiece_touchesCollisionOnSide atom secondIncident
  have piecesEqual :
      reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first) =
        reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second) := by
    cases side with
    | bottom =>
        exact maximalTrajectoryLinearPiece_eq_of_approaches_bottom _ _
          sameParticle firstTouches.1 secondTouches.1
    | top =>
        exact maximalTrajectoryLinearPiece_eq_of_approaches_top _ _
          sameParticle firstTouches.1 secondTouches.1
  have segmentsEqual := reduction.segmentPieceEquiv.injective piecesEqual
  have secondMember : second ∈ data.incidence.maximalOvSegmentEdges first := by
    change second ∈ (data.incidence.maximalOvSegmentOf first).1
    rw [segmentsEqual]
    exact data.incidence.mem_maximalOvSegmentOf second
  exact different (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((data.incidence.mem_maximalOvSegmentEdges first second).mp secondMember))

/-- Any exhaustive presentation of the two bottom ports gives distinct
physical particle labels. -/
theorem bottomPortPair_lineParticle_ne
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom)
    (pair : data.incidence.BottomPortPair atom.1) :
    reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) ≠
      reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) :=
  reduction.lineParticle_ne_of_collision_same_side atom
    ⟨pair.first, pair.first_mem, rfl⟩ ⟨pair.second, pair.second_mem, rfl⟩
    (pair.lineOfPortEdge_ne reduction.moleculeWellFormed.linePathWellFormed)

/-- The two bottom-port particles are the actual colliding pair, in either
order, for any genuine oriented collision witness. -/
theorem bottomPortPair_lineParticle_eq_or_swap
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom)
    (pair : data.incidence.BottomPortPair atom.1)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ (reduction.events.collisionEquiv atom).time i j ω) :
    (reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) = i ∧
      reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) = j) ∨
    (reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) = j ∧
      reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) = i) := by
  have participates : ∀ port ∈ data.incidence.bottomPortsAt atom.1,
      reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge port)) = i ∨
        reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge port)) = j := by
    intro port member
    have touches := reduction.edgePiece_touchesCollisionOnSide atom
      (show data.incidence.EdgeAtAtomOnSide atom.1 .bottom (data.incidence.portEdge port) from
        ⟨port, member, rfl⟩)
    obtain ⟨other, normal, physical⟩ := touches.2
    rw [reduction.lineParticle_lineOfEdge]
    rcases physical.eq_or_swap collision with same | swapped
    · exact Or.inl same.1
    · exact Or.inr swapped.1
  have distinct := reduction.bottomPortPair_lineParticle_ne atom pair
  rcases participates pair.first pair.first_mem with first | first <;>
    rcases participates pair.second pair.second_mem with second | second
  · exact False.elim (distinct (first.trans second.symm))
  · exact Or.inl ⟨first, second⟩
  · exact Or.inr ⟨first, second⟩
  · exact False.elim (distinct (first.trans second.symm))

/-- Mapping the literal line-graph endpoints through physical particle
ownership gives exactly the actual collision's unordered particle pair. -/
theorem lineEndpoints_map_lineParticle
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ (reduction.events.collisionEquiv atom).time i j ω) :
    Sym2.map reduction.lineParticle
      (data.incidence.lineEndpoints reduction.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1) =
        s(i, j) := by
  let pair := data.incidence.bottomPortPair
    reduction.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1
  change s(reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)),
    reduction.lineParticle (data.incidence.lineOfEdge (data.incidence.portEdge pair.second))) = s(i, j)
  exact Sym2.eq_iff.mpr (reduction.bottomPortPair_lineParticle_eq_or_swap atom pair collision)

end Boltzmann.Molecule.TopologicalReduction
