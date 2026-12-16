module

public import Boltzmann.Molecule.Definition73OneCollisionFullReduction
public import Boltzmann.Molecule.Definition73OneCollisionVirtualPhases
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Actual edge-phase readers of the one-collision reductions

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, equation (3.10),
Remark 3.24 and Definition 7.3, printed pages 27--28, 33 and 64--67.
The already constructed fixed-bottom reduction assigns its actual maximal
ov-segments to the actual incoming and outgoing trajectory pieces. The
inverse law of the C-skeleton edge equivalence removes the internally
chosen representative of each singleton segment. The resulting readers
use the original edge identities: quotient by two is the physical particle
and even/odd parity is the incoming/outgoing side.

The full-end retag retains these same represented pieces, so it has the
same local-clock readers. Its absolute-clock reader is explicitly inverse
free transport by `(layer - 1) * tau`; it is not identified with the local
reader. No supplied phase alignment, initial-label correspondence,
prescribed governing flow, operator equality or physical-indicator
equivalence is used or claimed. The initial and terminal event germs are
retained by the existing reductions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Boltzmann.HardSphere.SingleCollisionFixedEnd
open scoped NNReal

noncomputable section

variable {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
  (hstrict : (time : ℝ) ∈ definition73IncomingTimes
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
  (hradius : ‖incoming.1.1 - incoming.2.1 +
    (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
  (hd : 2 ≤ d) (layer : ℕ) (hlayer : 1 ≤ layer)
  (tau : ℝ≥0) (htau : 0 < tau) (htime : time ≤ tau)

/-- The fixed-bottom reduction's canonical edge phase is the literal input
or ordered C serial output, with its actual edge-index particle and side. -/
theorem definition73OneCollisionFixedBottomReduction_localClockEdgePhase
    (edge : (singleCollisionFixedBottomMolecule layer).data.incidence.Edge) :
    (definition73OneCollisionFixedBottomReduction hepsilon incoming time hstrict hradius
      hd layer hlayer tau htau htime).localClockEdgePhase edge =
      if edge.val.val % 2 = 0 then
        if edge.val.val / 2 = 0 then incoming.1 else incoming.2
      else if edge.val.val / 2 = 0 then
        (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).1
      else (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).2 := by
  let hC : (singleCollisionFixedBottomMolecule layer).data.incidence.IsCMolecule := by
    intro atom
    rfl
  let particle : (singleCollisionFixedBottomMolecule layer).data.incidence.Edge → Fin 2 :=
    fun current ↦ ⟨current.val.val / 2, by
      have h := current.val.isLt
      change current.val.val < 4 at h
      omega⟩
  have hwithin : time ≤
      associatedTransportTime (singleCollisionFixedBottomMolecule layer).data tau := by
    change time ≤ ((layer - layer + 1 : ℕ) : ℝ≥0) * tau
    simpa only [Nat.sub_self, zero_add, Nat.cast_one, one_mul] using htime
  have hrepresentative : hC.cSkeletonEdgeEquivEdge
      ((singleCollisionFixedBottomMolecule layer).data.incidence.maximalOvSegmentOf edge) =
        edge :=
    hC.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  change
    (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      (associatedTransportTime (singleCollisionFixedBottomMolecule layer).data tau) hwithin
      (particle (hC.cSkeletonEdgeEquivEdge
        ((singleCollisionFixedBottomMolecule layer).data.incidence.maximalOvSegmentOf edge)))
      (if (hC.cSkeletonEdgeEquivEdge
          ((singleCollisionFixedBottomMolecule layer).data.incidence.maximalOvSegmentOf edge)).val.val
          % 2 = 0 then .bottom else .top)).1.virtualPhase = _
  rw [hrepresentative, definition73OneCollisionMaximalPiece_virtualPhase]
  by_cases heven : edge.val.val % 2 = 0
  · simp [heven, particle, Fin.ext_iff]
  · simp [heven, particle, Fin.ext_iff]

/-- The new full reduction retains the same actual represented pieces and
the same literal local-clock edge readers after freeing the end marks. -/
theorem definition73OneCollisionFullReduction_localClockEdgePhase
    (edge : (definition73OneCollisionFullMoleculeData layer).incidence.Edge) :
    (definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
      hd layer hlayer tau htau htime).localClockEdgePhase edge =
      if edge.val.val % 2 = 0 then
        if edge.val.val / 2 = 0 then incoming.1 else incoming.2
      else if edge.val.val / 2 = 0 then
        (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).1
      else (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).2 := by
  change (definition73OneCollisionFixedBottomReduction hepsilon incoming time hstrict hradius
    hd layer hlayer tau htau htime).localClockEdgePhase edge = _
  exact definition73OneCollisionFixedBottomReduction_localClockEdgePhase
    hepsilon incoming time hstrict hradius hd layer hlayer tau htau htime edge

/-- Absolute paper-time zero is obtained by the literal inverse clock
transport of the explicit local edge phase, at any positive physical layer. -/
theorem definition73OneCollisionFullReduction_absoluteClockEdgePhase
    (edge : (definition73OneCollisionFullMoleculeData layer).incidence.Edge) :
    (definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
      hd layer hlayer tau htau htime).absoluteClockEdgePhase edge =
      Kinetic.freeTransport (-(((layer : ℝ) - 1) * (tau : ℝ)))
        (if edge.val.val % 2 = 0 then
          if edge.val.val / 2 = 0 then incoming.1 else incoming.2
        else if edge.val.val / 2 = 0 then
          (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).1
        else (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).2) := by
  change Kinetic.freeTransport (-(((layer : ℝ) - 1) * (tau : ℝ)))
    ((definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
      hd layer hlayer tau htau htime).localClockEdgePhase edge) = _
  rw [definition73OneCollisionFullReduction_localClockEdgePhase]

end

end Boltzmann.Molecule
