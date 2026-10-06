module

public import Boltzmann.Molecule.AssociatedReductionVirtualPhases
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates
public import Boltzmann.Molecule.AssociatedReductionAdjacency

/-!
# The actual ordered collision pair of an associated C-site

An associated topological reduction does not assume a normalized physical
label for every molecular line. Nevertheless, the two actual pieces
represented by the bottom ports of one C-atom have distinct physical
particles. If their particles were equal, uniqueness of maximal pieces
approaching the same time from below would identify the pieces and then
their molecular ov-segments, contradicting the distinct bottom line owners.

Each actual bottom incidence supplies a participating collision. The exact
`CollisionAtPair.eq_or_swap` law, together with the derived distinctness,
then supplies a collision in the literal first/second presentation order.
The normal is witnessed by an actual collision, not postulated separately.
The two serial outgoing particle identities follow from the reduction's
same-line law on the actual serial passages.

All event times retain the associated LOCAL clock and all represented
pieces retain their full global time carriers. There is no global
admissibility, normalized-label alignment, phase-alignment premise,
prescribed-dynamics assertion, or physical-indicator factorization here.
This file does not assert strictness of the contact coefficient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

private theorem serialAt_of_definition73SerialPairAt
    {M : RawIncidence} {atom : M.Atom} {bottom top : M.Port}
    (hserial : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge hserial.1, ?_, hserial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨top, ((M.mem_topPortsAt atom top).mp hserial.2.1).1,
    ((M.mem_topPortsAt atom top).mp hserial.2.1).2, rfl⟩

/-- The two represented incoming physical particles at an actual C-site
are distinct. Maximal-piece uniqueness, not an assumed line labeling,
turns molecular bottom-line distinctness into physical distinctness. -/
theorem incomingPieceParticles_ne
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomFirst))).1.particle ≠
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomSecond))).1.particle := by
  let pair : data.incidence.BottomPortPair atom :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  have hline :
      data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst) ≠
        data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond) :=
    pair.lineOfPortEdge_ne r.moleculeWellFormed.linePathWellFormed
  have hfirst := r.serial_lower_approaches hC
    (serialAt_of_definition73SerialPairAt presentation.first_serial)
  have hsecond := r.serial_lower_approaches hC
    (serialAt_of_definition73SerialPairAt presentation.second_serial)
  intro hparticle
  have hpieces := maximalTrajectoryLinearPiece_eq_of_approaches_bottom
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst)))
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond)))
    hparticle hfirst.1 hsecond.1
  have hsegments := r.segmentPieceEquiv.injective hpieces
  have hclasses :
      data.incidence.maximalOvSegmentEdges (data.incidence.portEdge presentation.bottomFirst) =
        data.incidence.maximalOvSegmentEdges (data.incidence.portEdge presentation.bottomSecond) :=
    congrArg Subtype.val hsegments
  exact hline (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp hclasses))

/-- The actual event is a collision in the literal first/second incoming
piece order. Its normal is taken from a genuine incidence-supplied
collision witness, with no particle or phase alignment assumption. -/
theorem exists_collisionAtPair_incomingPieceParticles
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    ∃ omega : Velocity d,
      CollisionAtPair epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomFirst))).1.particle
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomSecond))).1.particle omega := by
  obtain ⟨firstPartner, firstNormal, firstCollision⟩ :=
    (r.serial_lower_approaches hC
      (serialAt_of_definition73SerialPairAt presentation.first_serial)).2
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ :=
    (r.serial_lower_approaches hC
      (serialAt_of_definition73SerialPairAt presentation.second_serial)).2
  rcases firstCollision.eq_or_swap secondCollision with hsame | hswap
  · exact (r.incomingPieceParticles_ne presentation hC hsame.1).elim
  · refine ⟨firstNormal, ?_⟩
    simpa only [hswap.2] using firstCollision

/-- The two serial top-piece particles equal their own incoming particles
in the actual presentation order. This is kind-neutral and follows from
the represented same-line law, not from any normalized particle labels. -/
theorem serialPieceParticles_eq
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomFirst))).1.particle =
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.topFirst))).1.particle ∧
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomSecond))).1.particle =
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.topSecond))).1.particle :=
  ⟨r.serial_pieces_same_particle
      (serialAt_of_definition73SerialPairAt presentation.first_serial),
    r.serial_pieces_same_particle
      (serialAt_of_definition73SerialPairAt presentation.second_serial)⟩

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
