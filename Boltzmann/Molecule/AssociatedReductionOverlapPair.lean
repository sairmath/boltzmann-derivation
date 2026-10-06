module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# The actual ordered overlap pair of an associated O-site

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and the original
O-atom branch order used in Definition 7.3.

The actual bottom ports at an O-atom select two represented maximal
trajectory pieces. Their physical particles are distinct: otherwise their
common incoming overlap germs and maximality identify the pieces, hence
their molecular ov-segments and line owners, contradicting actual bottom
line distinctness. No normalized particle labeling is assumed.

Both represented particles belong to the same unordered overlap pair
stored by the reduction's actual overlap embedding. Membership and the
derived distinctness determine the order up to exchange. The genuine
`OverlapAtPair.swap` theorem then gives an actual overlap in the literal
first/second presentation order, reversing the normal only in the swapped
case. Collision-pair uniqueness is not used for an overlap.

The event remains on the associated LOCAL clock and every represented
piece retains its complete carrier. The conclusions require only the
actual reduction, actual branch presentation, and original O-kind. No
strict incoming sign, global admissibility, phase-alignment, label-matching,
regular-contact kernel, or physical-indicator claim is introduced.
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

private theorem overlap_bottom_touch_of_bottomPort
    {atom : data.incidence.Atom} (hO : data.incidence.atomKind atom = .O)
    {port : data.incidence.Port} (hport : port ∈ data.incidence.bottomPortsAt atom) :
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))).1.TouchesOverlapOnSide
        .bottom (r.events.overlapEmbedding ⟨atom, hO⟩) :=
  r.overlap_incidence ⟨atom, hO⟩
    (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port)) .bottom
    ⟨data.incidence.portEdge port,
      data.incidence.mem_maximalOvSegmentOf (data.incidence.portEdge port),
      RawIncidence.edgeAtAtomOnBottom_portEdge hport⟩

/-- The two represented incoming physical particles at an actual O-site
are distinct, by actual bottom germs and maximal-piece uniqueness rather
than an assumed particle-label realization of molecular lines. -/
theorem incomingPieceParticles_ne_of_overlap
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hO : data.incidence.atomKind atom = .O) :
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
  have hfirst := r.overlap_bottom_touch_of_bottomPort hO presentation.bottomFirst_mem
  have hsecond := r.overlap_bottom_touch_of_bottomPort hO presentation.bottomSecond_mem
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

/-- The actual embedded overlap has an ordered witness on precisely the
two incoming physical particles of the presentation. The normal comes
from the actual unordered-pair witness, with its genuine swapped sign
when necessary. No strictness or phase equation is assumed. -/
theorem exists_overlapAtPair_incomingPieceParticles
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hO : data.incidence.atomKind atom = .O) :
    ∃ omega : Velocity d,
      OverlapAtPair epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomFirst))).1.particle
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomSecond))).1.particle omega := by
  have hfirst := r.overlap_bottom_touch_of_bottomPort hO presentation.bottomFirst_mem
  have hsecond := r.overlap_bottom_touch_of_bottomPort hO presentation.bottomSecond_mem
  have hparticles := r.incomingPieceParticles_ne_of_overlap presentation hO
  obtain ⟨first, second, omega, hpair, hoverlap⟩ :=
    (r.events.overlapEmbedding ⟨atom, hO⟩).overlapAtUnorderedPair
  have hmemFirst := hfirst.2
  have hmemSecond := hsecond.2
  rw [hpair, Sym2.mem_iff] at hmemFirst hmemSecond
  rw [← r.events.overlap_time ⟨atom, hO⟩] at hoverlap
  rcases hmemFirst with hfirstFirst | hfirstSecond <;>
    rcases hmemSecond with hsecondFirst | hsecondSecond
  · exact (hparticles (hfirstFirst.trans hsecondFirst.symm)).elim
  · refine ⟨omega, ?_⟩
    simpa only [hfirstFirst, hsecondSecond] using hoverlap
  · refine ⟨-omega, ?_⟩
    simpa only [hfirstSecond, hsecondFirst] using hoverlap.swap
  · exact (hparticles (hfirstSecond.trans hsecondSecond.symm)).elim

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
