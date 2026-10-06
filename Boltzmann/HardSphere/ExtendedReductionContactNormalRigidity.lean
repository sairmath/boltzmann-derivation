module

public import Boltzmann.HardSphere.ExtendedReductionCollisionPairRigidity
public import Boltzmann.Molecule.AssociatedReductionContactConstraints

/-!
# The exact oriented normal at an actual E-event

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Definition 7.3, printed pages 27--28, 35 and 64--65.
The actual bottom-incidence readers identify the represented physical
incoming pair with the SAME absolute-clock phases and canonical normal.
This first identity is kind-neutral and retains an arbitrary physical
particle count.

At an actual E-event, the proved collision-pair rigidity then has an exact
oriented refinement: a supplied physical pre-collision has either the
original represented order and the canonical normal, or the swapped order
and its NEGATIVE. Positive diameter comes from the actual reduction and
makes the physical contact-vector equation injective in the normal.
No normal, particle-label, clock or phase alignment is assumed. The source's
non-strict pre-collisional sign is preserved. The normalized wrapper uses
only the actual reduction-induced labels, not an independently chosen map.

These are incoming event identities. They neither replace the event value
by an outgoing phase nor construct E-dynamics, establish separation, or
identify a complete governed collision-word branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The SAME canonical absolute-clock normal is a genuine physical normal
for the two represented incoming particles at every actual C/O atom. -/
theorem precollisionalAtNormal_incomingPieceParticles_canonicalNormal
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    PrecollisionalAtNormal epsilon
      (gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomFirst))).1.particle)
      (gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge presentation.bottomSecond))).1.particle)
      (definition73ContactNormal epsilon
        (r.absoluteClockAtomTimes atom, presentation.incomingPhasePair r.absoluteClockEdgePhase)) := by
  let normal := definition73ContactNormal epsilon
    (r.absoluteClockAtomTimes atom, presentation.incomingPhasePair r.absoluteClockEdgePhase)
  have firstReader := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem)
  have secondReader := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem)
  have actual : PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.bottomFirst)))
      (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))) normal :=
    r.precollisionalAtNormal_absoluteClock presentation
  exact (congrArg₂ (fun first second : PhasePoint d =>
    PrecollisionalAtNormal epsilon first second normal) firstReader secondReader).mpr actual

end

end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- An arbitrary physical pre-collision at this actual E-atom has the
represented ordered pair and canonical normal, or the swapped pair and
EXACTLY the negative canonical normal. Physical N remains arbitrary. -/
theorem associatedReduction_precollisional_pair_normal_eq_or_swap
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    {first second : Fin N} {normal : Velocity d}
    (contact : PrecollisionalAt epsilon certificate.trajectory
      (r.events.eventTime atom) first second normal) :
    let firstParticle := (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (data.incidence.portEdge presentation.bottomFirst))).1.particle
    let secondParticle := (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (data.incidence.portEdge presentation.bottomSecond))).1.particle
    let canonical := definition73ContactNormal epsilon
      (r.absoluteClockAtomTimes atom, presentation.incomingPhasePair r.absoluteClockEdgePhase)
    (first = firstParticle ∧ second = secondParticle ∧ normal = canonical) ∨
      (first = secondParticle ∧ second = firstParticle ∧ normal = -canonical) := by
  let firstParticle := (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
    (data.incidence.portEdge presentation.bottomFirst))).1.particle
  let secondParticle := (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
    (data.incidence.portEdge presentation.bottomSecond))).1.particle
  let canonical := definition73ContactNormal epsilon
    (r.absoluteClockAtomTimes atom, presentation.incomingPhasePair r.absoluteClockEdgePhase)
  have canonicalContact : PrecollisionalAtNormal epsilon
      (certificate.trajectory (r.events.eventTime atom) firstParticle)
      (certificate.trajectory (r.events.eventTime atom) secondParticle) canonical :=
    r.precollisionalAtNormal_incomingPieceParticles_canonicalNormal presentation
  have pair : (first = firstParticle ∧ second = secondParticle) ∨
      (first = secondParticle ∧ second = firstParticle) :=
    certificate.associatedReduction_precollisional_pair_eq_or_swap_incomingPieceParticles
      r presentation contact
  change (first = firstParticle ∧ second = secondParticle ∧ normal = canonical) ∨
    (first = secondParticle ∧ second = firstParticle ∧ normal = -canonical)
  rcases pair with same | swapped
  · have supplied : PrecollisionalAtNormal epsilon
        (certificate.trajectory (r.events.eventTime atom) firstParticle)
        (certificate.trajectory (r.events.eventTime atom) secondParticle) normal := by
      simpa only [same.1, same.2] using contact.2
    have vectorEq : epsilon • normal = epsilon • canonical :=
      supplied.1.1.symm.trans canonicalContact.1.1
    have normalEq : normal = canonical := by
      have inverted := congrArg (fun vector : Velocity d => epsilon⁻¹ • vector) vectorEq
      simpa only [inv_smul_smul₀ r.epsilon_pos.ne'] using inverted
    exact Or.inl ⟨same.1, same.2, normalEq⟩
  · have supplied : PrecollisionalAtNormal epsilon
        (certificate.trajectory (r.events.eventTime atom) secondParticle)
        (certificate.trajectory (r.events.eventTime atom) firstParticle) normal := by
      simpa only [swapped.1, swapped.2] using contact.2
    have reversed : PrecollisionalAtNormal epsilon
        (certificate.trajectory (r.events.eventTime atom) secondParticle)
        (certificate.trajectory (r.events.eventTime atom) firstParticle) (-canonical) :=
      precollisionalAtNormal_swap_neg canonicalContact
    have vectorEq : epsilon • normal = epsilon • (-canonical) :=
      supplied.1.1.symm.trans reversed.1.1
    have normalEq : normal = -canonical := by
      have inverted := congrArg (fun vector : Velocity d => epsilon⁻¹ • vector) vectorEq
      simpa only [inv_smul_smul₀ r.epsilon_pos.ne'] using inverted
    exact Or.inr ⟨swapped.1, swapped.2, normalEq⟩

/-- The same oriented dichotomy in the ACTUAL reduction's normalized line
labels. No independently supplied labeling or normal comparison is used. -/
theorem associatedReduction_precollisional_labels_normal_eq_or_swap
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    {first second : Fin data.incidence.lineCount} {normal : Velocity d}
    (contact : PrecollisionalAt epsilon certificate.trajectory
      (r.events.eventTime atom) first second normal) :
    let firstLabel := r.lineParticleEquiv
      (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst))
    let secondLabel := r.lineParticleEquiv
      (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))
    let canonical := definition73ContactNormal epsilon
      (r.absoluteClockAtomTimes atom, presentation.incomingPhasePair r.absoluteClockEdgePhase)
    (first = firstLabel ∧ second = secondLabel ∧ normal = canonical) ∨
      (first = secondLabel ∧ second = firstLabel ∧ normal = -canonical) := by
  have firstOwner : (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (data.incidence.portEdge presentation.bottomFirst))).1.particle =
      r.lineParticleEquiv
        (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)) :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomFirst)
  have secondOwner : (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (data.incidence.portEdge presentation.bottomSecond))).1.particle =
      r.lineParticleEquiv
        (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)) :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomSecond)
  rcases certificate.associatedReduction_precollisional_pair_normal_eq_or_swap
      r presentation contact with same | swapped
  · exact Or.inl ⟨same.1.trans firstOwner, same.2.1.trans secondOwner, same.2.2⟩
  · exact Or.inr ⟨swapped.1.trans secondOwner, swapped.2.1.trans firstOwner, swapped.2.2⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
