module

public import Boltzmann.HardSphere.ExtendedReductionEventCompleteness
public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# The actual E-collision pair is the original atom's represented pair

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
At an actual original atom time, the existing E-rule turns ANY supplied
physical pre-collision into a genuine collision. The actual reduction's
two represented incoming pieces supply a second collision at that SAME
time. The proved exactly-two-discontinuous-particles law identifies the
two ordered pairs up to swap.

The first theorem keeps the original arbitrary physical particle count.
The normalized readers use only the actual reduction-induced line/particle
equivalence and the proved represented-piece owner law. No arbitrary label
alignment, pair identification, phase identity, strict incoming sign, or
normal equality is assumed. The original non-strict physical pre-collision
premise and both actual bottom-port identities are retained throughout.

This rules out a different pre-collisional pair at an actual E-event. It
does not identify an outgoing frontier with the incoming event value,
construct or compare E/O dynamics, prove separation, or establish a
converse governed-word realization or measurable branch partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Every physical pre-collisional pair at the original atom's time equals
its ACTUAL represented incoming-piece pair up to swap. The physical count
is arbitrary and no independent line-label bijection is supplied. -/
theorem associatedReduction_precollisional_pair_eq_or_swap_incomingPieceParticles
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    {first second : Fin N} {normal : Velocity d}
    (contact : PrecollisionalAt epsilon certificate.trajectory
      (r.events.eventTime atom) first second normal) :
    let firstParticle := (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1.particle
    let secondParticle := (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1.particle
    (first = firstParticle ∧ second = secondParticle) ∨
      (first = secondParticle ∧ second = firstParticle) := by
  obtain ⟨_physicalNormal, physicalCollision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional
      (r.events.eventTime atom) contact.1).mpr ⟨normal, contact⟩
  obtain ⟨_representedNormal, representedCollision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation
      (certificate.associatedReduction_isCMolecule r atom)
  exact physicalCollision.eq_or_swap representedCollision

/-- With the original normalized carrier, those same represented particles
are exactly the ACTUAL reduction's labels of the two original bottom lines.
The two owner identities are derived, not passed as pair-alignment premises. -/
theorem associatedReduction_precollisional_pair_eq_or_swap_lineLabels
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
    (first = firstLabel ∧ second = secondLabel) ∨
      (first = secondLabel ∧ second = firstLabel) := by
  have firstOwner : (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1.particle =
      r.lineParticleEquiv
        (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)) :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomFirst)
  have secondOwner : (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1.particle =
      r.lineParticleEquiv
        (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)) :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomSecond)
  rcases certificate.associatedReduction_precollisional_pair_eq_or_swap_incomingPieceParticles
      r presentation contact with same | swapped
  · exact Or.inl ⟨same.1.trans firstOwner, same.2.trans secondOwner⟩
  · exact Or.inr ⟨swapped.1.trans secondOwner, swapped.2.trans firstOwner⟩

/-- Pulling the physical pair equality back through that SAME actual label
equivalence identifies the original molecular lines themselves, up to swap. -/
theorem associatedReduction_precollisional_lines_eq_or_swap
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    {first second : data.incidence.Line} {normal : Velocity d}
    (contact : PrecollisionalAt epsilon certificate.trajectory (r.events.eventTime atom)
      (r.lineParticleEquiv first) (r.lineParticleEquiv second) normal) :
    let firstLine := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
    let secondLine := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
    (first = firstLine ∧ second = secondLine) ∨
      (first = secondLine ∧ second = firstLine) := by
  rcases certificate.associatedReduction_precollisional_pair_eq_or_swap_lineLabels
      r presentation contact with same | swapped
  · exact Or.inl ⟨r.lineParticleEquiv.injective same.1,
      r.lineParticleEquiv.injective same.2⟩
  · exact Or.inr ⟨r.lineParticleEquiv.injective swapped.1,
      r.lineParticleEquiv.injective swapped.2⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
