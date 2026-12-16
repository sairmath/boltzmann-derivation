module

public import Boltzmann.Molecule.Definition73AssembledDiscontinuityTimes
public import Boltzmann.Molecule.Definition73AssembledTrajectoryEventReaders
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Genuine C-collisions of the actual all-line trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7(2), Definition 3.8,
equations (1.2)--(1.3), and equation (7.15), printed pages 4, 27--28 and
66--67. The original regular C-contact equations and exact assembled
event readers imply the physical contact, both velocity jumps, and the
joint collision-law right limit at the literal nonnegative event time.

Injectivity of the original real atom-time map is an EXPLICIT temporary
separation hypothesis. It is not inferred from the associated domain's
partial parent order. It excludes another recorded event at the same time;
actual line incidence and bottom-port exhaustivity then prove continuity
of every other particle. No jump, phase alignment, bystander continuity,
absence of incidental contact, overlap restriction, or collision conclusion
is supplied. Only this atom is assumed regular and C. The event may be
zero. No same-component tie-nullity, full admissibility, prescribed-flow
indicator, topological reduction, or Proposition 7.5 equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- At an injectively timed atom, every particle other than its actual two
bottom-port labels is velocity-continuous. This is derived from the chosen
walk's original incidences and needs no regular-contact or atom-kind law. -/
theorem velocityContinuousAt_definition73AssembledTrajectory_of_ne_presentation_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (hinjective : Function.Injective times)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hzero : 0 ≤ times atom) (particle : Fin M.lineCount)
    (hfirst : particle ≠ labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
    (hsecond : particle ≠ labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))) :
    VelocityContinuousAt (hpath.definition73AssembledTrajectory labels phases times)
      particle ⟨times atom, hzero⟩ := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change ContinuousAt (fun query : ℝ≥0 ↦
    (hpath.definition73AssembledTrajectory labels phases times query (labels line)).2)
    (⟨times atom, hzero⟩ : ℝ≥0)
  simp_rw [hpath.definition73AssembledTrajectory_line]
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left hempty]
    exact continuousAt_const
  · let chosen := hpath.definition73CertifiedLineTraversal line hempty
    have haway : ∀ other ∈ chosen.2.1.atoms, times atom ≠ times other := by
      intro other member equal
      have same : atom = other := hinjective equal
      subst other
      rcases chosen.2.1.exists_transition_of_mem_atoms member with
        ⟨lower, upper, transition⟩
      have serial := chosen.2.1.serialAt_of_mem_transitions transition
      have owner : M.lineOfEdge lower = line :=
        chosen.2.1.lineOfEdge_eq_of_mem_edges
          (hpath.lineEnds.lineOfEdge_bottomEndOf line)
          (chosen.2.1.edges_mem_of_mem_transitions transition).1
      rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
        ⟨port, hatom, hside, hedge⟩
      have hport : port ∈ M.bottomPortsAt atom :=
        (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
      rcases presentation.bottom_exhaustive port hport with first | second
      · apply hfirst
        apply congrArg labels
        rw [← hedge, first] at owner
        exact owner.symm
      · apply hsecond
        apply congrArg labels
        rw [← hedge, second] at owner
        exact owner.symm
    simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact chosen.2.1.velocityContinuousAt_definition73PhasePath_nonnegative_of_notMem
      phases times ⟨times atom, hzero⟩ haway

/-- The actual assembled trajectory realizes a genuine ordered collision
at a regular C-atom. Injective event times are explicit; the whole original
partial-order time domain alone does not supply this separation condition. -/
theorem collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hC : M.atomKind atom = .C)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) :
    CollisionAtPair epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2)
      ⟨state.2 atom, hzero⟩
      (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
      (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)))
      (definition73ContactNormal epsilon
        (state.2 atom, presentation.incomingPhasePair state.1)) := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let time : ℝ≥0 := ⟨state.2 atom, hzero⟩
  let first := labels (M.lineOfEdge (M.portEdge presentation.bottomFirst))
  let second := labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))
  let incoming := presentation.incomingPhasePair state.1
  let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
  let omega := definition73ContactNormal epsilon ((time : ℝ), incoming)
  have hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := hregular.1
  have hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon := hregular.2.1
  have houtput : presentation.outgoingPhasePair state.1 = outgoing := by
    change presentation.outgoingPhasePair state.1 =
      definition73SerialOutput .C epsilon (state.2 atom, presentation.incomingPhasePair state.1)
    simpa only [hC] using hregular.2.2
  have hread := hpath.definition73AssembledTrajectory_presentation_event labels
    state.1 state.2 horder presentation hzero
  have hfirst : gamma time first = Kinetic.freeTransport (time : ℝ) incoming.1 :=
    congrArg Prod.fst hread.1
  have hsecond : gamma time second = Kinetic.freeTransport (time : ℝ) incoming.2 :=
    congrArg Prod.snd hread.1
  have houtgoing : Tendsto (fun query : ℝ≥0 ↦ (gamma query first, gamma query second))
      (𝓝[Ioi time] time)
      (𝓝 (Kinetic.freeTransport (time : ℝ) outgoing.1,
        Kinetic.freeTransport (time : ℝ) outgoing.2)) := by
    have actual := hread.2
    rw [houtput] at actual
    exact actual
  have hdistinct : first ≠ second :=
    hpath.definition73AssembledTrajectory_presentation_labels_ne labels presentation
  have hnormal : ‖omega‖ = 1 :=
    norm_definition73ContactNormal hepsilon ((time : ℝ), incoming) hradius
  have hnormal_ne : omega ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero, zero_ne_one] at hnormal
  have hcoefficient : collisionCoefficient incoming.1.2 incoming.2.2 omega < 0 := by
    change ⟪incoming.1.2 - incoming.2.2,
      epsilon⁻¹ • (incoming.1.1 - incoming.2.1 +
        (time : ℝ) • (incoming.1.2 - incoming.2.2))⟫_ℝ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hepsilon) hstrict
  have hcontact : PrecollisionalAtNormal epsilon (gamma time first)
      (gamma time second) omega := by
    rw [hfirst, hsecond]
    refine ⟨⟨?_, hnormal⟩, hcoefficient.le⟩
    change (incoming.1.1 + (time : ℝ) • incoming.1.2) -
        (incoming.2.1 + (time : ℝ) • incoming.2.2) = epsilon • omega
    dsimp only [omega, definition73ContactNormal]
    rw [smul_smul, mul_inv_cancel₀ hepsilon.ne', one_smul]
    module
  have hfirstRight : Tendsto (trajectoryVelocity gamma first) (𝓝[Ioi time] time)
      (𝓝 outgoing.1.2) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp houtgoing
  have hsecondRight : Tendsto (trajectoryVelocity gamma second) (𝓝[Ioi time] time)
      (𝓝 outgoing.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp houtgoing
  have hfirstJump : VelocityDiscontinuousAt gamma first time := by
    intro hcontinuous
    have equal := tendsto_nhds_unique hcontinuous.continuousWithinAt.tendsto hfirstRight
    change Boltzmann.velocity (gamma time first) = outgoing.1.2 at equal
    rw [hfirst] at equal
    change incoming.1.2 = postVelocity incoming.1.2 incoming.2.2 omega at equal
    have zero : collisionCoefficient incoming.1.2 incoming.2.2 omega • omega = 0 :=
      sub_eq_self.mp equal.symm
    simp only [smul_eq_zero, hcoefficient.ne, hnormal_ne, or_self] at zero
  have hsecondJump : VelocityDiscontinuousAt gamma second time := by
    intro hcontinuous
    have equal := tendsto_nhds_unique hcontinuous.continuousWithinAt.tendsto hsecondRight
    change Boltzmann.velocity (gamma time second) = outgoing.2.2 at equal
    rw [hsecond] at equal
    change incoming.2.2 = postPartnerVelocity incoming.1.2 incoming.2.2 omega at equal
    have zero : collisionCoefficient incoming.1.2 incoming.2.2 omega • omega = 0 := by
      have subtract := congrArg (fun velocity : Velocity d ↦ velocity - incoming.2.2) equal.symm
      simpa only [postPartnerVelocity, add_sub_cancel_left, sub_self] using subtract
    simp only [smul_eq_zero, hcoefficient.ne, hnormal_ne, or_self] at zero
  have hgeometry := definition73SerialOutput_collision_geometry
    epsilon ((time : ℝ), incoming)
  have hphysicalOutput :
      (Kinetic.freeTransport (time : ℝ) outgoing.1,
        Kinetic.freeTransport (time : ℝ) outgoing.2) =
      phaseCollisionMap (gamma time first) (gamma time second) omega := by
    rw [hfirst, hsecond]
    exact Prod.ext hgeometry.1 hgeometry.2
  refine
    { precollisional := ⟨hdistinct, hcontact⟩
      discontinuities :=
        { distinct := hdistinct
          first := hfirstJump
          second := hsecondJump
          only := ?_ }
      outgoing := ?_ }
  · intro particle
    by_cases hfirstParticle : particle = first
    · subst particle
      exact iff_of_true hfirstJump (Or.inl rfl)
    by_cases hsecondParticle : particle = second
    · subst particle
      exact iff_of_true hsecondJump (Or.inr rfl)
    have hcontinuous :=
      hpath.velocityContinuousAt_definition73AssembledTrajectory_of_ne_presentation_of_injectiveTimes
        labels state.1 state.2 hinjective presentation hzero particle
        hfirstParticle hsecondParticle
    exact iff_of_false (fun jump ↦ jump hcontinuous)
      (not_or.mpr ⟨hfirstParticle, hsecondParticle⟩)
  · change HasOutgoingPhasePairAt gamma first second time
      (phaseCollisionMap (gamma time first) (gamma time second) omega)
    unfold HasOutgoingPhasePairAt
    rw [← hphysicalOutput]
    exact houtgoing

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
