module

public import Boltzmann.Molecule.Definition73AssembledCollision
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Exact particle incidence at an assembled C-collision

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
Remark 7.4(1), and equation (7.15), printed pages 26--28 and 64--67.
Actual participation in the assembled collision is equivalent to ownership
of an original edge incident on either specified side of the original atom.
The equivalence uses the genuine collision law, exact port exhaustivity,
and the original serial line ownership. Neither a particle alignment nor
an incidence correspondence is assumed.

Only the selected atom needs to be regular and C. Positive diameter,
nonnegative selected event time, strict parent order, and injective real
atom times remain explicit. Injectivity is not inferred from the whole
partial-order domain. The conclusion does not construct maximal pieces
or their temporal approach, and does not assert a topological reduction,
prescribed governing rule, physical indicator, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hinjective : Function.Injective state.2)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
variable (hC : M.atomKind atom = .C)
variable (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
variable (hzero : 0 ≤ state.2 atom)

include hepsilon hinjective horder hC hregular

/-- The physically colliding labels are exactly the two original bottom
port owners, derived from the actual collision rather than supplied. -/
theorem particleParticipates_definition73AssembledTrajectory_iff_labels
    (particle : Fin M.lineCount) :
    ParticleParticipatesInCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2)
        ⟨state.2 atom, hzero⟩ particle ↔
      particle = labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)) ∨
        particle = labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)) := by
  have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    labels hepsilon state hinjective horder presentation hC hregular hzero
  constructor
  · rintro ⟨other, normal, actual⟩
    exact (collision.discontinuities.only particle).mp actual.discontinuities.first
  · rintro (rfl | rfl)
    · exact ⟨_, _, collision⟩
    · exact ⟨_, _, collision.swap⟩

/-- For either temporal side, physical participation is exactly the
existence of an original incident edge with the given particle-line owner.
Top-side ownership is transported through literal serial port pairs. -/
theorem particleParticipates_definition73AssembledTrajectory_iff_incidence
    (line : M.Line) (side : Side) :
    ParticleParticipatesInCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2)
        ⟨state.2 atom, hzero⟩ (labels line) ↔
      ∃ edge : M.Edge, M.EdgeAtAtomOnSide atom side edge ∧ M.lineOfEdge edge = line := by
  rw [hpath.particleParticipates_definition73AssembledTrajectory_iff_labels
    labels hepsilon state hinjective horder presentation hC hregular hzero]
  constructor
  · intro equal
    rcases equal with first | second
    · have owner := (labels.injective first).symm
      cases side with
      | bottom =>
          exact ⟨M.portEdge presentation.bottomFirst,
            RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem, owner⟩
      | top =>
          refine ⟨M.portEdge presentation.topFirst, ?_,
            presentation.first_serial.2.2.symm.trans owner⟩
          rw [M.edgeAtAtomOnSide_iff]
          exact ⟨presentation.topFirst,
            ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).1,
            ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).2, rfl⟩
    · have owner := (labels.injective second).symm
      cases side with
      | bottom =>
          exact ⟨M.portEdge presentation.bottomSecond,
            RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem, owner⟩
      | top =>
          refine ⟨M.portEdge presentation.topSecond, ?_,
            presentation.second_serial.2.2.symm.trans owner⟩
          rw [M.edgeAtAtomOnSide_iff]
          exact ⟨presentation.topSecond,
            ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).1,
            ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).2, rfl⟩
  · rintro ⟨edge, incidence, owner⟩
    have bottom : ∃ lower : M.Edge,
        M.EdgeAtAtomOnSide atom .bottom lower ∧ M.lineOfEdge lower = line := by
      cases side with
      | bottom => exact ⟨edge, incidence, owner⟩
      | top =>
          obtain ⟨lower, serial⟩ := hpath.exists_serialAt_of_top_incidence incidence
          exact ⟨lower, serial.1, serial.2.2.trans owner⟩
    obtain ⟨lower, incidence, owner⟩ := bottom
    obtain ⟨port, hatom, hside, hedge⟩ :=
      (M.edgeAtAtomOnSide_iff atom .bottom lower).mp incidence
    have hport : port ∈ M.bottomPortsAt atom :=
      (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
    have portOwner : M.lineOfEdge (M.portEdge port) = line := by
      rw [hedge]
      exact owner
    rcases presentation.bottom_exhaustive port hport with first | second
    · left
      rw [first] at portOwner
      exact congrArg labels portOwner.symm
    · right
      rw [second] at portOwner
      exact congrArg labels portOwner.symm

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
