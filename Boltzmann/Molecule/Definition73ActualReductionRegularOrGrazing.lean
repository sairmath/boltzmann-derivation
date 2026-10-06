module

public import Boltzmann.Molecule.AssociatedReductionResidualContact

/-!
# Every actual reduction atom is regular or is a literal grazing overlap

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 7.3 and Remark 7.4(1), printed pages 27--28 and 64--67.
An actual associated reduction supplies the original ordered incoming
phases, its absolute real atom time, the radius equation, the nonpositive
incoming coefficient, and the original C/O serial-output equality.

Actual C-events are strictly incoming by their genuine velocity jump.
For an O-event, either the same strict inequality holds or the nonpositive
coefficient is zero. Positive diameter, supplied by the reduction itself,
identifies this latter case with zero radial inner product at the ACTUAL
absolute event time. The right-hand branch retains the original O kind.

The phase clock is inverse free transport by the actual origin and the
event clock is translated forward by that same origin. No physical normal,
particle or phase alignment, nongrazing, whole domain D, time injectivity,
global admissibility, extra dimension or diameter hypothesis is supplied.
This is pointwise geometry, not a grazing-nullity or prescribed-flow claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Boltzmann.HardSphere
open scoped InnerProductSpace NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- Every original atom of an actual associated reduction is regular, or
is an O-atom with literal radius contact and zero radial inner product at
its own original absolute time. No non-grazing premise is imposed. -/
theorem absoluteClock_regularContact_or_grazing
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    let incoming := presentation.incomingPhasePair r.absoluteClockEdgePhase
    let time := r.absoluteClockAtomTimes atom
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
        presentation.definition73RegularContactStateSet epsilon ∨
      (data.incidence.atomKind atom = .O ∧
        ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        ⟪incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2),
          incoming.1.2 - incoming.2.2⟫_ℝ = 0) := by
  let incoming := presentation.incomingPhasePair r.absoluteClockEdgePhase
  let time := r.absoluteClockAtomTimes atom
  have contact := r.absoluteClock_separationNorm_and_incomingCoefficient presentation
  have radius :
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon :=
    contact.1
  have serial := r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
  have kinds : data.incidence.atomKind atom = .C ∨ data.incidence.atomKind atom = .O := by
    cases data.incidence.atomKind atom <;> simp
  rcases kinds with kind | kind
  · exact Or.inl ⟨r.absoluteClock_incomingTime_of_C presentation kind, radius, serial⟩
  · by_cases strict : time ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)
    · exact Or.inl ⟨strict, radius, serial⟩
    · refine Or.inr ⟨kind, radius, ?_⟩
      have scaledNonpos : epsilon⁻¹ *
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ ≤ 0 := by
        simpa only [collisionCoefficient, definition73ContactNormal, inner_smul_right]
          using contact.2
      have radialNonpos :
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ ≤ 0 :=
        nonpos_of_mul_nonpos_right scaledNonpos (inv_pos.mpr r.epsilon_pos)
      change ¬ ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ < 0 at strict
      rw [real_inner_comm]
      exact le_antisymm radialNonpos (le_of_not_gt strict)

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
