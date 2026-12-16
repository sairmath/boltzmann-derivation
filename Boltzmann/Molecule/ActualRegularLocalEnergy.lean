module

public import Boltzmann.Molecule.Definition73ScheduledJointSupport

/-!
# Literal local energy conservation on the actual regular source

Locked arXiv:2408.07818v3, printed pages 90--91, (9.83) and the local
input to the descendant energy estimate (9.87). The incoming and outgoing
velocities are read at the original presentation's two bottom and two top
edges in the SAME all-edge state. No auxiliary energy certificate is used.

At a C-atom, the strict incoming condition rules out zero separation, so
the actual radial equation itself gives a positive diameter. The contact
normal is therefore unit, and the exact serial vector output satisfies
`HardSphere.postCollision_energy`. At an O-atom, the original serial output
copies both incoming phases. No extra dimension or diameter positivity
hypothesis is added, including in the source-AE conclusions.

The actual raw bottom-boundary and scheduled joint kernels already supply
simultaneous regular-contact support. Applying the pointwise equality on
that support retains their literal carriers, clocks, shared labels and
zero fibers. There is no transfer from ordinary ambient-volume AE, no
source finiteness or L1 premise, and no identification with unrestricted
physical Delta. The descendant telescope and global Proposition 9.8 bound
are separate consumers.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRegularLocalEnergy

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- The literal local equality (9.83), derived from the existing regular
contact condition, for either original atom kind and every real diameter. -/
theorem local_energy_eq_of_regularContact
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ^ 2 +
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ^ 2 =
      ‖(state.1 (presentation.topEdgeAtSlot 0)).2‖ ^ 2 +
        ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2 := by
  let input := (state.2 atom, presentation.incomingPhasePair state.1)
  have output : presentation.outgoingPhasePair state.1 =
      definition73SerialOutput (M.atomKind atom) epsilon input := regular.2.2
  change ‖(presentation.incomingPhasePair state.1).1.2‖ ^ 2 +
      ‖(presentation.incomingPhasePair state.1).2.2‖ ^ 2 =
    ‖(presentation.outgoingPhasePair state.1).1.2‖ ^ 2 +
      ‖(presentation.outgoingPhasePair state.1).2.2‖ ^ 2
  rw [output]
  cases kind : M.atomKind atom with
  | C =>
      have incoming : input.1 ∈ definition73IncomingTimes
          (input.2.1.1 - input.2.2.1) (input.2.1.2 - input.2.2.2) := regular.1
      have radius : ‖input.2.1.1 - input.2.2.1 +
          input.1 • (input.2.1.2 - input.2.2.2)‖ = epsilon := regular.2.1
      have nonzero : input.2.1.1 - input.2.2.1 +
          input.1 • (input.2.1.2 - input.2.2.2) ≠ 0 := by
        intro vanishes
        simp only [definition73IncomingTimes, Set.mem_ofPred_eq, vanishes,
          inner_zero_right, lt_self_iff_false] at incoming
      have positive : 0 < epsilon := radius ▸ (norm_pos_iff.mpr nonzero)
      have unit := norm_definition73ContactNormal positive input radius
      exact (HardSphere.postCollision_energy input.2.1.2 input.2.2.2
        (definition73ContactNormal epsilon input) unit).symm
  | O => rfl

/-- Every actual raw bottom-boundary fiber satisfies the local energy
equalities at all original atoms simultaneously, including zero fibers. -/
theorem ae_rawBottomBoundaryKernel_local_energy
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      ∀ atom : M.Atom,
        ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2‖ ^ 2 +
            ‖(state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ ^ 2 =
          ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2‖ ^ 2 +
            ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
  filter_upwards [schedule.ae_definition73RawBottomBoundaryKernel_contact
    hpath presentations epsilon bottom] with state regular
  intro atom
  exact local_energy_eq_of_regularContact (presentations atom) epsilon state (regular atom)

/-- The same simultaneous local equalities hold under the genuine joint
regular measure, by that measure's proved contact support, not an ambient
almost-everywhere conservation assertion. -/
theorem ae_scheduledRegularJointMeasure_local_energy
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ atom : M.Atom,
        ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2‖ ^ 2 +
            ‖(state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ ^ 2 =
          ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2‖ ^ 2 +
            ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    hpath presentations epsilon] with state regular
  intro atom
  exact local_energy_eq_of_regularContact (presentations atom) epsilon state (regular atom)

end

end Boltzmann.Molecule.ActualRegularLocalEnergy
