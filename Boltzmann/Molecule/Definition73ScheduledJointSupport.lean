module

public import Boltzmann.Molecule.Definition73ScheduledContactSupport
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Actual joint-measure support on all regular-contact constraints

The actual scheduled joint measure integrates the actual bottom-boundary
kernel over all bottom phases. Its proved fiberwise support therefore
gives simultaneous almost-everywhere satisfaction of every original atom's
strict incoming contact, scalar radius equation and serial-output equation.
The intersection is measurable on the literal all-edge/time carrier.

This statement retains zero fibers and zero joint measures without turning
almost-everywhere support into nonemptiness or physical realization.
Restricting to these already satisfied geometric constraints changes no
mass. No chronological window, physical indicator, general fixed-end
parameter distribution, or identification with the paper's global Delta
is supplied by this support theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Use only the existing finiteness of the literal bottom-end carrier.
attribute [local instance] Fintype.ofFinite

private theorem measurableSet_all_regularContactStateSets
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun atom ↦
    (presentations atom).measurableSet_definition73RegularContactStateSet epsilon

/-- Every actual original atom satisfies its literal regular-contact
constraints almost everywhere under the constructed joint measure. -/
theorem ae_definition73ScheduledRegularJointMeasure_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  change ∀ᵐ state ∂((schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))),
    ∀ atom : M.Atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_all_regularContactStateSets presentations epsilon)
  exact Filter.Eventually.of_forall fun bottom ↦
    schedule.ae_definition73RawBottomBoundaryKernel_contact hpath presentations epsilon bottom

/-- Restricting the actual joint measure to all of its already satisfied
contact equations preserves it exactly, without a mass or finiteness premise. -/
theorem definition73ScheduledRegularJointMeasure_restrict_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        {state | ∀ atom : M.Atom, state ∈
          (presentations atom).definition73RegularContactStateSet epsilon} =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
  Measure.restrict_eq_self_of_ae_mem
    (schedule.ae_definition73ScheduledRegularJointMeasure_contact hpath presentations epsilon)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
