module

public import Boltzmann.Molecule.Definition73RawScheduleIndependence
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier

/-!
# Schedule-independent regular conditional kernels and joint measures

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4 and the
descendant-first construction used in Proposition 7.5, printed pages 64--67.

The proved equality of the actual raw bottom-boundary kernels for two atom
linearizations passes through the literal nonbottom/time projection and
through integration against the same bottom volume. Thus the actual regular
conditional kernel and actual regular joint measure are schedule-independent
for one fixed branch-presentation family. No measure normalization or
ordinary-volume substitution on the singular conditional block occurs.

Two complete states on the actual all-edge/time carrier satisfying all the
existing regular-contact equations and the same complete bottom boundary
are equal. This follows by identifying the same actual boundary fiber with
their Dirac measures and using measurable separation of points. It is not
a claim that such a state exists, nor a uniqueness theorem for physical
trajectories or their event representations.

All real diameters, dimensions, original C/O kinds and ordered shared-edge
readers remain unchanged, including empty bottom ends and an empty schedule.
The results do not compare presentation families or schedule-dependent
chronological restrictions. They do not construct the global paper Delta,
identify the arbitrary-fixed-end integral in (7.6), or establish a physical
indicator equivalence or grazing-null assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The actual conditional kernel on all nonbottom phases and all real atom
times is independent of the atom linearization, with the same literal bottom
input carrier and the same fixed branch presentations. -/
theorem definition75ConditionalIntegrationKernel_eq_of_schedule
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    first.definition75ConditionalIntegrationKernel (d := d) presentations epsilon =
      second.definition75ConditionalIntegrationKernel presentations epsilon := by
  unfold definition75ConditionalIntegrationKernel
  rw [first.definition73RawBottomBoundaryKernel_eq_of_schedule
    second hpath presentations epsilon]

/-- Integrating the actual equal raw boundary kernels against the same
volume on every bottom end gives equality of the regular joint measures.
In particular their integrals use precisely the same unnormalized measure. -/
theorem definition73ScheduledRegularJointMeasure_eq_of_schedule
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    first.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      second.definition73ScheduledRegularJointMeasure presentations epsilon := by
  unfold definition73ScheduledRegularJointMeasure
  rw [first.definition73RawBottomBoundaryKernel_eq_of_schedule
    second hpath presentations epsilon]

/-- Complete regular-contact coordinates with the same full bottom
boundary are unique. The proof identifies actual Dirac fibers, so it does
not infer uniqueness or unit mass from almost-everywhere support alone. -/
theorem eq_of_regularContact_of_bottomEndPhase_eq
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hbottom : definition73BottomEndPhaseRestriction first.1 =
      definition73BottomEndPhaseRestriction second.1)
    (hfirst : ∀ atom : M.Atom,
      first ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hsecond : ∀ atom : M.Atom,
      second ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    first = second := by
  apply MeasureTheory.injective_dirac
  calc
    Measure.dirac first = schedule.definition73RawBottomBoundaryKernel
        presentations epsilon (definition73BottomEndPhaseRestriction second.1) :=
      (schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon (definition73BottomEndPhaseRestriction second.1)
        first hbottom hfirst).symm
    _ = Measure.dirac second :=
      schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon (definition73BottomEndPhaseRestriction second.1)
        second rfl hsecond

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
