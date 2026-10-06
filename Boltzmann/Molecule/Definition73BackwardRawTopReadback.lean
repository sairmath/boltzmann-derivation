module

public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# Every constructed backward raw fiber retains its original top phases

The terminal backward prefix is an actual finite recursion. Its every-input
live readback transports through the proved original history chart to the
literal original top-end phases of the complete raw state. This includes
empty lines and keeps all original bottom, edge and atom-time coordinates.

No volume-almost-everywhere disintegration is restricted to a pinned fiber.
The top marginal is actual fiber mass times Dirac, including zero and
infinite mass, not a normalized conditional probability. These support
facts allow subsequent simultaneous fixed-TOP fibers to be constructed.
They do not give mixed fixed-bottom/top disintegration, every-input regular
contact support, unrestricted Delta or the full Proposition 8.14 operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardRawTopReadback

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixJoint BackwardPrefixReadback RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Literal original top-end reader on every actual original line, including
the unique edge of an empty line. No edge label is chosen or renamed. -/
def originalTopReader (hpath : M.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73LinePhaseConfiguration d M :=
  fun line => state.1 (hpath.lineEnds.topEndOf line).1

theorem measurable_originalTopReader (hpath : M.LinePathWellFormed) :
    Measurable (originalTopReader (d := d) hpath) := by
  exact measurable_pi_lambda _ fun line =>
    (measurable_pi_apply (hpath.lineEnds.topEndOf line).1).comp measurable_fst

/-- EVERY supplied terminal top configuration is read back under its
actually constructed raw backward fiber, for arbitrary real radius and
natural dimension. The proof uses direct fiber readback, not the integrated
joint source identity. -/
theorem backwardRegularStateKernel_ae_originalTop
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ state ∂backwardRegularStateKernel schedule hpath presentations epsilon top,
      originalTopReader hpath state = top := by
  rw [backwardRegularStateKernel_apply]
  apply (ae_map_iff
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable.aemeasurable
    (measurableSet_eq_fun (measurable_originalTopReader hpath) measurable_const)).mpr
  filter_upwards [backwardPrefixKernel_ae_live_readback
    schedule hpath presentations epsilon M.atomCount le_rfl top] with history hhistory
  exact (terminalLive_eq_originalTop schedule hpath presentations history).symm.trans hhistory

/-- The actual original-top marginal preserves the true backward-fiber
mass. In particular, no cancellation of a zero or infinite scalar occurs. -/
theorem backwardRegularStateKernel_map_originalTop
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M) :
    (backwardRegularStateKernel schedule hpath presentations epsilon top).map
        (originalTopReader hpath) =
      (backwardRegularStateKernel schedule hpath presentations epsilon top Set.univ) •
        Measure.dirac top := by
  rw [Measure.map_congr
    (backwardRegularStateKernel_ae_originalTop schedule hpath presentations epsilon top)]
  exact Measure.map_const _ _

end

end Boltzmann.Molecule.BackwardRawTopReadback
