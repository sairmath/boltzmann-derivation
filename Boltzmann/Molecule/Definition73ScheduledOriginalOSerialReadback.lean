module

public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Actual original O-serial boundary readback under the scheduled joint source

Locked arXiv:2408.07818v3,
Definition 7.3, equation (7.4), and the O-chain substitution in
Proposition 8.14, printed pages 64 and 72--74.

The existing actual scheduled joint source is supported on every original
atom's regular-contact equations. At an actual O atom, its serial output
is the unchanged incoming pair. Thus each literal top slot equals the
corresponding bottom slot on this SAME source, with one common null set
for both slots. No ambient-volume AE statement is transferred.

A nonnegative joint test can consequently replace this top boundary
reader by the bottom reader while retaining its COMPLETE original-state
argument, including all phases and signed clocks. The test need not
factor into a boundary function and a separate original-state function.
No measurability premise is needed for this lower-integral AE congruence.

All dimensions and real radii, arbitrary molecule size and the original
fixed flags are retained. This is not a pointwise equality on arbitrary
states, a new source identity, or an every-fixed-fiber assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ScheduledOriginalOSerialReadback

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual original joint source satisfies both literal O-serial
phase readbacks AE, without changing any original fixed designation. -/
theorem ae_top_phase_eq_bottom_of_O
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (hO : M.atomKind atom = .O) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ slot : Fin 2,
        state.1 ((presentations atom).topEdgeAtSlot slot) =
          state.1 ((presentations atom).bottomEdgeAtSlot slot) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) hpath presentations epsilon] with state regular
  have output : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using (regular atom).2.2
  intro slot
  fin_cases slot
  · exact congrArg Prod.fst output
  · exact congrArg Prod.snd output

/-- Substitute the O-serial boundary reader in a SAME arbitrary nonnegative
joint test. Its entire original-state/time argument is left untouched. -/
theorem lintegral_joint_test_top_eq_bottom_of_O
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (hO : M.atomKind atom = .O) (slot : Fin 2)
    (Q : PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) :
    (∫⁻ state, Q (state.1 ((presentations atom).topEdgeAtSlot slot)) state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, Q (state.1 ((presentations atom).bottomEdgeAtSlot slot)) state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply lintegral_congr_ae
  filter_upwards [ae_top_phase_eq_bottom_of_O
    schedule hpath presentations epsilon atom hO] with state slots
  exact congrArg (fun phase => Q phase state) (slots slot)

end

end Boltzmann.Molecule.ScheduledOriginalOSerialReadback
