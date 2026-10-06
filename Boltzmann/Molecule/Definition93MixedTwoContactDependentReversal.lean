module

public import Boltzmann.Molecule.Definition93TwoContactDependentJointReversal

/-!
# Both actual first-contact kinds in the dependent two-contact reversal

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the local oriented dependency of (9.26).

The first contact may now be C or O. The C branch is the proved genuine
native-pair-volume joint reversal. In the O branch the actual zero/Dirac
fiber leaves the full phase pair unchanged and keeps its original signed
time, so the same dependent second C/O kernel is unchanged pointwise.
Both original phase pairs, clocks, the shared second bottom phase, every
supplied z7 and an arbitrary nonnegative joint test are retained.

This removes the first-C restriction from the local pair-volume bridge;
it does not identify the original two-atom carrier/source, disintegrate
at every fixed bottom phase, orient a general 33A molecule, replace
singular measures by support, or prove the full mixed-fixed (9.26).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedTwoContactDependentReversal

open MeasureTheory ProbabilityTheory CollisionJointReversal
open scoped ENNReal

noncomputable section

/-- The actual first and second kinds are independently C or O. O keeps
the original contact clock and unchanged phase pair, without C reversal. -/
theorem lintegral_mixed_twoContact_dependent_joint_reversal
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kindF kindG : AtomKind) (z₇ : PhasePoint d)
    {Q : (ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d))) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ backF, ∫⁻ backG,
        Q ((backF.1, (backF.2, topF)), backG)
          ∂backward kindG (backF.2.2, z₇)
          ∂backward kindF topF) =
      ∫⁻ bottomF : PhasePoint d × PhasePoint d, ∫⁻ forwardF, ∫⁻ backG,
        Q ((forwardF.1, (bottomF, forwardF.2)), backG)
          ∂backward kindG (bottomF.2, z₇)
          ∂definition73RegularContactKernel d kindF (epsilon, bottomF) := by
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  change (∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ backF, ∫⁻ backG,
      Q ((backF.1, (backF.2, topF)), backG)
        ∂backward kindG (backF.2.2, z₇) ∂backward kindF topF) =
    ∫⁻ bottomF : PhasePoint d × PhasePoint d, ∫⁻ forwardF, ∫⁻ backG,
      Q ((forwardF.1, (bottomF, forwardF.2)), backG)
        ∂backward kindG (bottomF.2, z₇)
        ∂definition73RegularContactKernel d kindF (epsilon, bottomF)
  cases kindF with
  | C =>
    exact TwoContactDependentJointReversal.lintegral_twoContact_dependent_joint_reversal
      hd he kindG z₇ hQ
  | O =>
    apply lintegral_congr
    intro input
    change (∫⁻ output, ∫⁻ backG, Q ((output.1, (output.2, input)), backG)
        ∂backward kindG (output.2.2, z₇)
        ∂definition73RegularContactKernel d .O (epsilon, input)) =
      ∫⁻ output, ∫⁻ backG, Q ((output.1, (input, output.2)), backG)
        ∂backward kindG (input.2, z₇)
        ∂definition73RegularContactKernel d .O (epsilon, input)
    by_cases contact : ∃ t ∈ definition73IncomingTimes
        (input.1.1 - input.2.1) (input.1.2 - input.2.2),
          ‖input.1.1 - input.2.1 + t • (input.1.2 - input.2.2)‖ = epsilon
    · obtain ⟨time, incoming, radius⟩ := contact
      rw [definition73RegularContactKernel_eq_dirac .O input incoming radius,
        lintegral_dirac, lintegral_dirac]
      rfl
    · rw [definition73RegularContactKernel_eq_zero .O epsilon input contact]
      simp only [lintegral_zero_measure]

end

end Boltzmann.Molecule.MixedTwoContactDependentReversal
