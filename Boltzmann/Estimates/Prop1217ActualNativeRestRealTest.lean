module

public import Boltzmann.Estimates.Prop1217ActualThreeJointNativeBound

/-!
# Measurable real joint tests after the actual native rest

The constructed rest has exactly zero or unit Dirac mass at every input.
Consequently integrating a complete original/native real test gives a
measurable native test with the SAME pointwise amplitude. It is integrable
on every rest fiber, and its absolute value equals the rest integral of
the absolute value, without a cancellation loss or probability assumption.
Native support implications remain pointwise at every input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition BackwardPrefixSuccessor FixedTopLiveLineSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)
  (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)

local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "index" => schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
local notation "owners" => actualBottomOwnerPair schedule p index
local notation "distinct" => actualBottomOwnerPair_distinct schedule wf.linePathWellFormed p index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)

/-- The actual rest preserves measurability, pointwise amplitude and
native support of a complete joint test. Its exact zero-or-unit fibers
also preserve absolute values under integration, at every supplied input. -/
theorem q1217_actual_native_rest_real_test
    {epsilon : ℝ} (he : 0 < epsilon) {Q : State × Native → ℝ} (hQ : Measurable Q)
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ pair, |Q pair| ≤ B) :
    let source := q1217ActualNativeRestKernel tree schedule terminal atom p nativeP epsilon
    let test := fun point : Rest × Native => ∫ original, Q (original, point.2) ∂source point
    Measurable test ∧
      (∀ point, Integrable (fun original => Q (original, point.2)) (source point) ∧
        |test point| ≤ B ∧
        ENNReal.ofReal |test point| = ∫⁻ original, ENNReal.ofReal |Q (original, point.2)|
          ∂source point) ∧
      ∀ S : Set Native, (∀ pair, Q pair ≠ 0 → pair.2 ∈ S) →
        ∀ point, test point ≠ 0 → point.2 ∈ S := by
  intro source test
  letI : IsSFiniteKernel source :=
    q1217_actual_native_rest_kernel_sfinite tree schedule terminal atom p nativeP epsilon
  have htest : Measurable (fun pair : (Rest × Native) × State => Q (pair.2, pair.1.2)) :=
    hQ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  refine ⟨htest.stronglyMeasurable.integral_kernel_prod_right'.measurable, ?_, ?_⟩
  · intro point
    rcases q1217_actual_intermediate_zero_or_dirac schedule wf.linePathWellFormed p he
      (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))
      (Top ((nativeP atom).outgoingPhasePair point.2.1).1 point.1
        ((nativeP atom).outgoingPhasePair point.2.1).2) with
      zero | ⟨state, _contact, _frontier, dirac⟩
    · change source point = 0 at zero
      simp only [test, zero, integrable_zero_measure, integral_zero_measure, abs_zero,
        ENNReal.ofReal_zero, lintegral_zero_measure, and_true, true_and]
      exact hB
    · change source point = Measure.dirac state at dirac
      simp only [test, dirac, integral_dirac, lintegral_dirac, and_true]
      exact ⟨integrable_dirac (by simp), bound (state, point.2)⟩
  · intro S support point nonzero
    by_contra absent
    have zero : (fun original : State => Q (original, point.2)) = fun _ => 0 := by
      funext original
      by_contra nonzero
      exact absent (support (original, point.2) nonzero)
    apply nonzero
    change (∫ original, Q (original, point.2) ∂source point) = 0
    rw [zero, integral_zero]

end

end Boltzmann.HardSphere
