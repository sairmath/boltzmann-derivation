module

public import Boltzmann.Estimates.Prop1217ActualIntermediateNativeFixedPoint
public import Boltzmann.Estimates.Prop1217ActualNativeRestKernel

/-!
# Zero-or-unit original conditional fibers and actual native rest bounds

Every nonzero intermediate fiber contains an actual original contact
state with the supplied literal frontier. Its independently proved native
fixed point identifies that entire fiber with unit Dirac mass. Failed
fibers remain zero. Thus every intermediate and native-rest input has
mass at most one, before any test is chosen.

This is an exact measure classification and uniform finite-kernel bound,
not a normalization or a measure inferred from contact support alone.
It does not freeze parameters depending on the other original terminals
or identify the remaining spectator-volume law with the fixed tail.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open IntermediateRegularSource IntermediateFiberReadback BackwardPrefixSuccessor
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition FixedTopLiveLineSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- EVERY intermediate native fiber is zero or unit Dirac at a genuine
complete original state with the supplied literal frontier. -/
theorem q1217_actual_intermediate_zero_or_dirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    (live : Definition73LinePhaseConfiguration d M) :
    let source := intermediateRegularStateKernel schedule hpath p epsilon start hstart live
    source = 0 ∨ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
      (fun line => state.1
        (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)) = live ∧
      source = Measure.dirac state := by
  intro source
  by_cases zero : source = 0
  · exact Or.inl zero
  · letI : NeZero source := ⟨zero⟩
    have regular : ∀ᵐ state ∂source,
        ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon :=
      q1217_actual_intermediate_native_contact schedule hpath p he start hstart live
    have readback : ∀ᵐ state ∂source,
        (fun line => state.1
          (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)) = live :=
      intermediateRegularStateKernel_ae_frontier_readback schedule hpath p epsilon start hstart live
    obtain ⟨state, contact, frontier⟩ := (regular.and readback).exists
    refine Or.inr ⟨state, contact, frontier, ?_⟩
    have fixed := q1217_actual_intermediate_native_fixed_point schedule hpath p he
      start hstart state contact
    rw [frontier] at fixed
    exact fixed

/-- The independently constructed conditional source has mass at most
one at EVERY live input, including all failed-contact zero fibers. -/
theorem q1217_actual_intermediate_mass_le_one
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    (live : Definition73LinePhaseConfiguration d M) :
    intermediateRegularStateKernel schedule hpath p epsilon start hstart live Set.univ ≤ 1 := by
  rcases q1217_actual_intermediate_zero_or_dirac schedule hpath p he start hstart live with
    zero | ⟨state, _contact, _frontier, dirac⟩
  · rw [zero]
    simp
  · rw [dirac]
    simp

/-- The actual intermediate kernel is uniformly finite with bound one;
this strengthens its earlier independently established S-finiteness. -/
theorem q1217_actual_intermediate_kernel_finite
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    IsFiniteKernel (intermediateRegularStateKernel (d := d)
      schedule hpath p epsilon start hstart) :=
  ⟨⟨1, by simp, q1217_actual_intermediate_mass_le_one schedule hpath p he start hstart⟩⟩

/-- The ACTUAL native rest is finite at every spectator/native input and
contracts any pointwise nonnegative test bound. No current-native contact,
presentation alignment, probability normalization or source law is assumed. -/
theorem q1217_actual_native_rest_mass_bound
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) :
    let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    let owners := actualBottomOwnerPair schedule chosen index
    let Native := Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence
    let Rest := Spectators d owners.2 owners.1
    let source := q1217ActualNativeRestKernel tree schedule terminal atom chosen nativeP epsilon
    IsFiniteKernel source ∧
      (∀ point : Rest × Native, source point Set.univ ≤ 1) ∧
      ∀ (point : Rest × Native)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (B : ℝ≥0∞), (∀ state, Q state ≤ B) → (∫⁻ state, Q state ∂source point) ≤ B := by
  intro index owners Native Rest source
  letI := q1217_actual_intermediate_kernel_finite (d := d)
    schedule wf.linePathWellFormed chosen he (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  have finite : IsFiniteKernel source := by
    dsimp only [source, q1217ActualNativeRestKernel]
    infer_instance
  have mass (point : Rest × Native) : source point Set.univ ≤ 1 :=
    q1217_actual_intermediate_mass_le_one schedule wf.linePathWellFormed chosen he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) _
  refine ⟨finite, mass, ?_⟩
  intro point Q B bound
  calc
    (∫⁻ state, Q state ∂source point) ≤ ∫⁻ _, B ∂source point := lintegral_mono bound
    _ = B * source point Set.univ := by rw [lintegral_const]
    _ ≤ B * 1 := mul_le_mul' le_rfl (mass point)
    _ = B := mul_one B

end

end Boltzmann.HardSphere
