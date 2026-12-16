module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateClock
public import Boltzmann.Estimates.Section14RegularizedSupportedProductReadback
public import Boltzmann.Estimates.Section14MaxwellianBalance

/-!
# Pointwise allocation of a localized piece to the supported terminal factors (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Points 1 and 3: the weights (14.29),
the choice `gamma = beta/(10^5 L)` in Proposition 9.8 ((9.84)), and the
allocation of the remaining Gaussian `beta/8` to the elementary pieces through
energy conservation.

Let `q` be a localized piece of the (14.29) input (Point 2): it is dominated by
the bottom Gaussians with weights `beta_{ell-1} - gamma/2` on `V` and
`beta - gamma/2` off `V`. At EVERY state of the root boundary with the
original strict clocks, regular contact at every atom and all speeds below the
cap, the Maxwellian weight `exp(beta_ell |v_root|^2)` of the root times `q` is
at most `B` times the supported amplitude of the whole molecule (the
`beta/8` end Gaussian divided by the relative-speed product), where `B` is any
constant of the Proposition 9.8 velocity bound at that cap
(`piece_weighted_le_supported`). With
`supported_terminal_product_stateCopy`, the supported amplitude is the product
of the supported terminal factors of ANY cut tree of the Point 4 regularized
molecule, read on the copied state (`piece_weighted_le_terminal_product`).

This is pointwise (no kernel, no almost-everywhere statement); it is the
domination of the reverse integration of (14.28).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder Section14CausalNearEnvelope
open ActualTerminalLocalLaws
open scoped ENNReal NNReal BigOperators

noncomputable section

private theorem allocation {L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonneg : 0 ≤ beta)
    (previous : ℕ) {selected other root rest : ℝ} (otherNonneg : 0 ≤ other)
    (balance : selected + other = root + rest) :
    Boltzmann.layerBeta L beta (previous + 1) * root +
        beta / (40 * L) * selected + beta / 2 * other +
        beta / (40 * L) * root + section14IntermediateBeta L beta previous * rest ≤
      Boltzmann.layerBeta L beta previous * selected + beta * other := by
  have loss := section14IntermediateBeta_eq_previous_sub positiveLayers beta previous
  have current : Boltzmann.layerBeta L beta (previous + 1) =
      Boltzmann.layerBeta L beta previous - 2 * (beta / (40 * L)) := by
    unfold section14IntermediateBeta at loss
    linarith
  have nonneg : 0 ≤ beta / (40 * (L : ℝ)) := by positivity
  have bound := Boltzmann.layerBeta_le (L := L) (ell := previous) betaNonneg
  have gain := mul_nonneg (show 0 ≤ beta / 2 - Boltzmann.layerBeta L beta previous +
    beta / (40 * L) by linarith) otherNonneg
  have weighted := congrArg (fun value => section14IntermediateBeta L beta previous * value) balance
  rw [loss, current] at *
  nlinarith

private theorem bottom_gaussian_product {M : RawIncidence} {d : ℕ}
    (V : Finset M.Edge) (subset : V ⊆ M.bottomEndEdges) (selected other : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∏ edge : M.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then selected else other) * ‖(state.1 edge.1).2‖ ^ 2))) =
    ENNReal.ofReal (Real.exp (-(selected * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
      other * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply congrArg (fun x => ENNReal.ofReal (Real.exp x))
  have reindex := Finset.sum_subtype (p := M.IsBottomEnd) (F := inferInstance)
    M.bottomEndEdges (fun _ => Iff.rfl)
    (fun edge => -(if edge ∈ V then selected else other) * ‖(state.1 edge).2‖ ^ 2)
  rw [← reindex]
  have chosen : M.bottomEndEdges.filter (fun edge => edge ∈ V) = V := by
    ext edge
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨subset h, h⟩⟩
  have remaining : M.bottomEndEdges.filter (fun edge => edge ∉ V) = M.bottomEndEdges \ V := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  simp_rw [neg_ite, ite_mul]
  rw [Finset.sum_ite, chosen, remaining, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem joint_cost_bounds {L : ℕ} (positiveLayers : 0 < L)
    {beta : ℝ} (betaNonnegative : 0 ≤ beta) :
    (3 / 2 : ℝ) * (beta / (100000 * (L : ℝ))) ≤ beta / (80 * (L : ℝ)) ∧
      (3 / 2 : ℝ) * (beta / (100000 * (L : ℝ))) ≤ beta / 4 := by
  have layerOne : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr positiveLayers
  have first : beta / (100000 * (L : ℝ)) ≤ beta / (120 * (L : ℝ)) :=
    div_le_div_of_nonneg_left betaNonnegative (by positivity) (by nlinarith)
  have second : beta / (100000 * (L : ℝ)) ≤ beta / 6 :=
    div_le_div_of_nonneg_left betaNonnegative (by norm_num) (by nlinarith)
  have identity : beta / (80 * (L : ℝ)) = (3 / 2 : ℝ) * (beta / (120 * (L : ℝ))) := by ring
  constructor
  · rw [identity]
    exact mul_le_mul_of_nonneg_left first (by norm_num)
  · linarith

/-- The intermediate weight keeps at least `beta/8` at every layer `≤ L`. -/
private theorem intermediate_ge {L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonneg : 0 ≤ beta)
    {previous : ℕ} (inRange : previous ≤ L) :
    beta / 8 ≤ section14IntermediateBeta L beta previous := by
  rw [section14IntermediateBeta_eq_previous_sub positiveLayers beta previous]
  have last := Boltzmann.layerBeta_anti (L := L) inRange betaNonneg
  rw [Boltzmann.layerBeta_last] at last
  have layerOne : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr positiveLayers
  have small : beta / (40 * (L : ℝ)) ≤ beta / 40 :=
    div_le_div_of_nonneg_left betaNonneg (by norm_num) (by nlinarith)
  linarith

section Piece

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Rt" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- **Pointwise allocation of a localized piece.** At a root-boundary state
with the original strict clocks, regular contact at every atom and all speeds
`≤ speed`, the root Maxwellian weight times a Gaussian-dominated localized
piece is at most `B` times the supported amplitude of the whole root boundary,
for any `B` of the Proposition 9.8 velocity bound at that cap. -/
theorem piece_weighted_le_supported
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonnegative : 0 ≤ beta)
    {previous : ℕ} (inRange : previous ≤ L)
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2)))
    {B speed : ℝ} (one : 1 ≤ B)
    (velocity : ∀ v : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖v edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2))
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau)
    (contact : ∀ atom, state ∈ (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)).definition73RegularContactStateSet epsilon)
    (cutoff : ∀ edge, ‖(state.1 edge).2‖ ≤ speed) :
    ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) *
        ‖(state.1 (Rt).1.1).2‖ ^ 2)) * q state ≤
      ENNReal.ofReal B * ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor (Bd).data
        (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
          (presentations atom)) tau epsilon (beta / 8) state) := by
  let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
    (presentations atom)
  let gamma := beta / (100000 * (L : ℝ))
  let rootEdge := (Rt).1.1
  let energyOf := fun edge : (Bd).data.incidence.Edge => ‖(state.1 edge).2‖ ^ 2
  let selected := ∑ edge ∈ V, energyOf edge
  let other := ∑ edge ∈ (Bd).data.incidence.bottomEndEdges \ V, energyOf edge
  let rest := ∑ edge ∈ (Bd).data.incidence.topEndEdges.erase rootEdge, energyOf edge
  let rootEnergy := energyOf rootEdge
  have selectedNonneg : 0 ≤ selected := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have otherNonneg : 0 ≤ other := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have restNonneg : 0 ≤ rest := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- whole energy balance on the contact state
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    (Bd).data.incidence (Bd).wellFormed.linePathWellFormed original (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (original atom) epsilon state (contact atom))
  have rootTop : rootEdge ∈ (Bd).data.incidence.topEndEdges := (Rt).1.2
  have top := Finset.sum_erase_add (Bd).data.incidence.topEndEdges energyOf rootTop
  have bottomSplit := Finset.sum_sdiff subset (f := energyOf)
  have balance : selected + other = rootEnergy + rest := by
    have topEq : (∑ edge ∈ (Bd).data.incidence.topEndEdges, energyOf edge) =
        ∑ edge ∈ (Bd).data.incidence.bottomEndEdges, energyOf edge := energy
    dsimp only [selected, other, rest, rootEnergy] at *
    linarith
  -- the fixed ends of the root boundary are the root top alone
  have onlyRoot : (Bd).data.incidence.fixedEndEdges = {rootEdge} := by
    ext edge
    rw [(Bd).data.incidence.mem_fixedEndEdges, Finset.mem_singleton]
    exact ⟨M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom edge,
      fun equal => by rw [equal]; exact ((Bd).data.incidence.mem_fixedEndEdges _).mp (Rt).2⟩
  have fixedSum : (∑ edge ∈ (Bd).data.incidence.fixedEndEdges, energyOf edge) = rootEnergy := by
    rw [onlyRoot, Finset.sum_singleton]
  have bottomSum : (∑ edge ∈ (Bd).data.incidence.bottomEndEdges, energyOf edge) = selected + other := by
    dsimp only [selected, other]
    linarith
  -- the Proposition 9.8 velocity bound on the original presentations
  let v := fun edge : M.data.incidence.Edge => (state.1 edge).2
  have energyM : ∀ atom : M.data.incidence.Atom,
      ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 + ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 + ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 :=
    fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (original atom) epsilon state
      (contact atom)
  have copiesM : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
      v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot) := by
    intro atom kind slot
    have kindRead : (Bd).data.incidence.atomKind atom = .O := kind
    have paired : (original atom).outgoingPhasePair state.1 = (original atom).incomingPhasePair state.1 := by
      simpa only [kindRead, definition73SerialOutput] using (contact atom).2.2
    fin_cases slot
    · exact (congrArg (fun pair : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d => pair.1.2) paired).symm
    · exact (congrArg (fun pair : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d => pair.2.2) paired).symm
  have flux := velocity v cutoff energyM copiesM
  have sameEnds : (Bd).data.incidence.bottomEndEdges = M.data.incidence.bottomEndEdges := by
    ext edge
    exact M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .bottom edge
  let P := ∏ atom : (Bd).data.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((original atom).bottomEdgeAtSlot 0)).2 -
    (state.1 ((original atom).bottomEdgeAtSlot 1)).2‖)
  have productEq : P = ∏ atom : M.data.incidence.Atom,
      (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖) := rfl
  have bottomM : (∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2) = selected + other := by
    rw [← sameEnds]
    exact bottomSum
  rw [bottomM, ← productEq] at flux
  have Ppositive : 0 < P := Finset.prod_pos fun _ _ => by positivity
  -- the supported amplitude of the whole root boundary
  have factorEq : Section14SupportedTerminalAmplitude.factor (Bd).data original tau epsilon (beta / 8) state =
      Real.exp (-(beta / 8) * ((∑ edge ∈ (Bd).data.incidence.bottomEndEdges, energyOf edge) -
        ∑ edge ∈ (Bd).data.incidence.fixedEndEdges, energyOf edge)) / P := by
    rw [Section14SupportedTerminalAmplitude.factor, ite_eq_left ⟨domain, contact⟩]
    rfl
  have amplitudeEq : Section14SupportedTerminalAmplitude.factor (Bd).data original tau epsilon (beta / 8) state =
      Real.exp (-(beta / 8) * rest) / P := by
    rw [factorEq, bottomSum, fixedSum]
    congr 3
    linarith
  -- the Gaussian domination of the piece
  have pieceBound := (gaussian state).trans_eq (bottom_gaussian_product V subset _ _ state)
  -- the exponent bookkeeping
  have costs := joint_cost_bounds positiveLayers betaNonnegative
  have intermediate := intermediate_ge positiveLayers betaNonnegative inRange
  have algebra := allocation positiveLayers betaNonnegative previous otherNonneg balance
  have rootNonneg : 0 ≤ rootEnergy := sq_nonneg _
  have exponent : Boltzmann.layerBeta L beta (previous + 1) * rootEnergy -
      ((Boltzmann.layerBeta L beta previous - gamma / 2) * selected + (beta - gamma / 2) * other) +
      gamma * (selected + other) ≤ -(beta / 8) * rest := by
    have nonnegL : 0 ≤ beta / (40 * (L : ℝ)) := by positivity
    have half : beta / (40 * (L : ℝ)) = 2 * (beta / (80 * (L : ℝ))) := by ring
    have gammaNonneg : 0 ≤ gamma := by positivity
    have costS := mul_le_mul_of_nonneg_right costs.1 selectedNonneg
    have costO := mul_le_mul_of_nonneg_right costs.2 otherNonneg
    have costR := mul_le_mul_of_nonneg_right intermediate restNonneg
    have nonnegR := mul_nonneg nonnegL rootNonneg
    dsimp only [gamma] at *
    nlinarith
  have real : Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy) *
      Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
        (beta - gamma / 2) * other)) ≤ B * (Real.exp (-(beta / 8) * rest) / P) := by
    rw [mul_div_assoc', le_div_iff₀ Ppositive]
    calc
      Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy) *
          Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
            (beta - gamma / 2) * other)) * P ≤
          Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy) *
            Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
              (beta - gamma / 2) * other)) * (B * Real.exp (gamma * (selected + other))) :=
        mul_le_mul_of_nonneg_left flux (by positivity)
      _ = B * Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy -
          ((Boltzmann.layerBeta L beta previous - gamma / 2) * selected + (beta - gamma / 2) * other) +
          gamma * (selected + other)) := by
        rw [show Boltzmann.layerBeta L beta (previous + 1) * rootEnergy -
            ((Boltzmann.layerBeta L beta previous - gamma / 2) * selected + (beta - gamma / 2) * other) +
            gamma * (selected + other) =
          Boltzmann.layerBeta L beta (previous + 1) * rootEnergy +
            -((Boltzmann.layerBeta L beta previous - gamma / 2) * selected + (beta - gamma / 2) * other) +
            gamma * (selected + other) by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ B * Real.exp (-(beta / 8) * rest) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (zero_le_one.trans one)
  calc
    ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(state.1 (Rt).1.1).2‖ ^ 2)) *
        q state ≤
        ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy)) *
          ENNReal.ofReal (Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
            (beta - gamma / 2) * other))) := mul_le_mul_right pieceBound _
    _ = ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy) *
          Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
            (beta - gamma / 2) * other))) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (B * (Real.exp (-(beta / 8) * rest) / P)) := ENNReal.ofReal_le_ofReal real
    _ = _ := by
      rw [ENNReal.ofReal_mul (zero_le_one.trans one)]
      exact congrArg (fun value => ENNReal.ofReal B * ENNReal.ofReal value) amplitudeEq.symm

/-- **Pointwise allocation to the terminal factors of ANY cut tree of the
Point 4 regularized molecule.** Under the hypotheses of
`piece_weighted_le_supported`, the root weight times the piece is at most `B`
times the product of the supported terminal factors of the tree, each read on
the copied state. -/
theorem piece_weighted_le_terminal_product
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonnegative : 0 ≤ beta)
    {previous : ℕ} (inRange : previous ≤ L)
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2)))
    {B speed : ℝ} (one : 1 ≤ B)
    (velocity : ∀ v : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖v edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2))
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (tree : CutTree (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer))
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau)
    (contact : ∀ atom, state ∈ (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)).definition73RegularContactStateSet epsilon)
    (cutoff : ∀ edge, ‖(state.1 edge).2‖ ≤ speed) :
    ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) *
        ‖(state.1 (Rt).1.1).2‖ ^ 2)) * q state ≤
      ENNReal.ofReal B * ∏ terminal : TerminalComponent tree,
        ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
          (terminalPresentations tree (Section14RootSegment.presentations (Rt)
            (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
              (presentations atom))) terminal) tau epsilon (beta / 8)
          (originalRead tree d terminal (Section14RootSegment.stateCopy (Rt) state))) := by
  have whole := piece_weighted_le_supported M uniqueRoot connected hasAtom presentations positiveLayers
    betaNonnegative inRange V subset q gaussian one velocity tau state domain contact cutoff
  have product := Section14RegularizedSupportedProductReadback.supported_terminal_product_stateCopy
    (Bd).data (Bd).wellFormed (Rt) noLinks singleLayer tree d
    (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom (presentations atom))
    tau epsilon (beta / 8) state domain contact
  have nonnegative (terminal : TerminalComponent tree) :
      0 ≤ Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
        (terminalPresentations tree (Section14RootSegment.presentations (Rt)
          (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
            (presentations atom))) terminal) tau epsilon (beta / 8)
        (originalRead tree d terminal (Section14RootSegment.stateCopy (Rt) state)) := by
    unfold Section14SupportedTerminalAmplitude.factor
    split_ifs
    · unfold Section14NormalizedTerminalAmplitude.amplitude
      exact div_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    · exact le_refl 0
  calc
    _ ≤ _ := whole
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun terminal _ => nonnegative terminal)]
      congr 2
      exact product.symm

end Piece

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
