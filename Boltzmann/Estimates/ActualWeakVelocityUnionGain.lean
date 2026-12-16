module

public import Boltzmann.Estimates.ActualIncomingVelocityLogGain
public import Boltzmann.Estimates.ActualFirstSerialVelocityLogGain
public import Boltzmann.Estimates.ActualSecondSerialVelocityLogGain
public import Boltzmann.Estimates.ActualCrossVelocityLogGain
public import Boltzmann.Estimates.ActualSecondCrossVelocityLogGain
public import Boltzmann.Estimates.ActualRemainingVelocityLogGain

/-!
# The literal six-pair weak-velocity union on the actual one-atom source


Locked Proposition9.2(1), (9.14)--(9.15) and (9.21), printed77--78.
The ordered slots are bottom0, bottom1, top0, top1. Their six close-pair
events need not be disjoint. The positive sum of their indicators times
abs Q dominates the SAME union-restricted signed Q. The six existing
actual-source estimates derive every summand's L1, hence the union's L1.
No single velocity pair is chosen uniformly over all states.

The threshold depends only on dimension and fixed layer width, before
nu, the original fixed tuple, real support exponents, centers and Q.
The complete original D and all original position/velocity boxes remain.
An extra logarithmic power absorbs the six terms; negative real Cv is
handled by the full maximum of the three actual exponents.
No component geometry, edge-coverage, reflected fixed orientation,
ambient-norm trace, arbitrary Delta or full-paper result is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualWeakVelocityUnionGain

open MeasureTheory RetainedFixedBottomDisintegration

noncomputable section

/-- Pair order 01, 02, 03, 12, 13, 23 for bottom0, bottom1, top0, top1. -/
def pairEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (r : ℝ) :
    Fin 6 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  ![{state | ‖(state.1 (p.bottomEdgeAtSlot 0)).2 -
        (state.1 (p.bottomEdgeAtSlot 1)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).2 -
        (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).2 -
        (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).2 -
        (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).2 -
        (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r},
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).2 -
        (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r}]

/-- Literal finite union; all equality points are included. -/
def event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (r : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  ⋃ i : Fin 6, pairEvent p r i

/-- Each pair event is Borel on the original all-edge/signed-time carrier. -/
theorem measurableSet_pairEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (r : ℝ) (i : Fin 6) :
    MeasurableSet (pairEvent (d := d) p r i) := by
  fin_cases i <;> dsimp [pairEvent] <;>
    exact measurableSet_le (by fun_prop) measurable_const

/-- No measurability assumption on the union is supplied. -/
theorem measurableSet_event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (r : ℝ) :
    MeasurableSet (event (d := d) p r) :=
  MeasurableSet.iUnion (measurableSet_pairEvent p r)

/-- Fixed-dimension, fixed-width coefficient for the common threshold. -/
def thresholdCoefficient (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  max 6 (max
    ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
      (Estimates.euclideanBallVolumeConstant d).toReal)
    ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
      (HardSphere.collisionSphereMeasure d Set.univ).toReal))

private theorem integrable_union_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (sets : Fin 6 → Set α) (measurableSets : ∀ i, MeasurableSet (sets i))
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((sets i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (sets i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable ((⋃ i, sets i).indicator Q) μ ∧
      |c * ∫ x, (⋃ i, sets i).indicator Q x ∂μ| ≤ 6 * K := by
  classical
  let q : Fin 6 → α → ℝ := fun i => (sets i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 6) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ sets i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 6, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |(⋃ i, sets i).indicator Q x| ≤ ∑ i : Fin 6, q i x := by
    by_cases member : x ∈ ⋃ i, sets i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp member
      calc
        _ = q i x := by simp only [q, Set.indicator_of_mem member, Set.indicator_of_mem hi]
        _ ≤ _ := Finset.single_le_sum (fun j _ => nonnegative j x) (Finset.mem_univ i)
    · simpa only [Set.indicator_of_notMem member, abs_zero] using
        Finset.sum_nonneg (fun i _ => nonnegative i x)
  have unionIntegrable : Integrable ((⋃ i, sets i).indicator Q) μ :=
    sumIntegrable.mono'
      (measurableQ.indicator (MeasurableSet.iUnion measurableSets)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using domination x))
  refine ⟨unionIntegrable, ?_⟩
  calc
    _ = |c| * |∫ x, (⋃ i, sets i).indicator Q x ∂μ| := abs_mul _ _
    _ ≤ |c| * ∫ x, |(⋃ i, sets i).indicator Q x| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg c)
    _ ≤ |c| * ∫ x, ∑ i : Fin 6, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono unionIntegrable.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 6, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 6, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 6 * K := by simp

/-- Actual one-C-atom source L1 and coefficient-one weak-velocity UNION gain.
The original fixed tuple is arbitrary and the common threshold precedes all
test/support parameters. No selected pair, source-L1 or source-law premise is
assumed; each of the six actual pair gains is applied to its own positive test. -/
theorem integrable_and_abs_normalizedIntegral_le_velocity_union_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let source := retainedFixedBottomKernel schedule presentations epsilon fixed
    Integrable ((event p (epsilon ^ upsilon)).indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, (event p (epsilon ^ upsilon)).indicator Q state ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1) := by
  classical
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let source := retainedFixedBottomKernel schedule presentations epsilon fixed
  let c := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let P := max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1))
  let Kball := (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  let Kcross := (2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
    (HardSphere.collisionSphereMeasure d Set.univ).toReal
  have six_le : (6 : ℝ) ≤ thresholdCoefficient d tau := le_max_left _ _
  have one_le : (1 : ℝ) ≤ thresholdCoefficient d tau := (by norm_num : (1 : ℝ) ≤ 6).trans six_le
  have ball_le : Kball ≤ thresholdCoefficient d tau :=
    (le_max_left Kball Kcross).trans (le_max_right 6 _)
  have cross_le : Kcross ≤ thresholdCoefficient d tau :=
    (le_max_right Kball Kcross).trans (le_max_right 6 _)
  have smallBall : epsilon ≤ Real.exp (-(max 1 Kball)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le ball_le)))
  have smallCross : epsilon ≤ Real.exp (-(max 1 Kcross)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le cross_le)))
  have logarithm : Real.log epsilon ≤ -thresholdCoefficient d tau :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have six_le_L : (6 : ℝ) ≤ L := six_le.trans
    ((by linarith : thresholdCoefficient d tau ≤ -Real.log epsilon).trans (neg_le_abs _))
  have one_le_L : (1 : ℝ) ≤ L := (by norm_num : (1 : ℝ) ≤ 6).trans six_le_L
  have positiveL : 0 < L := zero_lt_one.trans_le one_le_L
  let q : Fin 6 → Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun i => (pairEvent p (epsilon ^ upsilon) i).indicator (fun state => |Q state|)
  have measurableq (i : Fin 6) : Measurable (q i) :=
    hQ.abs.indicator (measurableSet_pairEvent p (epsilon ^ upsilon) i)
  have boundq (i : Fin 6) (state) : |q i state| ≤ B := by
    by_cases member : state ∈ pairEvent p (epsilon ^ upsilon) i
    · simpa only [q, Set.indicator_of_mem member, abs_abs] using bound state
    · simpa only [q, Set.indicator_of_notMem member, abs_zero] using hB
  have supportq (i : Fin 6) (state) (nonzero : q i state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cx ∧ ‖(state.1 edge).2‖ ≤ L ^ Cv) ∧
      state ∈ pairEvent p (epsilon ^ upsilon) i := by
    have member : state ∈ pairEvent p (epsilon ^ upsilon) i := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have original : Q state ≠ 0 := by
      intro zero
      apply nonzero
      simp only [q, Set.indicator_of_mem member, zero, abs_zero]
    exact ⟨(support state original).1, (support state original).2, member⟩
  have incoming := ActualIncomingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_incoming_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 0) (measurableq 0) B hB (boundq 0) (supportq 0)
  have firstSerial := ActualFirstSerialVelocityLogGain.integrable_and_abs_normalizedIntegral_le_first_serial_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hC
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 1) (measurableq 1) B hB (boundq 1) (supportq 1)
  have firstCross := ActualCrossVelocityLogGain.integrable_and_abs_normalizedIntegral_le_cross_velocity_log
    hd schedule hpath presentations one bottom_shape fixed_shape hC
    layers tau he smallCross upsilon hupsilon fixed Cx Cv centers
    (q 2) (measurableq 2) B hB (boundq 2) (supportq 2)
  have secondCross := ActualSecondCrossVelocityLogGain.integrable_and_abs_normalizedIntegral_le_second_cross_velocity_log
    hd schedule hpath presentations one bottom_shape fixed_shape hC
    layers tau he smallCross upsilon hupsilon fixed Cx Cv centers
    (q 3) (measurableq 3) B hB (boundq 3) (supportq 3)
  have secondSerial := ActualSecondSerialVelocityLogGain.integrable_and_abs_normalizedIntegral_le_second_serial_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hC
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 4) (measurableq 4) B hB (boundq 4) (supportq 4)
  have outgoing := ActualRemainingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_outgoing_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 5) (measurableq 5) B hB (boundq 5) (supportq 5)
  have incomingExponent : (1 : ℝ) ≤ P := le_max_left _ _
  have serialExponent : (d : ℝ) * Cv + 1 ≤ P :=
    (le_max_left ((d : ℝ) * Cv + 1) (2 * Cv + 1)).trans (le_max_right 1 _)
  have crossExponent : 2 * Cv + 1 ≤ P :=
    (le_max_right ((d : ℝ) * Cv + 1) (2 * Cv + 1)).trans (le_max_right 1 _)
  have incomingPower : epsilon ^ upsilon * B * L ≤ epsilon ^ upsilon * B * L ^ P := by
    simpa only [Real.rpow_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_L incomingExponent)
        (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have serialPower : epsilon ^ upsilon * B * L ^ ((d : ℝ) * Cv + 1) ≤
      epsilon ^ upsilon * B * L ^ P :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_L serialExponent)
      (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have crossPower : epsilon ^ upsilon * B * L ^ (2 * Cv + 1) ≤
      epsilon ^ upsilon * B * L ^ P :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_L crossExponent)
      (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have pairBounds (i : Fin 6) : Integrable (q i) source ∧
      |c * ∫ state, q i state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    fin_cases i
    · exact ⟨incoming.1, incoming.2.trans incomingPower⟩
    · exact ⟨firstSerial.1, firstSerial.2.trans serialPower⟩
    · exact ⟨firstCross.1, firstCross.2.trans crossPower⟩
    · exact ⟨secondCross.1, secondCross.2.trans crossPower⟩
    · exact ⟨secondSerial.1, secondSerial.2.trans serialPower⟩
    · exact ⟨outgoing.1, outgoing.2.trans incomingPower⟩
  have unionBound := integrable_union_and_abs_scaled_integral_le source
    (pairEvent p (epsilon ^ upsilon)) (measurableSet_pairEvent p (epsilon ^ upsilon))
    Q hQ c (epsilon ^ upsilon * B * L ^ P) pairBounds
  refine ⟨unionBound.1, unionBound.2.trans ?_⟩
  calc
    6 * (epsilon ^ upsilon * B * L ^ P) = (epsilon ^ upsilon * B * L ^ P) * 6 := by ring
    _ ≤ (epsilon ^ upsilon * B * L ^ P) * L :=
      mul_le_mul_of_nonneg_left six_le_L
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
          (Real.rpow_nonneg positiveL.le P))
    _ = epsilon ^ upsilon * B * L ^ (P + 1) := by
      rw [Real.rpow_add positiveL, Real.rpow_one]
      ring

end

end Boltzmann.Molecule.ActualWeakVelocityUnionGain
