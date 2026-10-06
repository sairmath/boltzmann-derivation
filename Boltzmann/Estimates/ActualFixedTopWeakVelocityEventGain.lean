module

public import Boltzmann.Estimates.ActualWeakVelocityUnionGain
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.Molecule.ActualOCompositeWeakEvent
public import Boltzmann.Estimates.ActualOneFixedTopRelativeVelocityLogGain
public import Boltzmann.Estimates.ActualOneFixedTopSerialVelocityLogGain
public import Boltzmann.Estimates.ActualOneFixedTopCrossVelocityLogGain
public import Boltzmann.Molecule.ActualFixedTopVelocityPairSupport
public import Boltzmann.Estimates.ActualOneFixedTopSecondSerialVelocityLogGain
public import Boltzmann.Estimates.ActualOneFixedTopSecondCrossVelocityLogGain
public import Boltzmann.Estimates.ActualOneFixedTopRemainingVelocityLogGain

/-!
# Original weak-velocity events on every actual fixed-top source


Locked Proposition 9.2(1), (9.14)--(9.15) and (9.21), complete printed
pages 75--78. The close pair is an existential over DISTINCT ORIGINAL
incident edges, and may vary with the state. Genuine presentations give
the finite coverage; no globally selected pair or full-component premise
is introduced. The original signed Q, D, all phase boxes, normalization
and retained-fixed-TOP source are unchanged.

For C, the six positive pair indicators times abs Q dominate the SAME
original-event restriction. The six actual pair gains derive L1 before
the finite sum estimate. The complete maximum of real exponents handles
negative Cv; L>=6 absorbs the sum with one further logarithmic power.

For O, the two unordered serial pairs are literally excluded. All four
remaining coordinate gaps agree with the top-relative gap under the
actual source at EVERY fixed tuple. A measurable top-relative cutoff
therefore preserves the original-event restricted test source-AE. The
existing relative estimate gives epsilon^upsilon*B*L without a sum loss.
Only original-event inclusion in the coordinate cover is needed; no
equality of original events, extra slot distinctness or fullness is assumed.

Thresholds depend only on d and fixed tau before free upsilon, fixed
tuples, real Cx/Cv, centers, Q and B vary. No source-L1/finite-source,
fixed-speed, contact/source law, ambient-AE trace or own-norm premise
is supplied. These are literal velocity-event estimates, not the whole
composite (9.14), profile/fiber laws, unrestricted Delta or full P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopWeakVelocityEventGain

open MeasureTheory RetainedFixedTopDisintegration
open ActualWeakVelocityUnionGain

noncomputable section

private theorem integrable_event_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (measurableE : MeasurableSet E) (sets : Fin 6 → Set α)
    (covered : E ⊆ ⋃ i, sets i)
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((sets i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (sets i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable (E.indicator Q) μ ∧
      |c * ∫ x, E.indicator Q x ∂μ| ≤ 6 * K := by
  classical
  let q : Fin 6 → α → ℝ := fun i => (sets i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 6) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ sets i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 6, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |E.indicator Q x| ≤ ∑ i : Fin 6, q i x := by
    by_cases member : x ∈ E
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (covered member)
      calc
        _ = q i x := by simp only [q, Set.indicator_of_mem member, Set.indicator_of_mem hi]
        _ ≤ _ := Finset.single_le_sum (fun j _ => nonnegative j x) (Finset.mem_univ i)
    · simpa only [Set.indicator_of_notMem member, abs_zero] using
        Finset.sum_nonneg (fun i _ => nonnegative i x)
  have unionIntegrable : Integrable (E.indicator Q) μ :=
    sumIntegrable.mono'
      (measurableQ.indicator measurableE).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using domination x))
  refine ⟨unionIntegrable, ?_⟩
  calc
    _ = |c| * |∫ x, E.indicator Q x ∂μ| := abs_mul _ _
    _ ≤ |c| * ∫ x, |E.indicator Q x| ∂μ :=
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

/-- Actual one-C-atom source L1 and coefficient-one ORIGINAL weak-event gain.
The original fixed tuple is arbitrary and the common threshold precedes all
test/support parameters. No selected pair, source-L1 or source-law premise is
assumed; each of the six actual pair gains is applied to its own positive test. -/
theorem integrable_and_abs_normalizedIntegral_le_C_weak_velocity_event_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualWeakVelocityUnionGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Integrable ((OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon)).indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, (OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon)).indicator Q state
          ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1) := by
  classical
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let c := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let P := max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1))
  let Kball := (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal
  let Kcross := (2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) *
    (HardSphere.collisionSphereMeasure d Set.univ).toReal
  have six_le : (6 : ℝ) ≤ ActualWeakVelocityUnionGain.thresholdCoefficient d tau := le_max_left _ _
  have one_le : (1 : ℝ) ≤ ActualWeakVelocityUnionGain.thresholdCoefficient d tau := (by norm_num : (1 : ℝ) ≤ 6).trans six_le
  have ball_le : Kball ≤ ActualWeakVelocityUnionGain.thresholdCoefficient d tau :=
    (le_max_left Kball Kcross).trans (le_max_right 6 _)
  have cross_le : Kcross ≤ ActualWeakVelocityUnionGain.thresholdCoefficient d tau :=
    (le_max_right Kball Kcross).trans (le_max_right 6 _)
  have smallBall : epsilon ≤ Real.exp (-(max 1 Kball)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le ball_le)))
  have smallCross : epsilon ≤ Real.exp (-(max 1 Kcross)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le cross_le)))
  have logarithm : Real.log epsilon ≤ -ActualWeakVelocityUnionGain.thresholdCoefficient d tau :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have six_le_L : (6 : ℝ) ≤ L := six_le.trans
    ((by linarith : ActualWeakVelocityUnionGain.thresholdCoefficient d tau ≤ -Real.log epsilon).trans (neg_le_abs _))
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
  have incoming := ActualOneFixedTopRemainingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_bottom_relative_velocity_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 0) (measurableq 0) B hB (boundq 0) (supportq 0)
  have firstSerial := ActualOneFixedTopSerialVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_serial_velocity_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 1) (measurableq 1) B hB (boundq 1) (fun state nonzero =>
      ⟨(supportq 1 state nonzero).1, (supportq 1 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 1 state nonzero).2.2⟩)
  have firstCross := ActualOneFixedTopSecondCrossVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_second_cross_velocity_log
    hd schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallCross upsilon hupsilon fixed Cx Cv centers
    (q 2) (measurableq 2) B hB (boundq 2) (fun state nonzero =>
      ⟨(supportq 2 state nonzero).1, (supportq 2 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 2 state nonzero).2.2⟩)
  have secondCross := ActualOneFixedTopCrossVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_cross_velocity_log
    hd schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallCross upsilon hupsilon fixed Cx Cv centers
    (q 3) (measurableq 3) B hB (boundq 3) (fun state nonzero =>
      ⟨(supportq 3 state nonzero).1, (supportq 3 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 3 state nonzero).2.2⟩)
  have secondSerial := ActualOneFixedTopSecondSerialVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_second_serial_velocity_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallBall upsilon hupsilon fixed Cx Cv centers
    (q 4) (measurableq 4) B hB (boundq 4) (fun state nonzero =>
      ⟨(supportq 4 state nonzero).1, (supportq 4 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 4 state nonzero).2.2⟩)
  have outgoing := ActualOneFixedTopRelativeVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_relative_velocity_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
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
  have covered :
      OriginalWeakVelocityEvent.event (d := d) (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
          (epsilon ^ upsilon) ⊆ ⋃ i : Fin 6, pairEvent p (epsilon ^ upsilon) i := by
    intro state member
    apply Set.mem_iUnion.mpr
    rcases OriginalWeakVelocityEvent.mem_event_implies_six_pairs p
        (epsilon ^ upsilon) state member with close | close | close | close | close | close
    · exact ⟨0, close⟩
    · exact ⟨1, close⟩
    · exact ⟨2, close⟩
    · exact ⟨3, close⟩
    · exact ⟨4, close⟩
    · exact ⟨5, close⟩
  have unionBound := integrable_event_and_abs_scaled_integral_le source
    (OriginalWeakVelocityEvent.event (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      (epsilon ^ upsilon))
    (OriginalWeakVelocityEvent.measurableSet_event _ _)
    (pairEvent p (epsilon ^ upsilon)) covered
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

private theorem legal_velocity_pair_implies_four
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (r : ℝ)
    (member : ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r) :
    ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.bottomEdgeAtSlot 1)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 1)).2 - (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r ∨
    ‖(state.1 (p.topEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r := by
  classical
  obtain ⟨edge, edge', incident, incident', legal, near⟩ := member
  obtain ⟨different, nonserial0, nonserial1⟩ := legal
  rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
    rfl | rfl | rfl | rfl <;>
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge' incident' with
      rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (different rfl)
    | exact False.elim (nonserial0 rfl)
    | exact False.elim (nonserial1 rfl)
    | exact False.elim (nonserial0 (Finset.pair_comm _ _))
    | exact False.elim (nonserial1 (Finset.pair_comm _ _))
    | exact Or.inl near
    | exact Or.inr (Or.inl near)
    | exact Or.inr (Or.inr (Or.inl near))
    | exact Or.inr (Or.inr (Or.inr near))
    | exact Or.inl ((norm_sub_rev _ _).le.trans near)
    | exact Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near))
    | exact Or.inr (Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near)))
    | exact Or.inr (Or.inr (Or.inr ((norm_sub_rev _ _).le.trans near)))

/-- The literal original O-legal existential event has the stronger relative
gain with no finite-sum loss. Both excluded unordered serial pairs remain
excluded, and all readback identities are derived under each actual source. -/
theorem integrable_and_abs_normalizedIntegral_le_O_weak_velocity_event_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let p := presentations atom
    let E : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon}
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Integrable (E.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, E.indicator Q state ∂source| ≤ epsilon ^ upsilon * B * |Real.log epsilon| := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let weak : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon}
  let selected := weak.indicator Q
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).2 -
      (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ epsilon ^ upsilon}
  let cutoff := target.indicator selected
  have measurableWeak : MeasurableSet weak := by
    simp only [weak, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).2 - (state.1 edge').2‖) from by fun_prop)
            measurable_const)))
  have measurableTarget : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurableSelected : Measurable selected := hQ.indicator measurableWeak
  have measurableCutoff : Measurable cutoff := measurableSelected.indicator measurableTarget
  have selectedBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |selected state| ≤ B := by
    by_cases member : state ∈ weak
    · simpa only [selected, Set.indicator_of_mem member] using bound state
    · simpa only [selected, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoffBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using selectedBound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have sourceEqual : cutoff =ᵐ[source] selected := by
    filter_upwards [ActualFixedTopVelocityPairSupport.retainedFixedTopKernel_ae_O_nonserial_velocity_pairs
      schedule hpath presentations he fixed atom hO] with state same
    by_cases zero : selected state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have weakMember : state ∈ weak := by
        by_contra outside
        exact zero (Set.indicator_of_notMem outside Q)
      have member : state ∈ target := by
        rcases legal_velocity_pair_implies_four p state (epsilon ^ upsilon) weakMember with
          bottom | firstCross | secondCross | top
        · exact same.2.2.symm.trans_le bottom
        · exact same.2.1.symm.trans_le ((norm_sub_rev _ _).le.trans firstCross)
        · exact same.1.symm.trans_le ((norm_sub_rev _ _).le.trans secondCross)
        · exact top
      exact Set.indicator_of_mem member selected
  have cutoffSupport (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 (p.topEdgeAtSlot 0)).2 -
        (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ epsilon ^ upsilon := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside selected)
    have selectedNonzero : selected state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    have weakMember : state ∈ weak := by
      by_contra outside
      exact selectedNonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [selected, Set.indicator_of_mem weakMember] using selectedNonzero
    exact ⟨(support state original).1, (support state original).2, member⟩
  have low := ActualOneFixedTopRelativeVelocityLogGain.integrable_and_abs_normalizedIntegral_le_top_relative_velocity_log
    hd schedule hpath presentations one top_shape fixed_shape layers tau he hsmall
    upsilon hupsilon fixed Cx Cv centers cutoff measurableCutoff B hB cutoffBound cutoffSupport
  have sameIntegral : (∫ state, cutoff state ∂source) =
      ∫ state, selected state ∂source := integral_congr_ae sourceEqual
  refine ⟨low.1.congr sourceEqual, ?_⟩
  change |definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source| ≤ _
  rw [← sameIntegral]
  exact low.2

end

end Boltzmann.Molecule.ActualFixedTopWeakVelocityEventGain
