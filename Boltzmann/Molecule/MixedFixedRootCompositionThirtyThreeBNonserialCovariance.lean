module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialKernel

/-!
# Exact Galilean covariance and fixed-tuple readback of the nonserial kernel

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed Case 3, printed
pp. 81–82, (9.42)–(9.45), and Definition 7.3 (printed pp. 64–65): a common
translation of every edge phase, every atom clock kept, is the Galilean change
of frame in the associated variables.

For a nonserial geometry `g`, at EVERY epsilon, every ordered boundary pair and
every offset:

* `NonserialGeometry.kernel_shift`: translating the boundary pair translates
  the kernel, `κ (t + g, β + g) = (κ (t, β)).map (stateShift g)`; hence
  `NonserialGeometry.lintegral_kernel_shift` for every test (no measurability).
  Every building block is covariant or invariant: the true image
  (`mem_nonserialImage_shift`), the chosen inverse (`nonserialInverse_shift`),
  the residual Jacobian (`fderiv_nonserialResidual_shift`), the inverse clock
  power, both inverse relative speeds (`imageWeight_shift`), the fixed-frame
  joints (`fixedFrameJoints_shift`), the two-atom decoder
  (`terminalPairDecoder_shift`) and the raw hemisphere branches;
* `NonserialGeometry.kernel_congr`: the kernel at a pair charges only leaf
  states whose restricted fixed phases are `(g.chart d).symm pair`
  (`NonserialGeometry.ae_restrict_eq`), by the existing literal readback of the
  decoded fixed tuple on the true image; so its integrals of two tests agreeing
  on those states coincide (no measurability).

## Nonclaims

No source law, density identity, fiber law or estimate is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory ProbabilityTheory HardSphere Section14RootPhaseShift
open NativeTerminalPositionJointInverse OriginalNonserialCCJointParameterSource
open OriginalNonserialCCRawHemispherePartition
open OpposedCCJointPairSource NativeTwoPartnerFixedFrameSource NativeTerminalPositionMap
open HardSphere.NativePositionResidualDerivative ActualNativeFreeSpine FixedTopContactSurface
open SlotZeroOutputJoint NativePositionResidualReadback
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {d : ℕ}

/-! ## Weighted readout kernels: null sets and translation -/

section Generic

variable {α Ω S : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace S]

theorem weightedReadoutKernel_eq_zero_of_not_measurable (μ : Measure Ω) [SFinite μ]
    (weight : α → Ω → ℝ≥0∞) (readout : α × Ω → S)
    (h : ¬ (Measurable readout ∧ Measurable (Function.uncurry weight))) :
    weightedReadoutKernel μ weight readout = 0 := by
  by_cases hr : Measurable readout
  · have hw : ¬ Measurable (Function.uncurry weight) := fun hw => h ⟨hr, hw⟩
    unfold weightedReadoutKernel
    rw [Kernel.withDensity_of_not_measurable _ hw, Kernel.prod_zero]
    ext1 a
    rw [Kernel.map_apply _ hr, Kernel.zero_apply, Measure.map_zero, Kernel.zero_apply]
  · unfold weightedReadoutKernel
    exact Kernel.map_of_not_measurable _ hr

/-- A weighted readout kernel gives no mass to a measurable set that the readout
avoids wherever the weight is nonzero. -/
theorem weightedReadoutKernel_apply_eq_zero (μ : Measure Ω) [SFinite μ]
    (weight : α → Ω → ℝ≥0∞) (readout : α × Ω → S) (x : α) {T : Set S} (hT : MeasurableSet T)
    (avoid : ∀ ω, weight x ω ≠ 0 → readout (x, ω) ∉ T) :
    weightedReadoutKernel μ weight readout x T = 0 := by
  by_cases h : Measurable readout ∧ Measurable (Function.uncurry weight)
  · have law := lintegral_weightedReadoutKernel μ h.2 h.1
      (measurable_const.indicator hT : Measurable (T.indicator fun _ => (1 : ℝ≥0∞))) x
    rw [lintegral_indicator_const hT, one_mul] at law
    rw [law]
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    by_cases hw : weight x ω = 0
    · rw [hw, zero_mul]
    · rw [Set.indicator_of_notMem (avoid ω hw), mul_zero]
  · rw [weightedReadoutKernel_eq_zero_of_not_measurable μ weight readout h, Kernel.zero_apply,
      Measure.coe_zero, Pi.zero_apply]

/-- Pointwise covariance of the weight and the readout gives covariance of the
kernel. -/
theorem weightedReadoutKernel_map (μ : Measure Ω) [SFinite μ] (weight : α → Ω → ℝ≥0∞)
    (readout : α × Ω → S) {σ : S → S} (hσ : Measurable σ) {x x' : α}
    (sameWeight : ∀ ω, weight x' ω = weight x ω)
    (shifted : ∀ ω, readout (x', ω) = σ (readout (x, ω))) :
    weightedReadoutKernel μ weight readout x' =
      (weightedReadoutKernel μ weight readout x).map σ := by
  by_cases h : Measurable readout ∧ Measurable (Function.uncurry weight)
  · ext T hT
    rw [Measure.map_apply hσ hT]
    have left := lintegral_weightedReadoutKernel μ h.2 h.1
      (measurable_const.indicator hT : Measurable (T.indicator fun _ => (1 : ℝ≥0∞))) x'
    have right := lintegral_weightedReadoutKernel μ h.2 h.1
      (measurable_const.indicator (hσ hT) :
        Measurable ((σ ⁻¹' T).indicator fun _ => (1 : ℝ≥0∞))) x
    rw [lintegral_indicator_const hT, one_mul] at left
    rw [lintegral_indicator_const (hσ hT), one_mul] at right
    rw [left, right]
    refine lintegral_congr fun ω => ?_
    rw [sameWeight, shifted]
    rfl
  · rw [weightedReadoutKernel_eq_zero_of_not_measurable μ weight readout h, Kernel.zero_apply,
      Kernel.zero_apply, Measure.map_zero]

end Generic

/-- The common phase translation as a measurable equivalence. -/
def stateShiftEquiv {M : RawIncidence} (offset : PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ Definition73AllEdgeRealAssociatedVariables d M where
  toFun := stateShift offset
  invFun := stateShift (-offset)
  left_inv := stateShift_neg offset
  right_inv state := by simpa only [neg_neg] using stateShift_neg (-offset) state
  measurable_toFun := measurable_stateShift offset
  measurable_invFun := measurable_stateShift (-offset)

/-! ## Covariance of the building blocks -/

section Blocks

variable {refF refG : CollisionNormal d}

theorem imageWeight_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : Parameters refF refG) (x : Position d) :
    imageWeight epsilon n0 refF refG (parameterShift offset p, x + offset.1) =
      imageWeight epsilon n0 refF refG (p, x) := by
  by_cases hq : (p, x) ∈ nonserialImage epsilon n0 refF refG
  · have hq' := (mem_nonserialImage_shift epsilon n0 offset (p, x)).mpr hq
    rw [imageWeight, Set.indicator_of_mem hq', Set.indicator_of_mem hq]
    unfold nonserialJacobian
    rw [nonserialInverse_shift, fderiv_nonserialResidual_shift]
    have speedF : ‖nonserialInverse epsilon n0 refF refG (p, x) + offset.2 -
        (parameterShift offset p, x + offset.1).1.1.2‖ =
        ‖nonserialInverse epsilon n0 refF refG (p, x) - (p, x).1.1.2‖ := by
      show ‖_ + offset.2 - (p.1.2 + offset.2)‖ = _
      rw [add_sub_add_right_eq_sub]
    have speedG : ‖(parameterShift offset p, x + offset.1).1.2.2.1 -
        (nonserialInverse epsilon n0 refF refG (p, x) + offset.2)‖ =
        ‖(p, x).1.2.2.1 - nonserialInverse epsilon n0 refF refG (p, x)‖ := by
      show ‖p.2.2.1 + offset.2 - (_ + offset.2)‖ = _
      rw [add_sub_add_right_eq_sub]
    rw [speedF, speedG]
    rfl
  · have hq' : (parameterShift offset p, x + offset.1) ∉ nonserialImage epsilon n0 refF refG :=
      fun h => hq ((mem_nonserialImage_shift epsilon n0 offset (p, x)).mp h)
    rw [imageWeight, Set.indicator_of_notMem hq', Set.indicator_of_notMem hq]

theorem nonserialFrame_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : Parameters refF refG) (x : Position d) (fluxes : ℝ × ℝ) :
    nonserialFrame epsilon n0 refF refG (parameterShift offset p, x + offset.1) fluxes =
      ((nonserialFrame epsilon n0 refF refG (p, x) fluxes).1 + offset,
        (nonserialFrame epsilon n0 refF refG (p, x) fluxes).2) := by
  unfold nonserialFrame
  rw [nonserialInverse_shift]
  simp only [parameterShift, Prod.snd_add, add_sub_add_right_eq_sub]

/-- The output joint at a translated anchor with a flux along its normal. -/
theorem outputJoint_shift_flux (epsilon : ℝ) (anchor offset : PhasePoint d) (time : ℝ)
    (omega : CollisionNormal d) (s : ℝ) (u : Velocity d) :
    outputJoint epsilon (anchor + offset) time omega
        ((anchor + offset).2 + s • (omega : Velocity d) + u)
        ((anchor + offset).2 + s • (omega : Velocity d)) =
      jointShift offset (outputJoint epsilon anchor time omega
        (anchor.2 + s • (omega : Velocity d) + u) (anchor.2 + s • (omega : Velocity d))) := by
  rw [← outputJoint_shift]
  have first : (anchor + offset).2 + s • (omega : Velocity d) + u =
      anchor.2 + s • (omega : Velocity d) + u + offset.2 := by
    rw [Prod.snd_add]
    abel
  have second : (anchor + offset).2 + s • (omega : Velocity d) =
      anchor.2 + s • (omega : Velocity d) + offset.2 := by
    rw [Prod.snd_add]
    abel
  rw [first, second]

/-- **The fixed-frame joints are translated** by a translation of the initial
phase. -/
theorem fixedFrameJoints_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : FixedFrameParameters refF refG) :
    fixedFrameJoints epsilon n0 refF refG (p.1 + offset, p.2) =
      (jointShift offset (fixedFrameJoints epsilon n0 refF refG p).1,
        jointShift offset (fixedFrameJoints epsilon n0 refF refG p).2) := by
  simp only [fixedFrameJoints]
  rw [outputJoint_shift_flux, jointShift_snd_fst_snd, outputJoint_shift_flux]

theorem branchReadout_shift {S : Type*} (epsilon : ℝ) (n0 : CollisionNormal d)
    (decode : ContactJoint d × ContactJoint d → S) (σ : PhasePoint d → S → S)
    (decodeShift : ∀ (offset : PhasePoint d) (first second : ContactJoint d),
      decode (jointShift offset first, jointShift offset second) = σ offset (decode (first, second)))
    (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) (ω : NonserialParameter refF refG) :
    branchReadout epsilon n0 refF refG decode ((pair.1 + offset, pair.2 + offset), ω) =
      σ offset (branchReadout epsilon n0 refF refG decode (pair, ω)) := by
  have frame : nonserialFrame epsilon n0 refF refG
      (nonserialPoint (pair.1 + offset, pair.2 + offset) ω) ω.2.2 =
      ((nonserialFrame epsilon n0 refF refG (nonserialPoint pair ω) ω.2.2).1 + offset,
        (nonserialFrame epsilon n0 refF refG (nonserialPoint pair ω) ω.2.2).2) :=
    nonserialFrame_shift epsilon n0 offset (pair.1, ω.1, pair.2.2, ω.2.1) pair.2.1 ω.2.2
  show decode (fixedFrameJoints epsilon n0 refF refG (nonserialFrame epsilon n0 refF refG
      (nonserialPoint (pair.1 + offset, pair.2 + offset) ω) ω.2.2)) =
    σ offset (decode (fixedFrameJoints epsilon n0 refF refG
      (nonserialFrame epsilon n0 refF refG (nonserialPoint pair ω) ω.2.2)))
  rw [frame, fixedFrameJoints_shift, decodeShift]

theorem branchWeight_shift {S : Type*} (epsilon : ℝ) (n0 : CollisionNormal d) (branch : Set S)
    (decode : ContactJoint d × ContactJoint d → S) (σ : PhasePoint d → S → S)
    (decodeShift : ∀ (offset : PhasePoint d) (first second : ContactJoint d),
      decode (jointShift offset first, jointShift offset second) = σ offset (decode (first, second)))
    (branchShift : ∀ (offset : PhasePoint d) (s : S), σ offset s ∈ branch ↔ s ∈ branch)
    (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) (ω : NonserialParameter refF refG) :
    branchWeight epsilon n0 refF refG branch decode (pair.1 + offset, pair.2 + offset) ω =
      branchWeight epsilon n0 refF refG branch decode pair ω := by
  have point : imageWeight epsilon n0 refF refG
      (nonserialPoint (pair.1 + offset, pair.2 + offset) ω) =
      imageWeight epsilon n0 refF refG (nonserialPoint pair ω) :=
    imageWeight_shift epsilon n0 offset (pair.1, ω.1, pair.2.2, ω.2.1) pair.2.1
  have readout := branchReadout_shift epsilon n0 decode σ decodeShift offset pair ω
  have indicator : branch.indicator (fun _ => (1 : ℝ≥0∞))
      (σ offset (branchReadout epsilon n0 refF refG decode (pair, ω))) =
      branch.indicator (fun _ => (1 : ℝ≥0∞)) (branchReadout epsilon n0 refF refG decode (pair, ω)) := by
    by_cases h : branchReadout epsilon n0 refF refG decode (pair, ω) ∈ branch
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((branchShift offset _).mpr h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h ((branchShift offset _).mp h'))]
  unfold branchWeight
  rw [point, readout, indicator]

end Blocks

/-! ## The nonserial kernel -/

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

theorem decode_shift (g : NonserialGeometry L lwf) (offset : PhasePoint d)
    (first second : ContactJoint d) :
    g.decode d (jointShift offset first, jointShift offset second) =
      stateShift offset (g.decode d (first, second)) :=
  terminalPairDecoder_shift L lwf g.F g.G g.different g.exhaustive g.presentations g.bond
    g.bondForm g.uniqueBond g.secondBond g.noEmpty (canonicalSchedule lwf) offset first second

theorem stateShift_mem_branch (g : NonserialGeometry L lwf) (n0 : CollisionNormal d)
    (choice : Bool × Bool) (offset : PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    stateShift offset state ∈ g.branch n0 choice ↔ state ∈ g.branch n0 choice := by
  simp only [branch, rawHemisphereBranch, Set.mem_ofPred_eq, stateShift, Prod.snd_add,
    add_sub_add_right_eq_sub]

theorem choiceKernel_shift (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d) (choice : Bool × Bool) (offset : PhasePoint d)
    (pair : PhasePoint d × PhasePoint d) :
    g.choiceKernel d epsilon n0 choice (pair.1 + offset, pair.2 + offset) =
      (g.choiceKernel d epsilon n0 choice pair).map (stateShift offset) := by
  unfold choiceKernel branchKernel
  exact weightedReadoutKernel_map _ _ _ (measurable_stateShift offset)
    (fun ω => branchWeight_shift epsilon n0 (g.branch n0 choice) (g.decode d) stateShift
      g.decode_shift (g.stateShift_mem_branch n0 choice) offset pair ω)
    (fun ω => branchReadout_shift epsilon n0 (g.decode d) stateShift g.decode_shift offset pair ω)

theorem kernelAt_shift (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d) (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) :
    g.kernelAt d epsilon n0 (pair.1 + offset, pair.2 + offset) =
      (g.kernelAt d epsilon n0 pair).map (stateShift offset) := by
  unfold kernelAt
  rw [Kernel.add_apply, Kernel.add_apply, Kernel.add_apply, Kernel.add_apply, Kernel.add_apply,
    Kernel.add_apply, g.choiceKernel_shift, g.choiceKernel_shift, g.choiceKernel_shift,
    g.choiceKernel_shift, Measure.map_add _ _ (measurable_stateShift offset),
    Measure.map_add _ _ (measurable_stateShift offset),
    Measure.map_add _ _ (measurable_stateShift offset)]

/-- **Exact Galilean covariance of the kernel**: translating the ordered
boundary pair translates the kernel, at every pair, offset and epsilon. -/
theorem kernel_shift (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (offset t beta : PhasePoint d) :
    g.kernel d epsilon (t + offset, beta + offset) =
      (g.kernel d epsilon (t, beta)).map (stateShift offset) := by
  by_cases h : Nonempty (CollisionNormal d)
  · rw [g.kernel_eq_kernelAt d epsilon h]
    exact g.kernelAt_shift d epsilon _ offset (t, beta)
  · rw [g.kernel_of_isEmpty d epsilon h, Kernel.zero_apply, Kernel.zero_apply, Measure.map_zero]

/-- **Exact Galilean covariance, integrated**, for every test. -/
theorem lintegral_kernel_shift (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (offset t beta : PhasePoint d)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞) :
    ∫⁻ state, P (stateShift offset state) ∂g.kernel d epsilon (t, beta) =
      ∫⁻ state, P state ∂g.kernel d epsilon (t + offset, beta + offset) := by
  rw [g.kernel_shift d epsilon offset t beta]
  exact (lintegral_map_equiv P (stateShiftEquiv offset)).symm

/-! ## Fixed-tuple readback -/

/-- On the true image the decoded state reads back the boundary pair as its
fixed tuple. -/
theorem restrict_branchReadout (g : NonserialGeometry L lwf) {d : ℕ} (epsilon : ℝ)
    (n0 refF refG : CollisionNormal d) (pair : PhasePoint d × PhasePoint d)
    (ω : NonserialParameter refF refG)
    (mem : nonserialPoint pair ω ∈ nonserialImage epsilon n0 refF refG) :
    definition73RestrictFixedPhase d L.incidence
        (branchReadout epsilon n0 refF refG (g.decode d) (pair, ω)).1 = (g.chart d).symm pair := by
  have read := OriginalNonserialCCFixedFrameBoundaryReadback.restrictFixedPhase_decoded_eq_terminalPosition_chart
    L lwf g.F g.G g.different g.exhaustive g.presentations g.bond g.bondForm g.uniqueBond
    g.firstBond g.secondBond g.fixed_shape g.noEmpty (canonicalSchedule lwf) epsilon n0 refF refG
    pair.1 ω.1.1 ω.1.2 (nonserialInverse epsilon n0 refF refG (nonserialPoint pair ω)) pair.2.2
    ω.2.1.1 ω.2.1.2 ω.2.2.1 ω.2.2.2
  have position : terminalPositionMap n0 refF refG epsilon ω.1.1 ω.1.2 pair.1 pair.2.2
      ((ω.2.1.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((ω.2.1.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
      (nonserialInverse epsilon n0 refF refG (nonserialPoint pair ω)) = pair.2.1 :=
    (nonserialInverse_spec epsilon n0 mem).2
  rw [position] at read
  exact read

theorem measurableSet_restrict_ne (g : NonserialGeometry L lwf) (d : ℕ)
    (pair : PhasePoint d × PhasePoint d) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      definition73RestrictFixedPhase d L.incidence state.1 ≠ (g.chart d).symm pair} :=
  (measurableSet_singleton ((g.chart d).symm pair)).compl.preimage
    ((measurable_definition73RestrictFixedPhase d L.incidence).comp measurable_fst)

theorem choiceKernel_restrict_ne (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d) (choice : Bool × Bool) (pair : PhasePoint d × PhasePoint d) :
    g.choiceKernel d epsilon n0 choice pair
      {state | definition73RestrictFixedPhase d L.incidence state.1 ≠ (g.chart d).symm pair} = 0 := by
  unfold choiceKernel branchKernel
  refine weightedReadoutKernel_apply_eq_zero _ _ _ pair (g.measurableSet_restrict_ne d pair) ?_
  intro ω nonzero
  have mem : nonserialPoint pair ω ∈
      nonserialImage epsilon n0 (refFAt n0 choice) (refGAt n0 choice) := by
    by_contra outside
    apply nonzero
    unfold branchWeight
    rw [imageWeight, Set.indicator_of_notMem outside, zero_mul, mul_zero]
  intro different
  exact different (g.restrict_branchReadout epsilon n0 _ _ pair ω mem)

/-- **The kernel charges only the prescribed fixed tuple.** -/
theorem kernel_restrict_ne (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    g.kernel d epsilon pair
      {state | definition73RestrictFixedPhase d L.incidence state.1 ≠ (g.chart d).symm pair} = 0 := by
  by_cases h : Nonempty (CollisionNormal d)
  · rw [g.kernel_eq_kernelAt d epsilon h]
    unfold kernelAt
    rw [Kernel.add_apply, Kernel.add_apply, Kernel.add_apply, Measure.add_apply,
      Measure.add_apply, Measure.add_apply, g.choiceKernel_restrict_ne, g.choiceKernel_restrict_ne,
      g.choiceKernel_restrict_ne, g.choiceKernel_restrict_ne, add_zero, add_zero]
  · rw [g.kernel_of_isEmpty d epsilon h, Kernel.zero_apply, Measure.coe_zero, Pi.zero_apply]

theorem ae_restrict_eq (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    ∀ᵐ state ∂g.kernel d epsilon pair,
      definition73RestrictFixedPhase d L.incidence state.1 = (g.chart d).symm pair :=
  ae_iff.mpr (g.kernel_restrict_ne d epsilon pair)

/-- **Fixed-tuple readback**: two tests agreeing on every leaf state whose
restricted fixed phases are `(g.chart d).symm pair` have the same kernel
integral at `pair`. -/
theorem kernel_congr (g : NonserialGeometry L lwf) {d : ℕ} (epsilon : ℝ)
    (pair : PhasePoint d × PhasePoint d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      definition73RestrictFixedPhase d L.incidence state.1 = (g.chart d).symm pair →
        P state = P' state) :
    ∫⁻ state, P state ∂g.kernel d epsilon pair = ∫⁻ state, P' state ∂g.kernel d epsilon pair :=
  lintegral_congr_ae ((g.ae_restrict_eq d epsilon pair).mono fun state reads => same state reads)

end NonserialGeometry

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
