module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialGeometry
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBKernel

/-!
# The explicit s-finite kernel of a nonserial `{33B}` leaf

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed Case 3, printed
pp. 81–82, (9.42)–(9.45), and Definition 7.3 (printed pp. 64–65).

For a nonserial geometry `g` this file builds the concrete kernel
`NonserialGeometry.kernel g d epsilon` from the ordered boundary pair (first
`F.top0`, second `G.bottom1`) to the leaf state. It is the sum over the four
raw hemisphere choices of weighted-readout kernels over the parameter space
`NonserialParameter` (both signed clocks, the two intrinsic reference spheres
and the two scalar fluxes, with the native product measure):

* the weight `branchWeight` is the literal product of the two radius factors
  `c * c`, the true-image indicator of the terminal-position family, the
  inverse clock-gap power, the inverse residual Jacobian, both inverse
  relative speeds (`imageWeight`), both scalar flux weights and the raw
  hemisphere-branch indicator of the decoded state;
* the readout `branchReadout` is the literal decoded state
  `terminalPairDecoder (fixedFrameJoints …)` of the existing theorem, at the
  shared velocity given by the inverse `nonserialInverse`.

`nonserialInverse` is chosen ONCE, independently of every test: on the
normalized parameter (initial phase moved to zero) it picks a preimage on the
true image; it is a right inverse on the true image for every epsilon
(`nonserialInverse_spec`), it commutes exactly with the common phase
translation (`nonserialInverse_shift`), and it agrees on the true image with
ANY left inverse on the separated domain (`eq_nonserialInverse`). Hence the
density built with it is the density built with any such inverse
(`nonserialDensity_congr_inverse`), in particular with the inverses of the
existing theorem, for every test.

Main results, for `2 ≤ d`, `0 < epsilon ≤ nonserialThreshold d` and every
measurable test `P` (measurability of the true image and of the inverse comes
from the existing theorem in that regime, `NonserialGeometry.regime`):

* `NonserialGeometry.lintegral_kernelAt`, `NonserialGeometry.lintegral_kernel`:
  the kernel integrates `P` to the explicit four-branch native density of the
  existing theorem with test `P` (`NonserialGeometry.density`, both radius
  factors kept, no normalization, the four target images not assumed
  disjoint);
* `NonserialGeometry.isSFiniteKernel_kernel`: s-finiteness (every epsilon).

## Nonclaims

No source law, marginal identity, fiber law, finiteness or estimate is claimed
here; the kernel is a representation of the existing explicit densities only,
and outside the stated regime nothing is asserted about its integrals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory ProbabilityTheory HardSphere Section14RootPhaseShift
open NativeTerminalPositionJointInverse OriginalNonserialCCJointParameterSource
open NativeJointBoundaryReordering OriginalNonserialCCRawHemispherePartition
open OpposedCCJointPairSource NativeTwoPartnerFixedFrameSource NativeTerminalPositionMap
open HardSphere.NativePositionResidualDerivative ActualNativeFreeSpine FixedTopContactSurface
open SlotZeroOutputJoint NativePositionResidualReadback
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {d : ℕ}

/-! ## The parameter space of one hemisphere branch -/

/-- Both signed clocks, the two intrinsic reference spheres and the two scalar
fluxes. -/
abbrev NonserialParameter (refF refG : CollisionNormal d) : Type :=
  (ℝ × ℝ) × ((Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
      Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) × (ℝ × ℝ))

/-- The native parameter measure: Lebesgue on the clocks and fluxes, the native
sphere measures on the reference spheres. -/
def nonserialParameterMeasure (refF refG : CollisionNormal d) :
    Measure (NonserialParameter refF refG) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
    ((((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere).prod
      ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ)))

instance sFinite_nonserialParameterMeasure (refF refG : CollisionNormal d) :
    SFinite (nonserialParameterMeasure refF refG) := by
  unfold nonserialParameterMeasure
  infer_instance

/-- The joint terminal-position parameter of a boundary pair and a branch
parameter: initial phase, clocks, terminal velocity, spheres; terminal
position. -/
def nonserialPoint {refF refG : CollisionNormal d} (pair : PhasePoint d × PhasePoint d)
    (ω : NonserialParameter refF refG) : Parameters refF refG × Position d :=
  ((pair.1, ω.1, pair.2.2, ω.2.1), pair.2.1)

/-! ## The separated domain, its true image and the chosen inverse -/

section Inverse

variable {refF refG : CollisionNormal d}

/-- The separated domain of the existing theorem at the dimension-only
tolerance. -/
def nonserialDomain (epsilon : ℝ) (refF refG : CollisionNormal d) :
    Set (Parameters refF refG × Velocity d) :=
  separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d) (nonserialDelta d) refF refG

/-- The true image of the separated domain under the terminal-position family. -/
def nonserialImage (epsilon : ℝ) (n0 refF refG : CollisionNormal d) :
    Set (Parameters refF refG × Position d) :=
  (fun q : Parameters refF refG × Velocity d =>
    (q.1, positionFamily epsilon n0 refF refG q.1 q.2)) '' nonserialDomain epsilon refF refG

theorem mem_nonserialImage_iff (epsilon : ℝ) (n0 : CollisionNormal d)
    (q : Parameters refF refG × Position d) :
    q ∈ nonserialImage epsilon n0 refF refG ↔
      ∃ v, (q.1, v) ∈ nonserialDomain epsilon refF refG ∧
        positionFamily epsilon n0 refF refG q.1 v = q.2 := by
  constructor
  · rintro ⟨⟨p, v⟩, hv, equal⟩
    subst equal
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, equal⟩
    exact ⟨(q.1, v), hv, Prod.ext rfl equal⟩

/-- The common phase translation of the parameters: initial phase translated,
terminal velocity translated by the velocity part, clocks and spheres kept. -/
def parameterShift (offset : PhasePoint d) (p : Parameters refF refG) : Parameters refF refG :=
  (p.1 + offset, p.2.1, p.2.2.1 + offset.2, p.2.2.2)

theorem parameterShift_neg (offset : PhasePoint d) (p : Parameters refF refG) :
    parameterShift offset (parameterShift (-offset) p) = p := by
  apply Prod.ext
  · show p.1 + -offset + offset = p.1
    exact neg_add_cancel_right p.1 offset
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · show p.2.2.1 + (-offset).2 + offset.2 = p.2.2.1
        rw [Prod.snd_neg]
        exact neg_add_cancel_right p.2.2.1 offset.2
      · rfl

theorem mem_nonserialDomain_shift (epsilon : ℝ) (offset : PhasePoint d)
    (p : Parameters refF refG) (v : Velocity d) :
    (parameterShift offset p, v + offset.2) ∈ nonserialDomain epsilon refF refG ↔
      (p, v) ∈ nonserialDomain epsilon refF refG := by
  simp only [nonserialDomain, separatedDomain, Set.mem_ofPred_eq, parameterShift, Prod.snd_add,
    add_sub_add_right_eq_sub]

theorem positionFamily_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : Parameters refF refG) (v : Velocity d) :
    positionFamily epsilon n0 refF refG (parameterShift offset p) (v + offset.2) =
      positionFamily epsilon n0 refF refG p v + offset.1 := by
  simp only [positionFamily, terminalPositionMap, parameterShift, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub]
  abel

/-- The true image is invariant under the common phase translation. -/
theorem mem_nonserialImage_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (q : Parameters refF refG × Position d) :
    (parameterShift offset q.1, q.2 + offset.1) ∈ nonserialImage epsilon n0 refF refG ↔
      q ∈ nonserialImage epsilon n0 refF refG := by
  rw [mem_nonserialImage_iff, mem_nonserialImage_iff]
  constructor
  · rintro ⟨v, hv, hx⟩
    refine ⟨v - offset.2, ?_, ?_⟩
    · have shifted := (mem_nonserialDomain_shift epsilon offset q.1 (v - offset.2)).mp
      rw [sub_add_cancel] at shifted
      exact shifted hv
    · have position := positionFamily_shift epsilon n0 offset q.1 (v - offset.2)
      rw [sub_add_cancel] at position
      exact add_right_cancel (position.symm.trans hx)
  · rintro ⟨v, hv, hx⟩
    refine ⟨v + offset.2, (mem_nonserialDomain_shift epsilon offset q.1 v).mpr hv, ?_⟩
    show positionFamily epsilon n0 refF refG (parameterShift offset q.1) (v + offset.2) =
      q.2 + offset.1
    rw [positionFamily_shift, hx]

/-- The normalized parameter: the initial phase moved to zero. -/
def normalPoint (q : Parameters refF refG × Position d) : Parameters refF refG × Position d :=
  (parameterShift (-q.1.1) q.1, q.2 + (-q.1.1).1)

theorem normalPoint_mem_iff (epsilon : ℝ) (n0 : CollisionNormal d)
    (q : Parameters refF refG × Position d) :
    normalPoint q ∈ nonserialImage epsilon n0 refF refG ↔
      q ∈ nonserialImage epsilon n0 refF refG :=
  mem_nonserialImage_shift epsilon n0 (-q.1.1) q

theorem normalPoint_shift (offset : PhasePoint d) (p : Parameters refF refG) (x : Position d) :
    normalPoint (parameterShift offset p, x + offset.1) = normalPoint (p, x) := by
  apply Prod.ext
  · apply Prod.ext
    · show p.1 + offset + -(p.1 + offset) = p.1 + -p.1
      rw [add_neg_cancel, add_neg_cancel]
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · show p.2.2.1 + offset.2 + (-(p.1 + offset)).2 = p.2.2.1 + (-p.1).2
          rw [Prod.snd_neg, Prod.snd_neg, Prod.snd_add]
          abel
        · rfl
  · show x + offset.1 + (-(p.1 + offset)).1 = x + (-p.1).1
    rw [Prod.fst_neg, Prod.fst_neg, Prod.fst_add]
    abel

open Classical in
/-- A preimage on the true image, at a parameter. -/
def baseInverse (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (q : Parameters refF refG × Position d) : Velocity d :=
  if h : ∃ v, (q.1, v) ∈ nonserialDomain epsilon refF refG ∧
      positionFamily epsilon n0 refF refG q.1 v = q.2 then h.choose else 0

/-- **The chosen inverse**, independent of every test: the preimage at the
normalized parameter, translated back. -/
def nonserialInverse (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (q : Parameters refF refG × Position d) : Velocity d :=
  baseInverse epsilon n0 refF refG (normalPoint q) + q.1.1.2

theorem nonserialInverse_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : Parameters refF refG) (x : Position d) :
    nonserialInverse epsilon n0 refF refG (parameterShift offset p, x + offset.1) =
      nonserialInverse epsilon n0 refF refG (p, x) + offset.2 := by
  unfold nonserialInverse
  rw [normalPoint_shift]
  show baseInverse epsilon n0 refF refG (normalPoint (p, x)) + (p.1 + offset).2 =
    baseInverse epsilon n0 refF refG (normalPoint (p, x)) + p.1.2 + offset.2
  rw [Prod.snd_add, add_assoc]

/-- **Right inverse on the true image**, for every epsilon. -/
theorem nonserialInverse_spec (epsilon : ℝ) (n0 : CollisionNormal d)
    {q : Parameters refF refG × Position d} (hq : q ∈ nonserialImage epsilon n0 refF refG) :
    (q.1, nonserialInverse epsilon n0 refF refG q) ∈ nonserialDomain epsilon refF refG ∧
      positionFamily epsilon n0 refF refG q.1 (nonserialInverse epsilon n0 refF refG q) = q.2 := by
  have hn : normalPoint q ∈ nonserialImage epsilon n0 refF refG :=
    (normalPoint_mem_iff epsilon n0 q).mpr hq
  have hex := (mem_nonserialImage_iff epsilon n0 (normalPoint q)).mp hn
  have base : baseInverse epsilon n0 refF refG (normalPoint q) = hex.choose := by
    unfold baseInverse
    exact dite_eq_left hex
  have spec := hex.choose_spec
  have back : parameterShift q.1.1 (normalPoint q).1 = q.1 := parameterShift_neg q.1.1 q.1
  have backPosition : (normalPoint q).2 + q.1.1.1 = q.2 := by
    show q.2 + (-q.1.1).1 + q.1.1.1 = q.2
    rw [Prod.fst_neg]
    exact neg_add_cancel_right q.2 q.1.1.1
  have domain := (mem_nonserialDomain_shift epsilon q.1.1 (normalPoint q).1 hex.choose).mpr spec.1
  rw [back] at domain
  have position := positionFamily_shift epsilon n0 q.1.1 (normalPoint q).1 hex.choose
  rw [back, spec.2, backPosition] at position
  unfold nonserialInverse
  rw [base]
  exact ⟨domain, position⟩

/-- Every left inverse on the separated domain agrees with the chosen inverse on
the true image. -/
theorem eq_nonserialInverse (epsilon : ℝ) (n0 : CollisionNormal d)
    {inverse : Parameters refF refG × Position d → Velocity d}
    (left : ∀ (p : Parameters refF refG) (v : Velocity d),
      (p, v) ∈ nonserialDomain epsilon refF refG →
        inverse (p, positionFamily epsilon n0 refF refG p v) = v)
    {q : Parameters refF refG × Position d} (hq : q ∈ nonserialImage epsilon n0 refF refG) :
    inverse q = nonserialInverse epsilon n0 refF refG q := by
  obtain ⟨domain, position⟩ := nonserialInverse_spec epsilon n0 hq
  have read := left q.1 _ domain
  rw [position] at read
  exact read

theorem nonserialInverse_of_notMem (epsilon : ℝ) (n0 : CollisionNormal d)
    {q : Parameters refF refG × Position d} (hq : q ∉ nonserialImage epsilon n0 refF refG) :
    nonserialInverse epsilon n0 refF refG q = q.1.1.2 := by
  have hn : normalPoint q ∉ nonserialImage epsilon n0 refF refG :=
    fun h => hq ((normalPoint_mem_iff epsilon n0 q).mp h)
  have hex : ¬ ∃ v, ((normalPoint q).1, v) ∈ nonserialDomain epsilon refF refG ∧
      positionFamily epsilon n0 refF refG (normalPoint q).1 v = (normalPoint q).2 :=
    fun h => hn ((mem_nonserialImage_iff epsilon n0 (normalPoint q)).mpr h)
  unfold nonserialInverse baseInverse
  rw [dite_eq_right hex, zero_add]

/-- Measurability of the chosen inverse from a measurable true image and one
measurable left inverse. -/
theorem measurable_nonserialInverse (epsilon : ℝ) (n0 : CollisionNormal d)
    (hB : MeasurableSet (nonserialImage epsilon n0 refF refG))
    {inverse : Parameters refF refG × Position d → Velocity d} (hinv : Measurable inverse)
    (left : ∀ (p : Parameters refF refG) (v : Velocity d),
      (p, v) ∈ nonserialDomain epsilon refF refG →
        inverse (p, positionFamily epsilon n0 refF refG p v) = v) :
    Measurable (nonserialInverse epsilon n0 refF refG) := by
  classical
  have eq : nonserialInverse epsilon n0 refF refG =
      (nonserialImage epsilon n0 refF refG).piecewise inverse
        (fun q : Parameters refF refG × Position d => q.1.1.2) := by
    funext q
    by_cases hq : q ∈ nonserialImage epsilon n0 refF refG
    · rw [Set.piecewise_eq_of_mem _ _ _ hq, eq_nonserialInverse epsilon n0 left hq]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq, nonserialInverse_of_notMem epsilon n0 hq]
  rw [eq]
  exact Measurable.piecewise hB hinv (by fun_prop)

end Inverse

/-! ## The residual Jacobian and the density of the existing theorem -/

section Density

variable {refF refG : CollisionNormal d}

/-- The literal residual map of the existing theorem at a parameter. -/
def nonserialResidual (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (p : Parameters refF refG) : Velocity d → Velocity d :=
  nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
    ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)

/-- The inverse clock-gap power and the inverse residual Jacobian at an
inverse. -/
def nonserialJacobian (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (inverse : Parameters refF refG × Position d → Velocity d)
    (q : Parameters refF refG × Position d) : ℝ≥0∞ :=
  (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
    (ENNReal.ofReal |(fderiv ℝ (nonserialResidual epsilon n0 refF refG q.1) (inverse q)).det|)⁻¹

/-- **The density of the existing theorem** at an inverse and a joint test:
true-image indicator, inverse clock power, inverse Jacobian and the
flux-integrated parameter weight. -/
def nonserialDensity (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (inverse : Parameters refF refG × Position d → Velocity d)
    (J : ContactJoint d × ContactJoint d → ℝ≥0∞) :
    Parameters refF refG × Position d → ℝ≥0∞ :=
  (nonserialImage epsilon n0 refF refG).indicator (fun q =>
    nonserialJacobian epsilon n0 refF refG inverse q *
      parameterWeight epsilon n0 refF refG J (q.1, inverse q))

/-- The density does not depend on the left inverse used. -/
theorem nonserialDensity_congr_inverse (epsilon : ℝ) (n0 : CollisionNormal d)
    {inverse : Parameters refF refG × Position d → Velocity d}
    (left : ∀ (p : Parameters refF refG) (v : Velocity d),
      (p, v) ∈ nonserialDomain epsilon refF refG →
        inverse (p, positionFamily epsilon n0 refF refG p v) = v)
    (J : ContactJoint d × ContactJoint d → ℝ≥0∞) :
    nonserialDensity epsilon n0 refF refG inverse J =
      nonserialDensity epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) J := by
  unfold nonserialDensity nonserialJacobian
  refine Set.indicator_congr fun q hq => ?_
  rw [eq_nonserialInverse epsilon n0 left hq]

theorem nonserialResidual_shift (epsilon : ℝ) (n0 : CollisionNormal d) (offset : PhasePoint d)
    (p : Parameters refF refG) :
    nonserialResidual epsilon n0 refF refG (parameterShift offset p) =
      fun w => nonserialResidual epsilon n0 refF refG p (w - offset.2) +
        (offset.2 - (p.2.1.2 - p.2.1.1)⁻¹ • ((p.2.1.2 - p.2.1.1) • offset.2 - offset.1)) := by
  funext w
  simp only [nonserialResidual, nativeResidualMap, parameterShift, Prod.fst_add, Prod.snd_add]
  rw [show w - (p.1.2 + offset.2) = w - offset.2 - p.1.2 by abel,
    show p.2.2.1 + offset.2 - w = p.2.2.1 - (w - offset.2) by abel]
  module

/-- The residual Jacobian is translation invariant. -/
theorem fderiv_nonserialResidual_shift (epsilon : ℝ) (n0 : CollisionNormal d)
    (offset : PhasePoint d) (p : Parameters refF refG) (v : Velocity d) :
    fderiv ℝ (nonserialResidual epsilon n0 refF refG (parameterShift offset p)) (v + offset.2) =
      fderiv ℝ (nonserialResidual epsilon n0 refF refG p) v := by
  rw [nonserialResidual_shift, fderiv_add_const, fderiv_comp_sub, add_sub_cancel_right]

end Density

/-! ## The weight and the readout of one hemisphere branch -/

section Branch

variable {refF refG : CollisionNormal d}

/-- The fixed-frame coordinates of the existing theorem at a joint parameter,
the chosen inverse and two scalar fluxes. -/
def nonserialFrame (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (q : Parameters refF refG × Position d) (fluxes : ℝ × ℝ) : FixedFrameParameters refF refG :=
  (q.1.1, q.1.2.1, (nonserialInverse epsilon n0 refF refG q - q.1.1.2,
    q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q), q.1.2.2.2, fluxes)

/-- The flux-free weight on the true image: inverse clock-gap power, inverse
residual Jacobian and both inverse relative speeds. -/
def imageWeight (epsilon : ℝ) (n0 refF refG : CollisionNormal d) :
    Parameters refF refG × Position d → ℝ≥0∞ :=
  (nonserialImage epsilon n0 refF refG).indicator (fun q =>
    nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
      (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
        ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹)))

/-- **The readout**: the literal decoded state of the two fixed-frame joints. -/
def branchReadout {S : Type*} (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (decode : ContactJoint d × ContactJoint d → S)
    (x : (PhasePoint d × PhasePoint d) × NonserialParameter refF refG) : S :=
  decode (fixedFrameJoints epsilon n0 refF refG
    (nonserialFrame epsilon n0 refF refG (nonserialPoint x.1 x.2) x.2.2.2))

/-- **The weight**: both radius factors, the image weight, both scalar flux
weights and the raw-branch indicator of the decoded state. -/
def branchWeight {S : Type*} (epsilon : ℝ) (n0 refF refG : CollisionNormal d) (branch : Set S)
    (decode : ContactJoint d × ContactJoint d → S) (pair : PhasePoint d × PhasePoint d)
    (ω : NonserialParameter refF refG) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    (imageWeight epsilon n0 refF refG (nonserialPoint pair ω) *
      (ENNReal.ofReal ω.2.2.1 * ENNReal.ofReal ω.2.2.2 *
        branch.indicator (fun _ => (1 : ℝ≥0∞))
          (branchReadout epsilon n0 refF refG decode (pair, ω))))

/-- The kernel of one hemisphere branch. -/
def branchKernel {S : Type*} [MeasurableSpace S] (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (branch : Set S) (decode : ContactJoint d × ContactJoint d → S) :
    Kernel (PhasePoint d × PhasePoint d) S :=
  weightedReadoutKernel (nonserialParameterMeasure refF refG)
    (branchWeight epsilon n0 refF refG branch decode) (branchReadout epsilon n0 refF refG decode)

instance isSFiniteKernel_branchKernel {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 refF refG : CollisionNormal d) (branch : Set S)
    (decode : ContactJoint d × ContactJoint d → S) :
    IsSFiniteKernel (branchKernel epsilon n0 refF refG branch decode) := by
  unfold branchKernel
  infer_instance

/-! ### Measurability -/

/-- The fixed-frame joints are measurable (from the existing joint test
measurability, through indicator tests). -/
theorem measurable_fixedFrameJoints_of_tests (epsilon : ℝ) (n0 refF refG : CollisionNormal d) :
    Measurable (fixedFrameJoints epsilon n0 refF refG) := by
  intro T hT
  have hJ : Measurable (T.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hT
  have composed := (measurable_fixedFrame_test_and_weighted_test epsilon n0 refF refG hJ).1
  have eq : fixedFrameJoints epsilon n0 refF refG ⁻¹' T =
      (fun p => T.indicator (fun _ => (1 : ℝ≥0∞)) (fixedFrameJoints epsilon n0 refF refG p)) ⁻¹'
        {1} := by
    ext p
    by_cases h : fixedFrameJoints epsilon n0 refF refG p ∈ T
    · simp [h]
    · simp [h]
  rw [eq]
  exact composed (measurableSet_singleton 1)

theorem measurable_nonserialPoint :
    Measurable (fun x : (PhasePoint d × PhasePoint d) × NonserialParameter refF refG =>
      nonserialPoint x.1 x.2) := by
  unfold nonserialPoint
  fun_prop

theorem measurable_nonserialFrame (epsilon : ℝ) (n0 : CollisionNormal d)
    (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) :
    Measurable (fun z : (Parameters refF refG × Position d) × (ℝ × ℝ) =>
      nonserialFrame epsilon n0 refF refG z.1 z.2) := by
  have hv : Measurable (fun z : (Parameters refF refG × Position d) × (ℝ × ℝ) =>
      nonserialInverse epsilon n0 refF refG z.1) := hinv.comp measurable_fst
  exact measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
    (((hv.sub measurable_fst.fst.fst.snd).prodMk (measurable_fst.fst.snd.snd.fst.sub hv)).prodMk
      (measurable_fst.fst.snd.snd.snd.prodMk measurable_snd)))

theorem measurable_branchReadout {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 : CollisionNormal d) {decode : ContactJoint d × ContactJoint d → S}
    (hdecode : Measurable decode) (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) :
    Measurable (branchReadout epsilon n0 refF refG decode) := by
  have hpoint : Measurable (fun x : (PhasePoint d × PhasePoint d) × NonserialParameter refF refG =>
      (nonserialPoint x.1 x.2, x.2.2.2)) :=
    measurable_nonserialPoint.prodMk measurable_snd.snd.snd
  exact hdecode.comp ((measurable_fixedFrameJoints_of_tests epsilon n0 refF refG).comp
    ((measurable_nonserialFrame epsilon n0 hinv).comp hpoint))

theorem measurable_imageWeight (epsilon : ℝ) (n0 : CollisionNormal d) (he : 0 < epsilon)
    (hB : MeasurableSet (nonserialImage epsilon n0 refF refG))
    (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) :
    Measurable (imageWeight epsilon n0 refF refG) := by
  let det' := (nonserialDomain epsilon refF refG).indicator
    (fun z : Parameters refF refG × Velocity d =>
      ENNReal.ofReal |(fderiv ℝ (nonserialResidual epsilon n0 refF refG z.1) z.2).det|)
  have hdet : Measurable det' :=
    (NativeResidualJointJacobianMeasurable.measurable_abs_det_nativeResidualMap_on_separatedDomain
      n0 refF refG epsilon (epsilon ^ RawIncidence.upsilon d) (nonserialDelta d)
      (Real.rpow_pos_of_pos he _)).2
  have hpair : Measurable (fun q : Parameters refF refG × Position d =>
      (q.1, nonserialInverse epsilon n0 refF refG q)) := measurable_fst.prodMk hinv
  have hclock : Measurable (fun q : Parameters refF refG × Position d =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹) := by fun_prop
  have hspeeds : Measurable (fun q : Parameters refF refG × Position d =>
      ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
        ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹)) :=
    ((hinv.sub measurable_fst.fst.snd).norm.inv.ennreal_ofReal).mul
      ((measurable_fst.snd.snd.fst.sub hinv).norm.inv.ennreal_ofReal)
  have hformula : Measurable (fun q : Parameters refF refG × Position d =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
        (det' (q.1, nonserialInverse epsilon n0 refF refG q))⁻¹ *
        (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
          ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) :=
    (hclock.mul (hdet.comp hpair).inv).mul hspeeds
  have eq : imageWeight epsilon n0 refF refG = (nonserialImage epsilon n0 refF refG).indicator
      (fun q : Parameters refF refG × Position d =>
        (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
          (det' (q.1, nonserialInverse epsilon n0 refF refG q))⁻¹ *
          (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
            ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) := by
    unfold imageWeight
    refine Set.indicator_congr fun q hq => ?_
    have mem := (nonserialInverse_spec epsilon n0 hq).1
    unfold nonserialJacobian
    simp only [det', Set.indicator_of_mem mem]
  rw [eq]
  exact hformula.indicator hB

theorem measurable_branchWeight {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 : CollisionNormal d) (he : 0 < epsilon)
    (hB : MeasurableSet (nonserialImage epsilon n0 refF refG))
    (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) {branch : Set S}
    (hbranch : MeasurableSet branch) {decode : ContactJoint d × ContactJoint d → S}
    (hdecode : Measurable decode) :
    Measurable (Function.uncurry (branchWeight epsilon n0 refF refG branch decode)) := by
  have hImage := (measurable_imageWeight epsilon n0 he hB hinv).comp
    (measurable_nonserialPoint (refF := refF) (refG := refG))
  have hFlux : Measurable (fun x : (PhasePoint d × PhasePoint d) × NonserialParameter refF refG =>
      ENNReal.ofReal x.2.2.2.1 * ENNReal.ofReal x.2.2.2.2) := by fun_prop
  have hIndicator : Measurable (fun x : (PhasePoint d × PhasePoint d) × NonserialParameter refF refG =>
      branch.indicator (fun _ => (1 : ℝ≥0∞)) (branchReadout epsilon n0 refF refG decode x)) :=
    (measurable_const.indicator hbranch).comp (measurable_branchReadout epsilon n0 hdecode hinv)
  exact measurable_const.mul (hImage.mul (hFlux.mul hIndicator))

/-! ### The integral of a branch kernel -/

theorem lintegral_branchKernel {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 : CollisionNormal d) {branch : Set S} {decode : ContactJoint d × ContactJoint d → S}
    (hW : Measurable (Function.uncurry (branchWeight epsilon n0 refF refG branch decode)))
    (hR : Measurable (branchReadout epsilon n0 refF refG decode)) {P : S → ℝ≥0∞}
    (hP : Measurable P) (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ s, P s ∂branchKernel epsilon n0 refF refG branch decode pair =
      ∫⁻ ω, branchWeight epsilon n0 refF refG branch decode pair ω *
        P (branchReadout epsilon n0 refF refG decode (pair, ω))
        ∂nonserialParameterMeasure refF refG :=
  lintegral_weightedReadoutKernel _ hW hR hP pair

theorem indicator_one_mul_eq {S : Type*} (branch : Set S) (P : S → ℝ≥0∞) (s : S) :
    branch.indicator (fun _ => (1 : ℝ≥0∞)) s * P s = branch.indicator P s := by
  by_cases h : s ∈ branch
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

/-- The flux integral at fixed clocks and reference spheres is the density of
the existing theorem, with both radius factors. -/
theorem branch_flux_integral {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 : CollisionNormal d) {branch : Set S} (hbranch : MeasurableSet branch)
    {decode : ContactJoint d × ContactJoint d → S} (hdecode : Measurable decode)
    (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) {P : S → ℝ≥0∞}
    (hP : Measurable P) (pair : PhasePoint d × PhasePoint d) (clocks : ℝ × ℝ)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
      Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) :
    ∫⁻ fluxes : ℝ × ℝ, branchWeight epsilon n0 refF refG branch decode pair
        (clocks, (theta, fluxes)) *
        P (branchReadout epsilon n0 refF refG decode (pair, (clocks, (theta, fluxes))))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        nonserialDensity epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG)
          (fun joints => branch.indicator P (decode joints))
          ((pair.1, clocks, pair.2.2, theta), pair.2.1) := by
  set q : Parameters refF refG × Position d := ((pair.1, clocks, pair.2.2, theta), pair.2.1)
    with q_def
  set c := ENNReal.ofReal (epsilon ^ (d - 1)) with c_def
  have hG : Measurable (fun fluxes : ℝ × ℝ => ENNReal.ofReal fluxes.1 * ENNReal.ofReal fluxes.2 *
      branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
        (nonserialFrame epsilon n0 refF refG q fluxes)))) := by
    have hframe : Measurable (fun fluxes : ℝ × ℝ => nonserialFrame epsilon n0 refF refG q fluxes) :=
      (measurable_nonserialFrame epsilon n0 hinv).comp measurable_prodMk_left
    exact (measurable_fst.ennreal_ofReal.mul measurable_snd.ennreal_ofReal).mul
      ((hP.indicator hbranch).comp (hdecode.comp
        ((measurable_fixedFrameJoints_of_tests epsilon n0 refF refG).comp hframe)))
  by_cases hq : q ∈ nonserialImage epsilon n0 refF refG
  · have point : ∀ fluxes : ℝ × ℝ, branchWeight epsilon n0 refF refG branch decode pair
          (clocks, (theta, fluxes)) *
          P (branchReadout epsilon n0 refF refG decode (pair, (clocks, (theta, fluxes)))) =
        c * c * (nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
          (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
            ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) *
          (ENNReal.ofReal fluxes.1 * ENNReal.ofReal fluxes.2 *
            branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
              (nonserialFrame epsilon n0 refF refG q fluxes)))) := by
      intro fluxes
      show c * c * (imageWeight epsilon n0 refF refG q * (ENNReal.ofReal fluxes.1 *
          ENNReal.ofReal fluxes.2 * branch.indicator (fun _ => (1 : ℝ≥0∞))
            (decode (fixedFrameJoints epsilon n0 refF refG
              (nonserialFrame epsilon n0 refF refG q fluxes))))) *
          P (decode (fixedFrameJoints epsilon n0 refF refG
            (nonserialFrame epsilon n0 refF refG q fluxes))) = _
      rw [imageWeight, Set.indicator_of_mem hq, ← indicator_one_mul_eq branch P]
      ring
    have density : nonserialDensity epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG)
        (fun joints => branch.indicator P (decode joints)) q =
        nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
          (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
            ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹) *
            ∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (a, b).1 * ENNReal.ofReal (a, b).2 *
              branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
                (nonserialFrame epsilon n0 refF refG q (a, b))))) := by
      rw [nonserialDensity, Set.indicator_of_mem hq]
      rfl
    calc
      _ = ∫⁻ fluxes : ℝ × ℝ, c * c *
            (nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
              (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
                ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) *
            (ENNReal.ofReal fluxes.1 * ENNReal.ofReal fluxes.2 *
              branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
                (nonserialFrame epsilon n0 refF refG q fluxes))))
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := lintegral_congr point
      _ = c * c *
            (nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
              (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
                ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) *
            ∫⁻ fluxes : ℝ × ℝ, ENNReal.ofReal fluxes.1 * ENNReal.ofReal fluxes.2 *
              branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
                (nonserialFrame epsilon n0 refF refG q fluxes)))
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := lintegral_const_mul _ hG
      _ = c * c *
            (nonserialJacobian epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG) q *
              (ENNReal.ofReal (‖nonserialInverse epsilon n0 refF refG q - q.1.1.2‖⁻¹) *
                ENNReal.ofReal (‖q.1.2.2.1 - nonserialInverse epsilon n0 refF refG q‖⁻¹))) *
            ∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (a, b).1 * ENNReal.ofReal (a, b).2 *
              branch.indicator P (decode (fixedFrameJoints epsilon n0 refF refG
                (nonserialFrame epsilon n0 refF refG q (a, b)))) := by
        rw [lintegral_prod _ hG.aemeasurable]
      _ = _ := by
        rw [density]
        ring
  · have point : ∀ fluxes : ℝ × ℝ, branchWeight epsilon n0 refF refG branch decode pair
          (clocks, (theta, fluxes)) *
          P (branchReadout epsilon n0 refF refG decode (pair, (clocks, (theta, fluxes)))) = 0 := by
      intro fluxes
      show c * c * (imageWeight epsilon n0 refF refG q * (ENNReal.ofReal fluxes.1 *
          ENNReal.ofReal fluxes.2 * branch.indicator (fun _ => (1 : ℝ≥0∞))
            (decode (fixedFrameJoints epsilon n0 refF refG
              (nonserialFrame epsilon n0 refF refG q fluxes))))) *
          P (decode (fixedFrameJoints epsilon n0 refF refG
            (nonserialFrame epsilon n0 refF refG q fluxes))) = 0
      rw [imageWeight, Set.indicator_of_notMem hq, zero_mul, mul_zero, zero_mul]
    rw [lintegral_congr point, lintegral_zero, nonserialDensity, Set.indicator_of_notMem hq,
      mul_zero]

/-- **One branch integrates every measurable test to the density of the
existing theorem**, with both radius factors (Tonelli over clocks, spheres and
fluxes). -/
theorem branch_lintegral_eq_density {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (n0 : CollisionNormal d) {branch : Set S} (hbranch : MeasurableSet branch)
    {decode : ContactJoint d × ContactJoint d → S} (hdecode : Measurable decode)
    (hW : Measurable (Function.uncurry (branchWeight epsilon n0 refF refG branch decode)))
    (hR : Measurable (branchReadout epsilon n0 refF refG decode))
    (hinv : Measurable (nonserialInverse epsilon n0 refF refG)) {P : S → ℝ≥0∞}
    (hP : Measurable P) (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ ω, branchWeight epsilon n0 refF refG branch decode pair ω *
        P (branchReadout epsilon n0 refF refG decode (pair, ω))
        ∂nonserialParameterMeasure refF refG =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        orderedBoundaryDensity refF refG
          (nonserialDensity epsilon n0 refF refG (nonserialInverse epsilon n0 refF refG)
            (fun joints => branch.indicator P (decode joints))) pair := by
  have hcc : ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hF : Measurable (fun ω : NonserialParameter refF refG =>
      branchWeight epsilon n0 refF refG branch decode pair ω *
        P (branchReadout epsilon n0 refF refG decode (pair, ω))) :=
    (hW.comp measurable_prodMk_left).mul (hP.comp (hR.comp measurable_prodMk_left))
  unfold nonserialParameterMeasure orderedBoundaryDensity
  rw [lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun clocks => ?_
  have hSection : Measurable (fun y : (Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
      Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) × (ℝ × ℝ) =>
      branchWeight epsilon n0 refF refG branch decode pair (clocks, y) *
        P (branchReadout epsilon n0 refF refG decode (pair, (clocks, y)))) :=
    hF.comp measurable_prodMk_left
  rw [lintegral_prod _ hSection.aemeasurable, ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun theta => ?_
  exact branch_flux_integral epsilon n0 hbranch hdecode hinv hP pair clocks theta

end Branch

/-! ## The kernel of a nonserial leaf -/

/-- The reference normal of the first raw hemisphere split. -/
def refFAt (n0 : CollisionNormal d) (choice : Bool × Bool) : CollisionNormal d :=
  if choice.1 then collisionNormalNeg n0 else n0

/-- The reference normal of the second raw hemisphere split. -/
def refGAt (n0 : CollisionNormal d) (choice : Bool × Bool) : CollisionNormal d :=
  if choice.2 then collisionNormalNeg n0 else n0

/-- In positive dimension the unit sphere is nonempty. -/
theorem nonserial_collisionNormal_nonempty (hd : 0 < d) : Nonempty (CollisionNormal d) :=
  ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩⟩

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The literal two-atom decoder of the existing theorem, at the canonical
schedule. -/
def decode (g : NonserialGeometry L lwf) (d : ℕ) :
    ContactJoint d × ContactJoint d → Definition73AllEdgeRealAssociatedVariables d L.incidence :=
  terminalPairDecoder L lwf g.F g.G g.different g.exhaustive g.presentations g.bond g.bondForm
    g.uniqueBond g.secondBond g.noEmpty (canonicalSchedule lwf)

/-- The raw hemisphere branch of the existing theorem. -/
def branch (g : NonserialGeometry L lwf) (n0 : CollisionNormal d) (choice : Bool × Bool) :
    Set (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  rawHemisphereBranch L g.F g.G g.presentations g.bond n0 choice

theorem measurable_decode (g : NonserialGeometry L lwf) (d : ℕ) : Measurable (g.decode d) :=
  measurable_terminalPairDecoder L lwf g.F g.G g.different g.exhaustive g.presentations g.bond
    g.bondForm g.uniqueBond g.secondBond g.noEmpty (canonicalSchedule lwf)

theorem measurableSet_branch (g : NonserialGeometry L lwf) (n0 : CollisionNormal d)
    (choice : Bool × Bool) : MeasurableSet (g.branch n0 choice) :=
  (raw_hemisphere_partition L g.F g.G g.presentations g.bond n0 (fun _ => (0 : ℝ≥0∞))
    (0 : Measure (Definition73AllEdgeRealAssociatedVariables d L.incidence))).1 choice

/-- The kernel of one raw hemisphere choice. -/
def choiceKernel (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) (n0 : CollisionNormal d)
    (choice : Bool × Bool) :
    Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  branchKernel epsilon n0 (refFAt n0 choice) (refGAt n0 choice) (g.branch n0 choice) (g.decode d)

/-- The sum of the four raw hemisphere kernels at a reference normal. -/
def kernelAt (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) (n0 : CollisionNormal d) :
    Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  (g.choiceKernel d epsilon n0 (false, false) + g.choiceKernel d epsilon n0 (false, true)) +
    (g.choiceKernel d epsilon n0 (true, false) + g.choiceKernel d epsilon n0 (true, true))

open Classical in
/-- **The explicit kernel of a nonserial `{33B}` leaf**, from the ordered
boundary pair (first `F.top0`, second `G.bottom1`) to the leaf state, at the
canonical reference normal of the dimension (the zero kernel when the unit
sphere is empty). -/
def kernel (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) :
    Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  if h : Nonempty (CollisionNormal d) then g.kernelAt d epsilon (Classical.choice h) else 0

instance isSFiniteKernel_choiceKernel (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d) (choice : Bool × Bool) :
    IsSFiniteKernel (g.choiceKernel d epsilon n0 choice) := by
  unfold choiceKernel
  infer_instance

instance isSFiniteKernel_kernelAt (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d) : IsSFiniteKernel (g.kernelAt d epsilon n0) := by
  unfold kernelAt
  infer_instance

instance isSFiniteKernel_kernel (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (g.kernel d epsilon) := by
  unfold kernel
  split
  · infer_instance
  · infer_instance

theorem kernel_eq_kernelAt (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (h : Nonempty (CollisionNormal d)) :
    g.kernel d epsilon = g.kernelAt d epsilon (Classical.choice h) := by
  unfold kernel
  rw [dite_eq_left h]

theorem kernel_of_isEmpty (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (h : ¬ Nonempty (CollisionNormal d)) : g.kernel d epsilon = 0 := by
  unfold kernel
  rw [dite_eq_right h]

/-! ### The regime of the existing theorem -/

/-- In the regime of the existing theorem (`2 ≤ d`, `0 < epsilon ≤`
threshold), the true image is measurable and a measurable left inverse
exists (the existing theorem at the zero test). -/
theorem regime (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d) (choice : Bool × Bool) :
    MeasurableSet (nonserialImage epsilon n0 (refFAt n0 choice) (refGAt n0 choice)) ∧
      ∃ inverse : Parameters (refFAt n0 choice) (refGAt n0 choice) × Position d → Velocity d,
        Measurable inverse ∧
          ∀ (p : Parameters (refFAt n0 choice) (refGAt n0 choice)) (v : Velocity d),
            (p, v) ∈ nonserialDomain epsilon (refFAt n0 choice) (refGAt n0 choice) →
              inverse (p, positionFamily epsilon n0 (refFAt n0 choice) (refGAt n0 choice) p v) =
                v := by
  have spec := Classical.choose_spec (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.2
  have result := spec.2.2 epsilon he small L lwf g.F g.G g.different g.exhaustive g.presentations
    g.bond g.bondForm g.uniqueBond g.firstBond g.secondBond g.fixed_shape g.noEmpty
    (canonicalSchedule lwf) g.hCF g.hCG hd (fun _ => 0) measurable_const
    (fun _ nonzero => (nonzero rfl).elim) n0
  obtain ⟨sets, inverse, inverseSpec, _⟩ := result
  exact ⟨(sets choice).2.2, inverse choice, (inverseSpec choice).1, (inverseSpec choice).2.1⟩

theorem measurable_inverseAt (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    (choice : Bool × Bool) :
    Measurable (nonserialInverse epsilon n0 (refFAt n0 choice) (refGAt n0 choice)) := by
  obtain ⟨hB, inverse, hinv, left⟩ := g.regime hd he small n0 choice
  exact measurable_nonserialInverse epsilon n0 hB hinv left

/-! ### The explicit density and the integral of the kernel -/

/-- The explicit density of one raw hemisphere choice: the density of the
existing theorem with the test `P`, both radius factors kept. -/
def branchDensity (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) (n0 : CollisionNormal d)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞) (choice : Bool × Bool)
    (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    orderedBoundaryDensity (refFAt n0 choice) (refGAt n0 choice)
      (nonserialDensity epsilon n0 (refFAt n0 choice) (refGAt n0 choice)
        (nonserialInverse epsilon n0 (refFAt n0 choice) (refGAt n0 choice))
        (fun joints => (g.branch n0 choice).indicator P (g.decode d joints))) pair

/-- **The explicit four-branch native density** of the existing theorem with
the test `P`, at an ordered boundary pair. -/
def density (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) (n0 : CollisionNormal d)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  (g.branchDensity d epsilon n0 P (false, false) pair +
      g.branchDensity d epsilon n0 P (false, true) pair) +
    (g.branchDensity d epsilon n0 P (true, false) pair +
      g.branchDensity d epsilon n0 P (true, true) pair)

theorem measurable_choiceWeight (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    (choice : Bool × Bool) :
    Measurable (Function.uncurry (branchWeight epsilon n0 (refFAt n0 choice) (refGAt n0 choice)
      (g.branch n0 choice) (g.decode d))) :=
  measurable_branchWeight epsilon n0 he (g.regime hd he small n0 choice).1
    (g.measurable_inverseAt hd he small n0 choice) (g.measurableSet_branch n0 choice)
    (g.measurable_decode d)

theorem measurable_choiceReadout (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    (choice : Bool × Bool) :
    Measurable (branchReadout epsilon n0 (refFAt n0 choice) (refGAt n0 choice) (g.decode d)) :=
  measurable_branchReadout epsilon n0 (g.measurable_decode d)
    (g.measurable_inverseAt hd he small n0 choice)

/-- One raw hemisphere kernel integrates every measurable test to its explicit
density. -/
theorem lintegral_choiceKernel (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    (choice : Bool × Bool)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ state, P state ∂g.choiceKernel d epsilon n0 choice pair =
      g.branchDensity d epsilon n0 P choice pair := by
  have hW := g.measurable_choiceWeight hd he small n0 choice
  have hR := g.measurable_choiceReadout hd he small n0 choice
  unfold choiceKernel
  rw [lintegral_branchKernel epsilon n0 hW hR hP pair]
  exact branch_lintegral_eq_density epsilon n0 (g.measurableSet_branch n0 choice)
    (g.measurable_decode d) hW hR (g.measurable_inverseAt hd he small n0 choice) hP pair

/-- **The kernel at a reference normal integrates every measurable test to the
explicit four-branch density.** -/
theorem lintegral_kernelAt (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ state, P state ∂g.kernelAt d epsilon n0 pair = g.density d epsilon n0 P pair := by
  unfold kernelAt density
  rw [Kernel.add_apply, Kernel.add_apply, Kernel.add_apply, lintegral_add_measure,
    lintegral_add_measure, lintegral_add_measure,
    g.lintegral_choiceKernel hd he small n0 (false, false) hP pair,
    g.lintegral_choiceKernel hd he small n0 (false, true) hP pair,
    g.lintegral_choiceKernel hd he small n0 (true, false) hP pair,
    g.lintegral_choiceKernel hd he small n0 (true, true) hP pair]

/-- **The kernel integrates every measurable test to the explicit four-branch
native density of the existing theorem** at the canonical reference normal. -/
theorem lintegral_kernel (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d)
    (h : Nonempty (CollisionNormal d))
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ state, P state ∂g.kernel d epsilon pair =
      g.density d epsilon (Classical.choice h) P pair := by
  rw [g.kernel_eq_kernelAt d epsilon h]
  exact g.lintegral_kernelAt hd he small _ hP pair

end NonserialGeometry

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
