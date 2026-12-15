module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBFiber

/-!
# The explicit s-finite kernel of a serial `{33B}` leaf

Locked arXiv:2408.07818v3, Definition 7.3 (printed p. 64) and
Proposition 9.3(2), Case 1 ((9.33)–(9.34)), Case 2 ((9.39)–(9.40)) and the
stated symmetry (printed pp. 79–81).

For every serial geometry `g` of a two-atom C–C leaf this file builds an
explicit s-finite kernel `Geometry.kernel` from the ordered boundary pair to
the leaf state, whose integral of EVERY measurable nonnegative test is the
explicit ordered native density of the case (`Geometry.lintegral_kernel`):

* every native perpendicular integral is rewritten over the fixed reference
  fiber `(span {omega0})ᗮ` (`perpIntegral_eq_reference`), and the Case 2
  native height sphere over the fixed reference sphere
  (`heightSphereIntegral_eq_reference`), by the existing measure-preserving
  normal reflections, with coefficient one;
* each density then becomes ONE integral over a fixed product parameter
  space (both signed clocks, the height parameter of Case 2, the reference
  sphere and the reference fibers) of an explicit weight times the test at an
  explicit readout (`opposed_density_eq_readout`,
  `crossBottom_density_eq_readout`, `crossTop_density_eq_readout`); the
  radial cutoff of Case 2 is inside the weight;
* the kernel is `weightedReadoutKernel`: the readout pushforward of the
  identity times the constant parameter measure with that weight as density.
  A kernel with an arbitrary, possibly infinite, density with respect to an
  s-finite kernel is s-finite (`isSFiniteKernel_withDensity_of_sFinite`).

The identities hold at every boundary pair and every clock, including the
clock diagonal (where the weights may be infinite): the weights and readouts
are the literal factors of the existing densities. The reflected Case 2 uses
`swappedWitness`, exactly as `Geometry.density`.

## Nonclaims

No source law, marginal identity, finiteness or estimate is claimed, and
nothing is said about the printed Case 3. The kernel is a representation of
the existing explicit densities only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory ProbabilityTheory
open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart
open OpposedCCJointPairSource OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.JointOutputNormalMeasurable HardSphere.NativeSphereExactHeightLaw
open HardSphere.NativeSphereSlopeCoordinates HardSphere.NativePerpendicularSphereProfile
open HardSphere.MeasurableNormalReflection CollisionJointReversal TwoContactJointReversal
open FixedTopSlotSurface ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

/-! ## Kernels with an explicit weight and readout -/

section WeightedReadout

variable {α β Ω S : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
  [MeasurableSpace S]

/-- A kernel with an arbitrary (possibly infinite) density with respect to an
s-finite kernel is s-finite: the density splits into its finite part and
countably many unit indicators of the set where it is infinite. -/
theorem isSFiniteKernel_withDensity_of_sFinite (κ : Kernel α β) [IsSFiniteKernel κ]
    (f : α → β → ℝ≥0∞) : IsSFiniteKernel (Kernel.withDensity κ f) := by
  classical
  by_cases hf : Measurable (Function.uncurry f)
  · have hTop : MeasurableSet {p : α × β | Function.uncurry f p = ∞} :=
      hf (measurableSet_singleton ∞)
    let finitePart : α → β → ℝ≥0∞ := fun a b => if f a b = ∞ then 0 else f a b
    let infinitePart : α → β → ℝ≥0∞ := fun a b => if f a b = ∞ then ∞ else 0
    let unitPart : ℕ → α → β → ℝ≥0∞ := fun _ a b => if f a b = ∞ then 1 else 0
    have hFinite : Measurable (Function.uncurry finitePart) :=
      Measurable.ite hTop measurable_const hf
    have hInfinite : Measurable (Function.uncurry infinitePart) :=
      Measurable.ite hTop measurable_const measurable_const
    have hUnit : ∀ n, Measurable (Function.uncurry (unitPart n)) := fun _ =>
      Measurable.ite hTop measurable_const measurable_const
    have split : f = finitePart + infinitePart := by
      funext a b
      show f a b = (if f a b = ∞ then 0 else f a b) + (if f a b = ∞ then ∞ else 0)
      by_cases h : f a b = ∞
      · rw [ite_eq_left h, ite_eq_left h, zero_add, h]
      · rw [ite_eq_right h, ite_eq_right h, add_zero]
    have series : infinitePart = ∑' n, unitPart n := by
      funext a b
      rw [Pi.tsum_apply (Pi.summable.mpr fun _ => Pi.summable.mpr fun _ => ENNReal.summable),
        Pi.tsum_apply (Pi.summable.mpr fun _ => ENNReal.summable)]
      show (if f a b = ∞ then ∞ else 0) = ∑' _ : ℕ, (if f a b = ∞ then 1 else 0)
      by_cases h : f a b = ∞
      · rw [ite_eq_left h, ite_eq_left h, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
      · rw [ite_eq_right h, ite_eq_right h, tsum_zero]
    have hFiniteInst : IsSFiniteKernel (Kernel.withDensity κ finitePart) :=
      Kernel.IsSFiniteKernel.withDensity κ fun a b => by
        show (if f a b = ∞ then 0 else f a b) ≠ ∞
        by_cases h : f a b = ∞
        · rw [ite_eq_left h]
          exact ENNReal.zero_ne_top
        · rw [ite_eq_right h]
          exact h
    have hUnitInst : ∀ n, IsSFiniteKernel (Kernel.withDensity κ (unitPart n)) := fun n =>
      Kernel.IsSFiniteKernel.withDensity κ fun a b => by
        show (if f a b = ∞ then 1 else 0) ≠ ∞
        by_cases h : f a b = ∞
        · rw [ite_eq_left h]
          exact ENNReal.one_ne_top
        · rw [ite_eq_right h]
          exact ENNReal.zero_ne_top
    have hSumInst : IsSFiniteKernel (Kernel.sum fun n => Kernel.withDensity κ (unitPart n)) :=
      Kernel.isSFiniteKernel_sum_of_denumerable hUnitInst
    rw [split, Kernel.withDensity_add_right hFinite hInfinite, series,
      Kernel.withDensity_tsum κ hUnit]
    haveI := hFiniteInst
    haveI := hSumInst
    exact Kernel.IsSFiniteKernel.add _ _
  · rw [Kernel.withDensity_of_not_measurable _ hf]
    infer_instance

/-- **The kernel of an explicit weighted readout** over a fixed s-finite
parameter measure `μ`: at `x`, the pushforward by `readout (x, ·)` of `μ` with
density `weight x`. -/
def weightedReadoutKernel (μ : Measure Ω) [SFinite μ] (weight : α → Ω → ℝ≥0∞)
    (readout : α × Ω → S) : Kernel α S :=
  (Kernel.id ×ₖ (Kernel.const α μ).withDensity weight).map readout

instance isSFiniteKernel_weightedReadoutKernel (μ : Measure Ω) [SFinite μ]
    (weight : α → Ω → ℝ≥0∞) (readout : α × Ω → S) :
    IsSFiniteKernel (weightedReadoutKernel μ weight readout) := by
  unfold weightedReadoutKernel
  infer_instance

/-- The integral against the weighted readout kernel. -/
theorem lintegral_weightedReadoutKernel (μ : Measure Ω) [SFinite μ]
    {weight : α → Ω → ℝ≥0∞} (hweight : Measurable (Function.uncurry weight))
    {readout : α × Ω → S} (hreadout : Measurable readout)
    {P : S → ℝ≥0∞} (hP : Measurable P) (x : α) :
    ∫⁻ s, P s ∂weightedReadoutKernel μ weight readout x =
      ∫⁻ ω, weight x ω * P (readout (x, ω)) ∂μ := by
  haveI := isSFiniteKernel_withDensity_of_sFinite (Kernel.const α μ) weight
  have hComp : Measurable (fun q : α × Ω => P (readout q)) := hP.comp hreadout
  have hSection : Measurable (fun ω : Ω => P (readout (x, ω))) :=
    hComp.comp measurable_prodMk_left
  unfold weightedReadoutKernel
  rw [Kernel.lintegral_map _ hreadout x hP, Kernel.lintegral_id_prod hComp _ x,
    Kernel.lintegral_withDensity _ hweight x hSection, Kernel.const_apply]

/-- Tonelli over `ℝ × (ℝ × β)`. -/
theorem lintegral_volume_prod_three (ν : Measure β) [SFinite ν]
    {f : ℝ × (ℝ × β) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod ν)) =
      ∫⁻ t, ∫⁻ s, ∫⁻ b, f (t, (s, b)) ∂ν := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun t => ?_
  exact lintegral_prod (fun y => f (t, y)) (hf.comp measurable_prodMk_left).aemeasurable

/-- Tonelli over `ℝ × (ℝ × (ℝ × β))`. -/
theorem lintegral_volume_prod_four (ν : Measure β) [SFinite ν]
    {f : ℝ × (ℝ × (ℝ × β)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).prod ν))) =
      ∫⁻ t, ∫⁻ s, ∫⁻ a, ∫⁻ b, f (t, (s, (a, b))) ∂ν := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun t => ?_
  exact lintegral_volume_prod_three ν (f := fun y => f (t, y)) (hf.comp measurable_prodMk_left)

end WeightedReadout

/-! ## Reference fibers and spheres -/

section Reference

variable {d : ℕ}

/-- The fixed reference perpendicular fiber of `omega0`. -/
abbrev ReferenceFiber (omega0 : HardSphere.CollisionNormal d) : Type :=
  (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ

/-- The unit sphere of the reference fiber. -/
abbrev ReferenceSphere (omega0 : HardSphere.CollisionNormal d) : Type :=
  Metric.sphere (0 : ReferenceFiber omega0) 1

instance sFinite_referenceFiber (omega0 : HardSphere.CollisionNormal d) :
    SFinite (volume : Measure (ReferenceFiber omega0)) := inferInstance

instance sFinite_referenceSphere (omega0 : HardSphere.CollisionNormal d) :
    SFinite (volume : Measure (ReferenceFiber omega0)).toSphere := inferInstance

instance sFinite_referenceSphereFiber (omega0 : HardSphere.CollisionNormal d) :
    SFinite ((volume : Measure (ReferenceFiber omega0)).toSphere.prod
      (volume : Measure (ReferenceFiber omega0))) := by
  haveI := sFinite_referenceSphere omega0
  haveI := sFinite_referenceFiber omega0
  infer_instance

instance sFinite_referenceFiberPair (omega0 : HardSphere.CollisionNormal d) :
    SFinite ((volume : Measure (ReferenceFiber omega0)).prod
      (volume : Measure (ReferenceFiber omega0))) := by
  haveI := sFinite_referenceFiber omega0
  infer_instance

/-- The reflection of a reference fiber point into the fiber of `n`, read as a
velocity (a non-dependent repackaging of `perpendicularReflection`). -/
def reflectedVelocityAt (omega0 n : HardSphere.CollisionNormal d)
    (w : ReferenceFiber omega0) : Velocity d :=
  (perpendicularReflection omega0 n w : Velocity d)

theorem measurable_reflectedVelocityAt (omega0 : HardSphere.CollisionNormal d) :
    Measurable (fun p : HardSphere.CollisionNormal d × ReferenceFiber omega0 =>
      reflectedVelocityAt omega0 p.1 p.2) :=
  measurable_perpendicularReflection omega0

/-- The height chart at the reflection of a reference sphere point into the
sphere of the fiber of `n` (a non-dependent repackaging). -/
def reflectedHeightChartAt (omega0 n : HardSphere.CollisionNormal d) (a : ℝ)
    (theta : ReferenceSphere omega0) : HardSphere.CollisionNormal d :=
  heightChart n a (perpendicularSphereReflection omega0 n theta)

theorem measurable_reflectedHeightChartAt (omega0 : HardSphere.CollisionNormal d) :
    Measurable (fun p : (HardSphere.CollisionNormal d × ℝ) × ReferenceSphere omega0 =>
      reflectedHeightChartAt omega0 p.1.1 p.1.2 p.2) := by
  let K := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
  let Sph := Metric.sphere (0 : K) 1
  let u : (HardSphere.CollisionNormal d × ℝ) × Sph → ℝ :=
    fun p => p.1.2 / Real.sqrt (1 - p.1.2 ^ 2)
  have hu : Measurable u := by dsimp only [u]; fun_prop
  have reflectionInput : Measurable
      (fun p : (HardSphere.CollisionNormal d × ℝ) × Sph => (p.1.1, (p.2 : K))) := by
    fun_prop
  have reflected := (measurable_perpendicularReflection omega0).comp reflectionInput
  have normalMeasurable : Measurable
      (fun p : (HardSphere.CollisionNormal d × ℝ) × Sph => (p.1.1 : Velocity d)) := by
    fun_prop
  have coefficient : Measurable (fun p : (HardSphere.CollisionNormal d × ℝ) × Sph =>
      (Real.sqrt (1 + (u p) ^ 2))⁻¹) := by fun_prop
  have formula := coefficient.smul ((hu.smul normalMeasurable).add reflected)
  unfold reflectedHeightChartAt heightChart slopeChart
  exact formula.subtype_mk

/-- Native perpendicular integrals are integrals over the reference fiber,
through the measure-preserving normal reflection (coefficient one; the test
need not be measurable). -/
theorem perpIntegral_eq_reference (omega0 n : HardSphere.CollisionNormal d)
    (G : Velocity d → ℝ≥0∞) :
    perpIntegral n G = ∫⁻ w : ReferenceFiber omega0, G (reflectedVelocityAt omega0 n w) := by
  unfold perpIntegral
  exact MeasurePreserving.lintegral_map_equiv
    (fun w : (Submodule.span ℝ {(n : Velocity d)})ᗮ => G (w : Velocity d))
    (perpendicularReflection omega0 n).toMeasurableEquiv
    (measurePreserving_perpendicularReflection omega0 n)

/-- The decoded collision normal of a reference sphere point in Case 2. -/
def crossEtaAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) (zeta : Velocity d)
    (theta : ReferenceSphere omega0) : HardSphere.CollisionNormal d :=
  reflectedHeightChartAt omega0 (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta

/-- The Case 2 native height sphere is an integral over the reference
sphere, through the measure-preserving sphere reflection. -/
theorem heightSphereIntegral_eq_reference (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (zeta : Velocity d) (H : HardSphere.CollisionNormal d → ℝ≥0∞) :
    heightSphereIntegral epsilon omega0 zeta H =
      ∫⁻ theta : ReferenceSphere omega0, H (crossEtaAt epsilon omega0 zeta theta)
        ∂(volume : Measure (ReferenceFiber omega0)).toSphere := by
  unfold heightSphereIntegral
  exact MeasurePreserving.lintegral_map_equiv
    (fun theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1 =>
      H (heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta))
    (perpendicularSphereReflection omega0 (outputNormal omega0 0 zeta))
    (measurePreserving_perpendicularSphereReflection omega0 (outputNormal omega0 0 zeta))

end Reference

/-! ## Measurability of the building blocks -/

section Blocks

variable {d : ℕ}

/-- The forward joint of printed Case 2 is jointly measurable in its anchor,
clock, normal and velocity. -/
theorem measurable_forwardJoint_pair (epsilon : ℝ) :
    Measurable (fun p : (PhasePoint d × ℝ) ×
        (HardSphere.CollisionNormal d × Velocity d) =>
      forwardJoint epsilon p.1.1 p.1.2 p.2.1 p.2.2) := by
  let bottom : (PhasePoint d × ℝ) × (HardSphere.CollisionNormal d × Velocity d) →
      PhasePoint d × PhasePoint d := fun p =>
    ((p.1.1.1 - p.1.2 • (p.2.2 - p.1.1.2) - epsilon • (p.2.1 : Velocity d),
      p.2.2), p.1.1)
  have hBottom : Measurable bottom := by dsimp only [bottom]; fun_prop
  have hInput : Measurable (fun p : (PhasePoint d × ℝ) ×
      (HardSphere.CollisionNormal d × Velocity d) => (p.1.2, bottom p)) :=
    measurable_fst.snd.prodMk hBottom
  have hOutput := (continuous_definition73SerialOutput .C epsilon).measurable.comp hInput
  exact measurable_fst.snd.prodMk (hBottom.prodMk hOutput)

/-- The joint reversal of the reflected Case 2 is measurable. -/
theorem measurable_reversedJoints :
    Measurable (fun joints : ContactJoint d × ContactJoint d =>
      (reverseSwapJoint joints.2, orientJoint 0 (reverseSwapJoint joints.1))) := by
  unfold reverseSwapJoint orientJoint reversePair
  simp only [ite_true]
  fun_prop

section Coordinates

variable {X : Type*} [MeasurableSpace X]

theorem measurable_recoverFirstOutput {timeF timeG : X → ℝ} {anchor : X → PhasePoint d}
    {yG : X → Velocity d} {xG : X → Position d} (htF : Measurable timeF)
    (htG : Measurable timeG) (hanchor : Measurable anchor) (hyG : Measurable yG)
    (hxG : Measurable xG) :
    Measurable (fun x => recoverFirstOutput (timeF x) (timeG x) (anchor x) (yG x) (xG x)) := by
  unfold recoverFirstOutput
  exact (htG.sub htF).inv.smul ((hxG.add (htG.smul hyG)).sub
    (hanchor.fst.add (htF.smul hanchor.snd)))

theorem measurable_outputNormalAt (omega0 : HardSphere.CollisionNormal d)
    {v y : X → Velocity d} (hv : Measurable v) (hy : Measurable y) :
    Measurable (fun x => outputNormal omega0 (v x) (y x)) := by
  have composed := (measurable_outputNormal_joint omega0).fun_comp (hv.prodMk hy)
  exact composed

theorem measurable_reflectedVelocityAt_comp (omega0 : HardSphere.CollisionNormal d)
    {n : X → HardSphere.CollisionNormal d} {w : X → ReferenceFiber omega0}
    (hn : Measurable n) (hw : Measurable w) :
    Measurable (fun x => reflectedVelocityAt omega0 (n x) (w x)) := by
  have composed := (measurable_reflectedVelocityAt omega0).fun_comp (hn.prodMk hw)
  exact composed

theorem measurable_outputJointAt (epsilon : ℝ) {anchor : X → PhasePoint d}
    {time : X → ℝ} {omega : X → HardSphere.CollisionNormal d} {u y : X → Velocity d}
    (hanchor : Measurable anchor) (htime : Measurable time) (homega : Measurable omega)
    (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun x => outputJoint epsilon (anchor x) (time x) (omega x) (u x) (y x)) := by
  have composed := (measurable_outputJoint epsilon).fun_comp
    (hanchor.prodMk (htime.prodMk (homega.prodMk (hu.prodMk hy))))
  exact composed

theorem measurable_crossEtaAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {zeta : X → Velocity d} {theta : X → ReferenceSphere omega0} (hzeta : Measurable zeta)
    (htheta : Measurable theta) :
    Measurable (fun x => crossEtaAt epsilon omega0 (zeta x) (theta x)) := by
  have hNormal := measurable_outputNormalAt omega0 (v := fun _ => (0 : Velocity d))
    measurable_const hzeta
  have hHeight : Measurable (fun x => epsilon / ‖zeta x‖) :=
    (measurable_const (a := epsilon)).div hzeta.norm
  have composed := (measurable_reflectedHeightChartAt omega0).fun_comp
    ((hNormal.prodMk hHeight).prodMk htheta)
  exact composed

end Coordinates

end Blocks

/-! ## Printed Case 2: the generic integrand and its reference form -/

section Cross

variable {d : ℕ}

/-- The printed Case 2 integrand (`crossBottomBranch` and `crossTopBranch` of
`MixedFixedRootCompositionThirtyThreeBShift`, verbatim), with the test of the
complete pair (output joint, forward joint) replaced by an arbitrary
function `R` of the two joints. -/
def crossGenericBranch (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (R : ContactJoint d → ContactJoint d → ℝ≥0∞)
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) : ℝ≥0∞ :=
  if epsilon < ‖zeta‖ then
    (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
      (ENNReal.ofReal (max alpha 0) *
        (ENNReal.ofReal (‖zeta‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            heightSphereIntegral epsilon omega0 zeta (fun eta =>
              ENNReal.ofReal (‖(forwardJoint epsilon z7 timeG eta
                  (z7.2 + alpha • (eta : Velocity d) +
                    (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 -
                  z1.2‖ ^ (-((d : ℝ) - 2))) *
                perpIntegral (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) +
                      (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                  (fun w => R
                    (outputJoint epsilon z1 timeF
                      (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                      ((forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 + w)
                      (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                    (forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) +
                        (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)))))))
  else 0

/-- The printed Case 2 integrand is the generic one at the actual decoder. -/
theorem crossBottomBranch_eq_generic (L : MoleculeData) (lwf : L.WellFormed)
    (F G : L.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : L.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) :
    crossBottomBranch L lwf F G different exhaustive presentations bond bondForm uniqueBond
        secondBond noEmpty schedule epsilon omega0 Q z1 z7 timeF timeG alpha zeta =
      crossGenericBranch epsilon omega0
        (fun jointF jointG => Q (terminalPairDecoder L lwf F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)))
        z1 z7 timeF timeG alpha zeta := rfl

/-- The reflected Case 2 integrand is the generic one at the reversed actual
decoder. -/
theorem crossTopBranch_eq_generic (L : MoleculeData) (lwf : L.WellFormed)
    (F G : L.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (swapped : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : L.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) :
    crossTopBranch L lwf F G different exhaustive swapped bond bondForm uniqueBond
        swappedSecondBond noEmpty schedule epsilon omega0 Q z1 z7 timeF timeG alpha zeta =
      crossGenericBranch epsilon omega0
        (fun jointF jointG => Q (terminalPairDecoder L lwf F G different exhaustive swapped
          bond bondForm uniqueBond swappedSecondBond noEmpty schedule
          (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))))
        z1 z7 timeF timeG alpha zeta := rfl

/-- The forward joint at a reference sphere point. -/
def crossForwardAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) (z7 : PhasePoint d)
    (timeF timeG alpha : ℝ) (zeta : Velocity d) (theta : ReferenceSphere omega0) :
    ContactJoint d :=
  forwardJoint epsilon z7 timeG (crossEtaAt epsilon omega0 zeta theta)
    (z7.2 + alpha • (crossEtaAt epsilon omega0 zeta theta : Velocity d) +
      (timeF - timeG)⁻¹ • (epsilon • (crossEtaAt epsilon omega0 zeta theta : Velocity d) - zeta))

/-- The output joint at a reference fiber point. -/
def crossOutputAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) (z1 : PhasePoint d)
    (timeF : ℝ) (jointG : ContactJoint d) (w : ReferenceFiber omega0) : ContactJoint d :=
  outputJoint epsilon z1 timeF (outputNormal omega0 z1.2 jointG.2.2.1.2)
    (jointG.2.2.1.2 + reflectedVelocityAt omega0 (outputNormal omega0 z1.2 jointG.2.2.1.2) w)
    jointG.2.2.1.2

/-- The clock-gap, flux and radial factors of Case 2. -/
def crossConstAt (epsilon timeF timeG alpha : ℝ) (zeta : Velocity d) : ℝ≥0∞ :=
  (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
    (ENNReal.ofReal (max alpha 0) *
      (ENNReal.ofReal (‖zeta‖⁻¹) *
        ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2))))

/-- The first velocity factor of Case 2. -/
def crossVelocityAt (z1 : PhasePoint d) (jointG : ContactJoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖jointG.2.2.1.2 - z1.2‖ ^ (-((d : ℝ) - 2)))

/-- The complete Case 2 weight at a reference sphere point, with the radial
cutoff. -/
def crossWeightAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) (z1 z7 : PhasePoint d)
    (timeF timeG alpha : ℝ) (zeta : Velocity d) (theta : ReferenceSphere omega0) : ℝ≥0∞ :=
  if epsilon < ‖zeta‖ then
    crossConstAt epsilon timeF timeG alpha zeta *
      crossVelocityAt z1 (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta)
  else 0

section Coordinates

variable {X : Type*} [MeasurableSpace X]

theorem measurable_crossForwardAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {z7 : X → PhasePoint d} {timeF timeG alpha : X → ℝ} {zeta : X → Velocity d}
    {theta : X → ReferenceSphere omega0} (hz7 : Measurable z7) (htF : Measurable timeF)
    (htG : Measurable timeG) (halpha : Measurable alpha) (hzeta : Measurable zeta)
    (htheta : Measurable theta) :
    Measurable (fun x => crossForwardAt epsilon omega0 (z7 x) (timeF x) (timeG x) (alpha x)
      (zeta x) (theta x)) := by
  have hEta := measurable_crossEtaAt epsilon omega0 hzeta htheta
  have hEtaV := measurable_subtype_coe.fun_comp hEta
  have hVelocity := (hz7.snd.add (halpha.smul hEtaV)).add
    ((htF.sub htG).inv.smul (((measurable_const (a := epsilon)).smul hEtaV).sub hzeta))
  have composed := (measurable_forwardJoint_pair epsilon).fun_comp
    ((hz7.prodMk htG).prodMk (hEta.prodMk hVelocity))
  exact composed

theorem measurable_crossOutputAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {z1 : X → PhasePoint d} {timeF : X → ℝ} {jointG : X → ContactJoint d}
    {w : X → ReferenceFiber omega0} (hz1 : Measurable z1) (htF : Measurable timeF)
    (hjointG : Measurable jointG) (hw : Measurable w) :
    Measurable (fun x => crossOutputAt epsilon omega0 (z1 x) (timeF x) (jointG x) (w x)) := by
  have hShared : Measurable (fun x => (jointG x).2.2.1.2) := hjointG.snd.snd.fst.snd
  have hNormal := measurable_outputNormalAt omega0 hz1.snd hShared
  have hReflected := measurable_reflectedVelocityAt_comp omega0 hNormal hw
  have composed := measurable_outputJointAt epsilon hz1 htF hNormal (hShared.add hReflected)
    hShared
  exact composed

theorem measurable_crossConstAt (epsilon : ℝ) {timeF timeG alpha : X → ℝ}
    {zeta : X → Velocity d} (htF : Measurable timeF) (htG : Measurable timeG)
    (halpha : Measurable alpha) (hzeta : Measurable zeta) :
    Measurable (fun x => crossConstAt epsilon (timeF x) (timeG x) (alpha x) (zeta x)) := by
  unfold crossConstAt
  fun_prop

theorem measurable_crossVelocityAt {z1 : X → PhasePoint d} {jointG : X → ContactJoint d}
    (hz1 : Measurable z1) (hjointG : Measurable jointG) :
    Measurable (fun x => crossVelocityAt (z1 x) (jointG x)) := by
  have composed := ((hjointG.snd.snd.fst.snd.sub hz1.snd).norm.pow_const
    (-((d : ℝ) - 2))).ennreal_ofReal
  exact composed

theorem measurable_crossWeightAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {z1 z7 : X → PhasePoint d} {timeF timeG alpha : X → ℝ} {zeta : X → Velocity d}
    {theta : X → ReferenceSphere omega0} (hz1 : Measurable z1) (hz7 : Measurable z7)
    (htF : Measurable timeF) (htG : Measurable timeG) (halpha : Measurable alpha)
    (hzeta : Measurable zeta) (htheta : Measurable theta) :
    Measurable (fun x => crossWeightAt epsilon omega0 (z1 x) (z7 x) (timeF x) (timeG x)
      (alpha x) (zeta x) (theta x)) := by
  have hConst := measurable_crossConstAt epsilon htF htG halpha hzeta
  have hVelocity := measurable_crossVelocityAt hz1
    (measurable_crossForwardAt epsilon omega0 hz7 htF htG halpha hzeta htheta)
  have hCutoff : MeasurableSet {x | epsilon < ‖zeta x‖} :=
    measurableSet_lt measurable_const hzeta.norm
  exact Measurable.ite hCutoff (hConst.mul hVelocity) measurable_const

end Coordinates

/-- **The generic Case 2 integrand over the reference sphere and fiber**: one
integral over the reference sphere and fiber of the weight times the test at
the two joints. -/
theorem crossGenericBranch_eq_reference (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {R : ContactJoint d → ContactJoint d → ℝ≥0∞}
    (hR : Measurable (fun p : ContactJoint d × ContactJoint d => R p.1 p.2))
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) :
    crossGenericBranch epsilon omega0 R z1 z7 timeF timeG alpha zeta =
      ∫⁻ v, crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta v.1 *
        R (crossOutputAt epsilon omega0 z1 timeF
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1) v.2)
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1)
        ∂((volume : Measure (ReferenceFiber omega0)).toSphere.prod
          (volume : Measure (ReferenceFiber omega0))) := by
  have hForwardPair := measurable_crossForwardAt
    (X := ReferenceSphere omega0 × ReferenceFiber omega0) epsilon omega0
    (z7 := fun _ => z7) (timeF := fun _ => timeF) (timeG := fun _ => timeG)
    (alpha := fun _ => alpha) (zeta := fun _ => zeta) (theta := fun v => v.1)
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_fst
  have hOutputPair := measurable_crossOutputAt
    (X := ReferenceSphere omega0 × ReferenceFiber omega0) epsilon omega0
    (z1 := fun _ => z1) (timeF := fun _ => timeF)
    (jointG := fun v => crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1)
    (w := fun v => v.2) measurable_const measurable_const hForwardPair measurable_snd
  have hTestPair := hR.fun_comp (hOutputPair.prodMk hForwardPair)
  have hTest : Measurable (fun v : ReferenceSphere omega0 × ReferenceFiber omega0 =>
      R (crossOutputAt epsilon omega0 z1 timeF
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1) v.2)
        (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1)) := hTestPair
  have hSection : ∀ theta : ReferenceSphere omega0, Measurable (fun w : ReferenceFiber omega0 =>
      R (crossOutputAt epsilon omega0 z1 timeF
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) w)
        (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta)) := fun theta => by
    have composed := hTest.fun_comp (measurable_prodMk_left (x := theta))
    exact composed
  have hWeightPair := measurable_crossWeightAt
    (X := ReferenceSphere omega0 × ReferenceFiber omega0) epsilon omega0
    (z1 := fun _ => z1) (z7 := fun _ => z7) (timeF := fun _ => timeF)
    (timeG := fun _ => timeG) (alpha := fun _ => alpha) (zeta := fun _ => zeta)
    (theta := fun v => v.1)
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_fst
  have hIntegrand : Measurable (fun v : ReferenceSphere omega0 × ReferenceFiber omega0 =>
      crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta v.1 *
        R (crossOutputAt epsilon omega0 z1 timeF
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1) v.2)
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1)) :=
    hWeightPair.mul hTest
  have iterated : ∫⁻ v, crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta v.1 *
        R (crossOutputAt epsilon omega0 z1 timeF
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1) v.2)
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta v.1)
        ∂((volume : Measure (ReferenceFiber omega0)).toSphere.prod
          (volume : Measure (ReferenceFiber omega0))) =
      ∫⁻ theta, ∫⁻ w, crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta theta *
          R (crossOutputAt epsilon omega0 z1 timeF
              (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) w)
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta)
          ∂(volume : Measure (ReferenceFiber omega0))
        ∂(volume : Measure (ReferenceFiber omega0)).toSphere :=
    lintegral_prod _ hIntegrand.aemeasurable
  rw [iterated]
  by_cases cond : epsilon < ‖zeta‖
  · have hForward := measurable_crossForwardAt (X := ReferenceSphere omega0) epsilon omega0
      (z7 := fun _ => z7) (timeF := fun _ => timeF) (timeG := fun _ => timeG)
      (alpha := fun _ => alpha) (zeta := fun _ => zeta) (theta := fun theta => theta)
      measurable_const measurable_const measurable_const measurable_const measurable_const
      measurable_id
    have hVelocity := measurable_crossVelocityAt (X := ReferenceSphere omega0)
      (z1 := fun _ => z1) measurable_const hForward
    have hInner : Measurable (fun theta : ReferenceSphere omega0 =>
        ∫⁻ w : ReferenceFiber omega0, R (crossOutputAt epsilon omega0 z1 timeF
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) w)
          (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta)) :=
      hTest.lintegral_prod_right'
    have hOuter : Measurable (fun theta : ReferenceSphere omega0 =>
        crossVelocityAt z1 (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) *
          ∫⁻ w : ReferenceFiber omega0, R (crossOutputAt epsilon omega0 z1 timeF
              (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) w)
            (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta)) :=
      hVelocity.mul hInner
    have weightEq : ∀ theta : ReferenceSphere omega0,
        crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta theta =
          crossConstAt epsilon timeF timeG alpha zeta *
            crossVelocityAt z1 (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) :=
      fun theta => ite_eq_left cond
    have reference : crossGenericBranch epsilon omega0 R z1 z7 timeF timeG alpha zeta =
        crossConstAt epsilon timeF timeG alpha zeta *
          ∫⁻ theta : ReferenceSphere omega0,
            crossVelocityAt z1 (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) *
              (∫⁻ w : ReferenceFiber omega0, R (crossOutputAt epsilon omega0 z1 timeF
                  (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta) w)
                (crossForwardAt epsilon omega0 z7 timeF timeG alpha zeta theta))
            ∂(volume : Measure (ReferenceFiber omega0)).toSphere := by
      unfold crossGenericBranch crossConstAt
      rw [ite_eq_left cond, heightSphereIntegral_eq_reference]
      simp only [mul_assoc]
      refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (congrArg (HMul.hMul _) (lintegral_congr fun theta => ?_))))
      rw [perpIntegral_eq_reference omega0]
      rfl
    rw [reference, ← lintegral_const_mul _ hOuter]
    refine lintegral_congr fun theta => ?_
    rw [weightEq, ← mul_assoc, ← lintegral_const_mul _ (hSection theta)]
  · have zeroWeight : ∀ theta : ReferenceSphere omega0,
        crossWeightAt epsilon omega0 z1 z7 timeF timeG alpha zeta theta = 0 :=
      fun theta => ite_eq_right cond
    unfold crossGenericBranch
    rw [ite_eq_right cond]
    simp only [zeroWeight, zero_mul, lintegral_zero]

/-- The parameter space of the Case 2 kernels: both signed clocks, the height
parameter, the reference sphere and the reference fiber. -/
abbrev CrossParameter (omega0 : HardSphere.CollisionNormal d) : Type :=
  ℝ × (ℝ × (ℝ × (ReferenceSphere omega0 × ReferenceFiber omega0)))

/-- The parameter measure of the Case 2 kernels (Lebesgue on the clocks and
the height parameter, native sphere and fiber volumes). -/
def crossParameterMeasure (omega0 : HardSphere.CollisionNormal d) :
    Measure (CrossParameter omega0) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
    ((volume : Measure (ReferenceFiber omega0)).toSphere.prod
      (volume : Measure (ReferenceFiber omega0)))))

instance sFinite_crossParameterMeasure (omega0 : HardSphere.CollisionNormal d) :
    SFinite (crossParameterMeasure omega0) := by
  haveI := sFinite_referenceSphereFiber omega0
  unfold crossParameterMeasure
  infer_instance

/-- The Case 2 weight at a boundary pair and a parameter, for boundary phases
`z1Of`, `z7Of` and relative displacement `zetaOf` read from the pair. -/
def crossWeight (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (z1Of z7Of : PhasePoint d × PhasePoint d → PhasePoint d)
    (zetaOf : PhasePoint d × PhasePoint d → ℝ → Velocity d)
    (pair : PhasePoint d × PhasePoint d) (ω : CrossParameter omega0) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    crossWeightAt epsilon omega0 (z1Of pair) (z7Of pair) ω.1 ω.2.1 ω.2.2.1 (zetaOf pair ω.1)
      ω.2.2.2.1

/-- The Case 2 readout: a function `T` of the output joint and the forward
joint. -/
def crossReadout {S : Type*} (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (z1Of z7Of : PhasePoint d × PhasePoint d → PhasePoint d)
    (zetaOf : PhasePoint d × PhasePoint d → ℝ → Velocity d)
    (T : ContactJoint d → ContactJoint d → S)
    (q : (PhasePoint d × PhasePoint d) × CrossParameter omega0) : S :=
  T (crossOutputAt epsilon omega0 (z1Of q.1) q.2.1
      (crossForwardAt epsilon omega0 (z7Of q.1) q.2.1 q.2.2.1 q.2.2.2.1 (zetaOf q.1 q.2.1)
        q.2.2.2.2.1) q.2.2.2.2.2)
    (crossForwardAt epsilon omega0 (z7Of q.1) q.2.1 q.2.2.1 q.2.2.2.1 (zetaOf q.1 q.2.1)
      q.2.2.2.2.1)

theorem measurable_crossWeight (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {z1Of z7Of : PhasePoint d × PhasePoint d → PhasePoint d}
    {zetaOf : PhasePoint d × PhasePoint d → ℝ → Velocity d}
    (hz1 : Measurable z1Of) (hz7 : Measurable z7Of)
    (hzeta : Measurable (fun q : (PhasePoint d × PhasePoint d) × ℝ => zetaOf q.1 q.2)) :
    Measurable (Function.uncurry (crossWeight epsilon omega0 z1Of z7Of zetaOf)) := by
  have hAt := measurable_crossWeightAt
    (X := (PhasePoint d × PhasePoint d) × CrossParameter omega0) epsilon omega0
    (z1 := fun q => z1Of q.1) (z7 := fun q => z7Of q.1) (timeF := fun q => q.2.1)
    (timeG := fun q => q.2.2.1) (alpha := fun q => q.2.2.2.1)
    (zeta := fun q => zetaOf q.1 q.2.1) (theta := fun q => q.2.2.2.2.1)
    (hz1.comp measurable_fst) (hz7.comp measurable_fst) measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd.fst
    (hzeta.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.snd.snd.snd.fst
  have composed := (measurable_const (a := ENNReal.ofReal (epsilon ^ (d - 1)) *
    ENNReal.ofReal (epsilon ^ (d - 1)))).mul hAt
  exact composed

theorem measurable_crossReadout {S : Type*} [MeasurableSpace S] (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {z1Of z7Of : PhasePoint d × PhasePoint d → PhasePoint d}
    {zetaOf : PhasePoint d × PhasePoint d → ℝ → Velocity d}
    (hz1 : Measurable z1Of) (hz7 : Measurable z7Of)
    (hzeta : Measurable (fun q : (PhasePoint d × PhasePoint d) × ℝ => zetaOf q.1 q.2))
    {T : ContactJoint d → ContactJoint d → S}
    (hT : Measurable (fun p : ContactJoint d × ContactJoint d => T p.1 p.2)) :
    Measurable (crossReadout epsilon omega0 z1Of z7Of zetaOf T) := by
  have hForward := measurable_crossForwardAt
    (X := (PhasePoint d × PhasePoint d) × CrossParameter omega0) epsilon omega0
    (z7 := fun q => z7Of q.1) (timeF := fun q => q.2.1) (timeG := fun q => q.2.2.1)
    (alpha := fun q => q.2.2.2.1) (zeta := fun q => zetaOf q.1 q.2.1)
    (theta := fun q => q.2.2.2.2.1)
    (hz7.comp measurable_fst) measurable_snd.fst measurable_snd.snd.fst
    measurable_snd.snd.snd.fst (hzeta.comp (measurable_fst.prodMk measurable_snd.fst))
    measurable_snd.snd.snd.snd.fst
  have hOutput := measurable_crossOutputAt
    (X := (PhasePoint d × PhasePoint d) × CrossParameter omega0) epsilon omega0
    (z1 := fun q => z1Of q.1) (timeF := fun q => q.2.1)
    (jointG := fun q => crossForwardAt epsilon omega0 (z7Of q.1) q.2.1 q.2.2.1 q.2.2.2.1
      (zetaOf q.1 q.2.1) q.2.2.2.2.1)
    (w := fun q => q.2.2.2.2.2) (hz1.comp measurable_fst) measurable_snd.fst hForward
    measurable_snd.snd.snd.snd.snd
  have composed := hT.fun_comp (hOutput.prodMk hForward)
  exact composed

/-- **The Case 2 density as one parameter integral**, for any readout `T` of
the two joints and any boundary phases read measurably from the pair. -/
theorem crossDensity_eq_readout (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (z1Of z7Of : PhasePoint d × PhasePoint d → PhasePoint d)
    (zetaOf : PhasePoint d × PhasePoint d → ℝ → Velocity d)
    (hz1 : Measurable z1Of) (hz7 : Measurable z7Of)
    (hzeta : Measurable (fun q : (PhasePoint d × PhasePoint d) × ℝ => zetaOf q.1 q.2))
    {S : Type*} [MeasurableSpace S] {T : ContactJoint d → ContactJoint d → S}
    (hT : Measurable (fun p : ContactJoint d × ContactJoint d => T p.1 p.2))
    {P : S → ℝ≥0∞} (hP : Measurable P) (pair : PhasePoint d × PhasePoint d) :
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
          crossGenericBranch epsilon omega0 (fun jointF jointG => P (T jointF jointG))
            (z1Of pair) (z7Of pair) timeF timeG alpha (zetaOf pair timeF) =
      ∫⁻ ω, crossWeight epsilon omega0 z1Of z7Of zetaOf pair ω *
        P (crossReadout epsilon omega0 z1Of z7Of zetaOf T (pair, ω))
        ∂crossParameterMeasure omega0 := by
  have hWeight := (measurable_crossWeight epsilon omega0 hz1 hz7 hzeta).fun_comp
    (measurable_prodMk_left (x := pair))
  have hReadout := hP.fun_comp ((measurable_crossReadout epsilon omega0 hz1 hz7 hzeta hT).fun_comp
    (measurable_prodMk_left (x := pair)))
  have hInt : Measurable (fun ω : CrossParameter omega0 =>
      crossWeight epsilon omega0 z1Of z7Of zetaOf pair ω *
        P (crossReadout epsilon omega0 z1Of z7Of zetaOf T (pair, ω))) :=
    hWeight.mul hReadout
  have hR : Measurable (fun p : ContactJoint d × ContactJoint d => P (T p.1 p.2)) := by
    have composed := hP.fun_comp hT
    exact composed
  have hcc : ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  haveI := sFinite_referenceSphereFiber omega0
  unfold crossParameterMeasure
  rw [lintegral_volume_prod_four ((volume : Measure (ReferenceFiber omega0)).toSphere.prod
      (volume : Measure (ReferenceFiber omega0))) hInt, ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun timeF => ?_
  rw [← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun timeG => ?_
  rw [← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun alpha => ?_
  rw [crossGenericBranch_eq_reference epsilon omega0
      (R := fun jointF jointG => P (T jointF jointG)) hR,
    ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun v => ?_
  rw [← mul_assoc]
  rfl

/-- The relative displacement of printed Case 2. -/
def bottomZeta (pair : PhasePoint d × PhasePoint d) (timeF : ℝ) : Velocity d :=
  pair.2.1 - pair.1.1 + timeF • (pair.2.2 - pair.1.2)

/-- The velocity-reversed second phase (the reflected Case 2 anchor). -/
def topFirst (pair : PhasePoint d × PhasePoint d) : PhasePoint d := (pair.2.1, -pair.2.2)

/-- The velocity-reversed first phase. -/
def topSecond (pair : PhasePoint d × PhasePoint d) : PhasePoint d := (pair.1.1, -pair.1.2)

/-- The relative displacement of the reflected Case 2. -/
def topZeta (pair : PhasePoint d × PhasePoint d) (timeF : ℝ) : Velocity d :=
  pair.1.1 - pair.2.1 + timeF • (-pair.1.2 - -pair.2.2)

theorem measurable_bottomZeta :
    Measurable (fun q : (PhasePoint d × PhasePoint d) × ℝ => bottomZeta q.1 q.2) := by
  unfold bottomZeta
  fun_prop

theorem measurable_topFirst : Measurable (topFirst (d := d)) := by
  have composed : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ((pair.2.1, -pair.2.2) : PhasePoint d)) := by fun_prop
  exact composed

theorem measurable_topSecond : Measurable (topSecond (d := d)) := by
  have composed : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ((pair.1.1, -pair.1.2) : PhasePoint d)) := by fun_prop
  exact composed

theorem measurable_topZeta :
    Measurable (fun q : (PhasePoint d × PhasePoint d) × ℝ => topZeta q.1 q.2) := by
  unfold topZeta
  fun_prop

section Cases

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : L.incidence.Definition73AtomLinearization)

/-- **Printed Case 2 as one parameter integral.** -/
theorem crossBottom_density_eq_readout
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule epsilon
        omega0 P pair =
      ∫⁻ ω, crossWeight epsilon omega0 Prod.fst Prod.snd bottomZeta pair ω *
        P (crossReadout epsilon omega0 Prod.fst Prod.snd bottomZeta
          (fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive
            presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG))
          (pair, ω))
        ∂crossParameterMeasure omega0 := by
  have hT : Measurable (fun p : ContactJoint d × ContactJoint d =>
      terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule (p.1, p.2)) :=
    measurable_terminalPairDecoder L lwf F G different exhaustive presentations bond
      bondForm uniqueBond secondBond noEmpty schedule
  rw [crossBottom_orderedBoundaryDensity_eq]
  simp only [crossBottomBranch_eq_generic]
  exact crossDensity_eq_readout epsilon omega0 Prod.fst Prod.snd bottomZeta measurable_fst
    measurable_snd measurable_bottomZeta
    (T := fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG))
    hT hP pair

/-- **The reflected Case 2 as one parameter integral**, at any presentation
family `swapped` with its bond at `G`'s top slot zero. -/
theorem crossTop_density_eq_readout
    (swapped : L.incidence.Definition73AtomBranchPresentationFamily)
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different exhaustive
        swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 P
        pair =
      ∫⁻ ω, crossWeight epsilon omega0 topFirst topSecond topZeta pair ω *
        P (crossReadout epsilon omega0 topFirst topSecond topZeta
          (fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive swapped
            bond bondForm uniqueBond swappedSecondBond noEmpty schedule
            (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF)))
          (pair, ω))
        ∂crossParameterMeasure omega0 := by
  have hT : Measurable (fun p : ContactJoint d × ContactJoint d =>
      terminalPairDecoder L lwf F G different exhaustive swapped bond bondForm uniqueBond
        swappedSecondBond noEmpty schedule
        (reverseSwapJoint p.2, orientJoint 0 (reverseSwapJoint p.1))) := by
    have composed := (measurable_terminalPairDecoder L lwf F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule (d := d)).fun_comp
      measurable_reversedJoints
    exact composed
  rw [crossTop_orderedBoundaryDensity_eq]
  simp only [crossTopBranch_eq_generic]
  exact crossDensity_eq_readout epsilon omega0 topFirst topSecond topZeta measurable_topFirst
    measurable_topSecond measurable_topZeta
    (T := fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF)))
    hT hP pair

end Cases

end Cross

/-! ## Printed Case 1 -/

section Opposed

variable {d : ℕ}

/-- The parameter space of the Case 1 kernel: both signed clocks and the two
reference fibers. -/
abbrev OpposedParameter (omega0 : HardSphere.CollisionNormal d) : Type :=
  ℝ × (ℝ × (ReferenceFiber omega0 × ReferenceFiber omega0))

/-- The parameter measure of the Case 1 kernel. -/
def opposedParameterMeasure (omega0 : HardSphere.CollisionNormal d) :
    Measure (OpposedParameter omega0) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod
    ((volume : Measure (ReferenceFiber omega0)).prod (volume : Measure (ReferenceFiber omega0))))

instance sFinite_opposedParameterMeasure (omega0 : HardSphere.CollisionNormal d) :
    SFinite (opposedParameterMeasure omega0) := by
  haveI := sFinite_referenceFiberPair omega0
  unfold opposedParameterMeasure
  infer_instance

/-- The inverse clock-gap and velocity factors of Case 1. -/
def opposedBranchWeight (anchor boundary : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
    (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
      ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))))

/-- The two Case 1 contact joints at a pair of reference fiber points. -/
def opposedJointsAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (anchor boundary : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d)
    (v : ReferenceFiber omega0 × ReferenceFiber omega0) : ContactJoint d × ContactJoint d :=
  (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
      (yF + reflectedVelocityAt omega0 (outputNormal omega0 anchor.2 yF) v.1) yF,
    outputJoint epsilon
      (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
        (yF + reflectedVelocityAt omega0 (outputNormal omega0 anchor.2 yF) v.1) yF).2.1.1
      timeG (outputNormal omega0 yF boundary.2)
      (boundary.2 + reflectedVelocityAt omega0 (outputNormal omega0 yF boundary.2) v.2)
      boundary.2)

section Coordinates

variable {X : Type*} [MeasurableSpace X]

theorem measurable_opposedBranchWeight {anchor boundary : X → PhasePoint d}
    {timeF timeG : X → ℝ} {yF : X → Velocity d} (hanchor : Measurable anchor)
    (hboundary : Measurable boundary) (htF : Measurable timeF) (htG : Measurable timeG)
    (hyF : Measurable yF) :
    Measurable (fun x => opposedBranchWeight (anchor x) (boundary x) (timeF x) (timeG x)
      (yF x)) := by
  unfold opposedBranchWeight
  fun_prop

theorem measurable_opposedJointsAt (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {anchor boundary : X → PhasePoint d} {timeF timeG : X → ℝ} {yF : X → Velocity d}
    {v : X → ReferenceFiber omega0 × ReferenceFiber omega0} (hanchor : Measurable anchor)
    (hboundary : Measurable boundary) (htF : Measurable timeF) (htG : Measurable timeG)
    (hyF : Measurable yF) (hv : Measurable v) :
    Measurable (fun x => opposedJointsAt epsilon omega0 (anchor x) (boundary x) (timeF x)
      (timeG x) (yF x) (v x)) := by
  have hNF := measurable_outputNormalAt omega0 hanchor.snd hyF
  have hNG := measurable_outputNormalAt omega0 hyF hboundary.snd
  have hWF := measurable_reflectedVelocityAt_comp omega0 hNF hv.fst
  have hWG := measurable_reflectedVelocityAt_comp omega0 hNG hv.snd
  have hJF := measurable_outputJointAt epsilon hanchor htF hNF (hyF.add hWF) hyF
  have hJG := measurable_outputJointAt epsilon hJF.snd.fst.fst htG hNG
    (hboundary.snd.add hWG) hboundary.snd
  have composed := hJF.prodMk hJG
  exact composed

end Coordinates

section Branch

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : L.incidence.Definition73AtomLinearization)

/-- **The Case 1 integrand over the two reference fibers.** -/
theorem opposedBranch_eq_reference (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (anchor boundary : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d) :
    opposedBranch L lwf F G different exhaustive presentations bond bondForm uniqueBond
        secondBond noEmpty schedule epsilon omega0 Q anchor boundary timeF timeG yF =
      ∫⁻ v, opposedBranchWeight anchor boundary timeF timeG yF *
        Q (terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty schedule
          (opposedJointsAt epsilon omega0 anchor boundary timeF timeG yF v))
        ∂((volume : Measure (ReferenceFiber omega0)).prod
          (volume : Measure (ReferenceFiber omega0))) := by
  have hJoints := measurable_opposedJointsAt
    (X := ReferenceFiber omega0 × ReferenceFiber omega0) epsilon omega0
    (anchor := fun _ => anchor) (boundary := fun _ => boundary) (timeF := fun _ => timeF)
    (timeG := fun _ => timeG) (yF := fun _ => yF) (v := fun v => v)
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_id
  have hDecoded := (measurable_terminalPairDecoder L lwf F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty schedule).fun_comp hJoints
  have hRead : Measurable (fun v : ReferenceFiber omega0 × ReferenceFiber omega0 =>
      Q (terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule
        (opposedJointsAt epsilon omega0 anchor boundary timeF timeG yF v))) := by
    have composed := hQ.fun_comp hDecoded
    exact composed
  rw [lintegral_const_mul _ hRead, lintegral_prod _ hRead.aemeasurable]
  unfold opposedBranch opposedBranchWeight
  rw [mul_assoc ((ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹)]
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) ?_)
  rw [perpIntegral_eq_reference omega0]
  refine lintegral_congr fun wF => ?_
  rw [perpIntegral_eq_reference omega0]
  rfl

/-- The Case 1 weight at a boundary pair and a parameter. -/
def opposedWeight (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (pair : PhasePoint d × PhasePoint d) (ω : OpposedParameter omega0) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    opposedBranchWeight pair.1 pair.2 ω.1 ω.2.1
      (recoverFirstOutput ω.1 ω.2.1 pair.1 pair.2.2 pair.2.1)

/-- The Case 1 readout: the complete decoded leaf state. -/
def opposedReadout (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (q : (PhasePoint d × PhasePoint d) × OpposedParameter omega0) :
    Definition73AllEdgeRealAssociatedVariables d L.incidence :=
  terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm uniqueBond
    secondBond noEmpty schedule
    (opposedJointsAt epsilon omega0 q.1.1 q.1.2 q.2.1 q.2.2.1
      (recoverFirstOutput q.2.1 q.2.2.1 q.1.1 q.1.2.2 q.1.2.1) q.2.2.2)

theorem measurable_opposedWeight (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) :
    Measurable (Function.uncurry (opposedWeight (d := d) epsilon omega0)) := by
  have hRecover := measurable_recoverFirstOutput
    (X := (PhasePoint d × PhasePoint d) × OpposedParameter omega0)
    (timeF := fun q => q.2.1) (timeG := fun q => q.2.2.1) (anchor := fun q => q.1.1)
    (yG := fun q => q.1.2.2) (xG := fun q => q.1.2.1)
    measurable_snd.fst measurable_snd.snd.fst measurable_fst.fst measurable_fst.snd.snd
    measurable_fst.snd.fst
  have hWeight := measurable_opposedBranchWeight
    (X := (PhasePoint d × PhasePoint d) × OpposedParameter omega0)
    (anchor := fun q => q.1.1) (boundary := fun q => q.1.2) (timeF := fun q => q.2.1)
    (timeG := fun q => q.2.2.1)
    (yF := fun q => recoverFirstOutput q.2.1 q.2.2.1 q.1.1 q.1.2.2 q.1.2.1)
    measurable_fst.fst measurable_fst.snd measurable_snd.fst measurable_snd.snd.fst hRecover
  have composed := (measurable_const (a := ENNReal.ofReal (epsilon ^ (d - 1)) *
    ENNReal.ofReal (epsilon ^ (d - 1)))).mul hWeight
  exact composed

theorem measurable_opposedReadout (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d) :
    Measurable (opposedReadout L lwf F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty schedule epsilon omega0) := by
  have hRecover := measurable_recoverFirstOutput
    (X := (PhasePoint d × PhasePoint d) × OpposedParameter omega0)
    (timeF := fun q => q.2.1) (timeG := fun q => q.2.2.1) (anchor := fun q => q.1.1)
    (yG := fun q => q.1.2.2) (xG := fun q => q.1.2.1)
    measurable_snd.fst measurable_snd.snd.fst measurable_fst.fst measurable_fst.snd.snd
    measurable_fst.snd.fst
  have hJoints := measurable_opposedJointsAt
    (X := (PhasePoint d × PhasePoint d) × OpposedParameter omega0) epsilon omega0
    (anchor := fun q => q.1.1) (boundary := fun q => q.1.2) (timeF := fun q => q.2.1)
    (timeG := fun q => q.2.2.1)
    (yF := fun q => recoverFirstOutput q.2.1 q.2.2.1 q.1.1 q.1.2.2 q.1.2.1)
    (v := fun q => q.2.2.2)
    measurable_fst.fst measurable_fst.snd measurable_snd.fst measurable_snd.snd.fst hRecover
    measurable_snd.snd.snd
  have composed := (measurable_terminalPairDecoder L lwf F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty schedule).fun_comp hJoints
  exact composed

/-- **Printed Case 1 as one parameter integral.** -/
theorem opposed_density_eq_readout (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 P
        pair =
      ∫⁻ ω, opposedWeight epsilon omega0 pair ω *
        P (opposedReadout L lwf F G different exhaustive presentations bond bondForm uniqueBond
          secondBond noEmpty schedule epsilon omega0 (pair, ω))
        ∂opposedParameterMeasure omega0 := by
  have hWeight := (measurable_opposedWeight epsilon omega0).fun_comp
    (measurable_prodMk_left (x := pair))
  have hReadout := hP.fun_comp ((measurable_opposedReadout L lwf F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0).fun_comp
    (measurable_prodMk_left (x := pair)))
  have hInt : Measurable (fun ω : OpposedParameter omega0 =>
      opposedWeight epsilon omega0 pair ω *
        P (opposedReadout L lwf F G different exhaustive presentations bond bondForm uniqueBond
          secondBond noEmpty schedule epsilon omega0 (pair, ω))) :=
    hWeight.mul hReadout
  have hcc : ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  haveI := sFinite_referenceFiberPair omega0
  rw [opposed_orderedBoundaryDensity_eq]
  unfold opposedParameterMeasure
  rw [lintegral_volume_prod_three ((volume : Measure (ReferenceFiber omega0)).prod
      (volume : Measure (ReferenceFiber omega0))) hInt, ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun timeF => ?_
  rw [← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun timeG => ?_
  rw [opposedBranch_eq_reference L lwf F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty schedule epsilon omega0 hP,
    ← lintegral_const_mul' _ _ hcc]
  refine lintegral_congr fun v => ?_
  rw [← mul_assoc]
  rfl

end Branch

end Opposed

/-! ## The kernel of a serial leaf -/

section GeometryKernel

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- **The explicit s-finite kernel of a serial `{33B}` leaf**, from the
ordered boundary pair (first `F`'s fixed top, second `G`'s fixed bottom) to
the leaf state. -/
def Geometry.kernel (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) :
    Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  match g with
  | .bothSerial F G different exhaustive presentations bond bondForm uniqueBond _ secondBond _
      noEmpty _ _ =>
      weightedReadoutKernel (opposedParameterMeasure omega0) (opposedWeight epsilon omega0)
        (opposedReadout L lwf F G different exhaustive presentations bond bondForm uniqueBond
          secondBond noEmpty (canonicalSchedule lwf) epsilon omega0)
  | .topSerial F G different exhaustive presentations bond bondForm uniqueBond _ secondBond _
      noEmpty _ _ =>
      weightedReadoutKernel (crossParameterMeasure omega0)
        (crossWeight epsilon omega0 Prod.fst Prod.snd bottomZeta)
        (crossReadout epsilon omega0 Prod.fst Prod.snd bottomZeta
          (fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
            (jointF, jointG)))
  | .bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      weightedReadoutKernel (crossParameterMeasure omega0)
        (crossWeight epsilon omega0 topFirst topSecond topZeta)
        (crossReadout epsilon omega0 topFirst topSecond topZeta
          (fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive
            (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
              firstBond secondBond fixed_shape noEmpty hCF hCG)
            bond bondForm uniqueBond
            (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
              uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
            noEmpty (canonicalSchedule lwf)
            (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))))

instance Geometry.isSFiniteKernel_kernel (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) : IsSFiniteKernel (g.kernel d epsilon omega0) := by
  cases g <;> exact isSFiniteKernel_weightedReadoutKernel _ _ _

/-- **The kernel integrates every measurable test to the explicit density**,
at every ordered boundary pair. -/
theorem Geometry.lintegral_kernel (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ state, P state ∂g.kernel d epsilon omega0 pair = g.density d epsilon omega0 P pair := by
  cases g with
  | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact (lintegral_weightedReadoutKernel (opposedParameterMeasure omega0)
        (measurable_opposedWeight epsilon omega0)
        (measurable_opposedReadout L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty (canonicalSchedule lwf) epsilon omega0) hP pair).trans
        (opposed_density_eq_readout L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty (canonicalSchedule lwf) epsilon omega0 hP pair).symm
  | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      have hT : Measurable (fun p : ContactJoint d × ContactJoint d =>
          terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
            uniqueBond secondBond noEmpty (canonicalSchedule lwf) (p.1, p.2)) :=
        measurable_terminalPairDecoder L lwf F G different exhaustive presentations bond
          bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
      exact (lintegral_weightedReadoutKernel (crossParameterMeasure omega0)
        (measurable_crossWeight epsilon omega0 measurable_fst measurable_snd
          measurable_bottomZeta)
        (measurable_crossReadout epsilon omega0 measurable_fst measurable_snd
          measurable_bottomZeta
          (T := fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive
            presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
            (jointF, jointG)) hT) hP pair).trans
        (crossBottom_density_eq_readout L lwf F G different exhaustive bond bondForm uniqueBond
          noEmpty (canonicalSchedule lwf) presentations secondBond epsilon omega0 hP pair).symm
  | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      have hT : Measurable (fun p : ContactJoint d × ContactJoint d =>
          terminalPairDecoder L lwf F G different exhaustive
            (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
              firstBond secondBond fixed_shape noEmpty hCF hCG)
            bond bondForm uniqueBond
            (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
              uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
            noEmpty (canonicalSchedule lwf)
            (reverseSwapJoint p.2, orientJoint 0 (reverseSwapJoint p.1))) := by
        have composed := (measurable_terminalPairDecoder L lwf F G different exhaustive
          (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
            firstBond secondBond fixed_shape noEmpty hCF hCG)
          bond bondForm uniqueBond
          (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
            uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
          noEmpty (canonicalSchedule lwf) (d := d)).fun_comp measurable_reversedJoints
        exact composed
      exact (lintegral_weightedReadoutKernel (crossParameterMeasure omega0)
        (measurable_crossWeight epsilon omega0 measurable_topFirst measurable_topSecond
          measurable_topZeta)
        (measurable_crossReadout epsilon omega0 measurable_topFirst measurable_topSecond
          measurable_topZeta
          (T := fun jointF jointG => terminalPairDecoder L lwf F G different exhaustive
            (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
              firstBond secondBond fixed_shape noEmpty hCF hCG)
            bond bondForm uniqueBond
            (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
              uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
            noEmpty (canonicalSchedule lwf)
            (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))) hT) hP pair).trans
        (crossTop_density_eq_readout L lwf F G different exhaustive bond bondForm uniqueBond
          noEmpty (canonicalSchedule lwf) _ _ epsilon omega0 hP pair).symm

end GeometryKernel

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
