module

public import Boltzmann.HardSphere.ModifiedDynamicsAERealization
public import Boltzmann.HardSphere.Proposition45

/-!
# Flow maps and fiber sums for almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Definition 3.15 and Remark 3.16, printed
pages 29-30; Proposition 4.5(1), printed page 35; Definition 4.1, printed
page 34.

Proposition 4.5(1) defines the E- and T-dynamics for almost every initial
configuration, not for every one.  The total carrier
`ModifiedDynamicsRealization`, which selects a certificate at every initial
configuration, is provably uninhabited for the E-dynamics
(`not_nonempty_extendedDynamicsRealization_twoParticles_unitDiameter`), so
every Section-4 object that stores it is empty there.  The repaired carrier
`ModifiedDynamicsAERealization` selects certificates off a null exceptional
set and is proved equivalent to almost-everywhere existence.

This file gives that carrier the machinery Section 4 consumes from the total
one: the flow map of equation (3.4), frozen on the exceptional set; its
fibers; fiber summability; the signed and the extended-nonnegative fiber
sums; and the `L^1` integral-preservation witness of Proposition 4.5(4).
Every definition mirrors the total one declaration for declaration.

It then proves that a total realization, viewed as an almost-everywhere one
with empty exceptional set, has literally the same flow map, fibers, fiber
sums and `L^1` witnesses.  So a Section-4 statement restated on the repaired
carrier specializes to the present one on total realizations.

This is the foundation for restating Definitions 4.6 and 4.8 on the repaired
carrier.  The restatement itself touches the shared Section-4 modules and is
not made here.  Freezing the flow on the exceptional null set is a choice of
representative; it changes no integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal ENNReal Classical

noncomputable section

namespace ModifiedDynamicsAERealization

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}

/-! ## The flow map of equation (3.4)

`ModifiedDynamicsAERealization.flowMap` already evaluates the selected
certificate off the exceptional set and freezes the state on it.  The two
evaluation lemmas below expose that case split. -/

theorem flowMap_of_notMem (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) {z0 : Boltzmann.Configuration d N} (h : z0 ∉ realization.exceptional) :
    realization.flowMap t z0 = (realization.certificate z0 h).trajectory t :=
  realization.flowMapWithFallback_apply_of_not_mem (fun _ state => state) t z0 h

theorem flowMap_of_mem (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) {z0 : Boltzmann.Configuration d N} (h : z0 ∈ realization.exceptional) :
    realization.flowMap t z0 = z0 := by
  simp only [flowMap, flowMapWithFallback, dite_eq_right (not_not.mpr h)]

/-- Off the null exceptional set the flow map is the selected certified
trajectory, so it agrees with it almost everywhere. -/
theorem flowMap_ae_eq_certificate (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      ∃ h : z0 ∉ realization.exceptional,
        realization.flowMap t z0 = (realization.certificate z0 h).trajectory t := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with z0 outside
  exact ⟨outside, realization.flowMap_of_notMem t outside⟩

/-! ## Fibers and fiber sums -/

/-- The fiber of the flow map above a final configuration. -/
def preimageSet (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N) : Set (Boltzmann.Configuration d N) :=
  {z0 | realization.flowMap t z0 = z}

/-- A preimage occurring as one summand of equation (3.4). -/
abbrev Preimage (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N) :=
  {z0 : Boltzmann.Configuration d N // z0 ∈ realization.preimageSet t z}

@[simp]
theorem mem_preimageSet_iff {realization : ModifiedDynamicsAERealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N} :
    z0 ∈ realization.preimageSet t z ↔ realization.flowMap t z0 = z :=
  Iff.rfl

/-- Package an equality `H^Pro(t)(z0) = z` as an index of the sum in (3.4). -/
def preimageOfEq {realization : ModifiedDynamicsAERealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N}
    (h : realization.flowMap t z0 = z) : realization.Preimage t z :=
  ⟨z0, h⟩

@[simp]
theorem preimageOfEq_val {realization : ModifiedDynamicsAERealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N}
    (h : realization.flowMap t z0 = z) :
    (preimageOfEq h : Boltzmann.Configuration d N) = z0 :=
  rfl

/-- Summability of every displayed fiber series in equation (3.4). -/
def FiberSummable (realization : ModifiedDynamicsAERealization epsilon Pro) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E) : Prop :=
  ∀ z : Boltzmann.Configuration d N,
    Summable (fun z0 : realization.Preimage t z => f z0.1)

/-- Equation (3.4) as the summable series over the fiber. -/
noncomputable def flowOperator (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (_summable : realization.FiberSummable t f)
    (z : Boltzmann.Configuration d N) : E :=
  ∑' z0 : realization.Preimage t z, f z0.1

theorem flowOperator_eq_tsum (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (summable : realization.FiberSummable t f)
    (z : Boltzmann.Configuration d N) :
    realization.flowOperator t f summable z =
      ∑' z0 : realization.Preimage t z, f z0.1 :=
  rfl

/-- The extended-nonnegative fiber sum. -/
noncomputable def flowOperatorENNReal (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) : ℝ≥0∞ :=
  ∑' z0 : realization.Preimage t z, f z0.1

theorem le_flowOperatorENNReal (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ≥0∞)
    {z z0 : Boltzmann.Configuration d N}
    (hpreimage : realization.flowMap t z0 = z) :
    f z0 ≤ realization.flowOperatorENNReal t f z := by
  let preimage : realization.Preimage t z := preimageOfEq hpreimage
  simpa [flowOperatorENNReal, preimage] using
    (ENNReal.le_tsum (f := fun input : realization.Preimage t z => f input.1) preimage)

/-! ## The `L^1` integral-preservation witness of Proposition 4.5(4) -/

/-- One signed fiber sum is integrable with the same integral as its input. -/
structure L1IntegralWitness (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ) : Prop where
  fiberSummable : realization.FiberSummable t f
  transportedIntegrable : Integrable (realization.flowOperator t f fiberSummable)
  integral_eq :
    (∫ z, realization.flowOperator t f fiberSummable z ∂volume) = ∫ z, f z ∂volume

/-- The real-valued `L^1` integral-preservation claim of equation (4.4). -/
def PreservesL1Integral (realization : ModifiedDynamicsAERealization epsilon Pro) : Prop :=
  ∀ (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ),
    Integrable f → realization.L1IntegralWitness t f

/-! ## Total realizations as almost-everywhere realizations -/

/-- A total realization is an almost-everywhere one with empty exceptional
set. -/
def ofTotal (realization : ModifiedDynamicsRealization epsilon Pro) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := ∅
  exceptional_null := measure_empty
  certificate z0 _ := realization.certificate z0

@[simp]
theorem ofTotal_flowMap (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0) :
    (ofTotal realization).flowMap t = modifiedFlowMap realization t := by
  funext z0
  simp only [flowMap, flowMapWithFallback, ofTotal, dite_eq_left (Set.notMem_empty z0)]
  rfl

theorem ofTotal_mem_preimageSet_iff (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (z z0 : Boltzmann.Configuration d N) :
    z0 ∈ (ofTotal realization).preimageSet t z ↔
      z0 ∈ modifiedFlowPreimageSet realization t z := by
  simp only [mem_preimageSet_iff, mem_modifiedFlowPreimageSet_iff, ofTotal_flowMap]

/-- The fibers of a total realization and of its almost-everywhere view are
the same set of initial configurations. -/
def ofTotalPreimageEquiv (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N) :
    (ofTotal realization).Preimage t z ≃ ModifiedFlowPreimage realization t z :=
  Equiv.subtypeEquivRight fun z0 => ofTotal_mem_preimageSet_iff realization t z z0

@[simp]
theorem ofTotalPreimageEquiv_val (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N)
    (z0 : (ofTotal realization).Preimage t z) :
    ((ofTotalPreimageEquiv realization t z) z0).1 = z0.1 :=
  rfl

theorem ofTotal_fiberSummable_iff (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E) :
    (ofTotal realization).FiberSummable t f ↔ ModifiedFlowFiberSummable realization t f := by
  refine forall_congr' fun z => ?_
  exact (ofTotalPreimageEquiv realization t z).summable_iff
    (f := fun z0 : ModifiedFlowPreimage realization t z => f z0.1)

/-- The signed fiber sums agree. -/
theorem ofTotal_flowOperator (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (summable : (ofTotal realization).FiberSummable t f)
    (summable' : ModifiedFlowFiberSummable realization t f)
    (z : Boltzmann.Configuration d N) :
    (ofTotal realization).flowOperator t f summable z =
      modifiedFlowOperator realization t f summable' z :=
  (ofTotalPreimageEquiv realization t z).tsum_eq
    (fun z0 : ModifiedFlowPreimage realization t z => f z0.1)

/-- The extended-nonnegative fiber sums agree. -/
theorem ofTotal_flowOperatorENNReal (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) :
    (ofTotal realization).flowOperatorENNReal t f z =
      modifiedFlowOperatorENNReal realization t f z :=
  (ofTotalPreimageEquiv realization t z).tsum_eq
    (fun z0 : ModifiedFlowPreimage realization t z => f z0.1)

/-- The `L^1` witnesses agree. -/
theorem ofTotal_l1IntegralWitness_iff (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ) :
    (ofTotal realization).L1IntegralWitness t f ↔
      ModifiedFlowL1IntegralWitness realization t f := by
  constructor
  · rintro ⟨hs, hi, he⟩
    have hs' := (ofTotal_fiberSummable_iff realization t f).1 hs
    have hfun : (ofTotal realization).flowOperator t f hs =
        modifiedFlowOperator realization t f hs' :=
      funext fun z => ofTotal_flowOperator realization t f hs hs' z
    exact ⟨hs', hfun ▸ hi, hfun ▸ he⟩
  · rintro ⟨hs', hi, he⟩
    have hs := (ofTotal_fiberSummable_iff realization t f).2 hs'
    have hfun : (ofTotal realization).flowOperator t f hs =
        modifiedFlowOperator realization t f hs' :=
      funext fun z => ofTotal_flowOperator realization t f hs hs' z
    exact ⟨hs, hfun ▸ hi, hfun ▸ he⟩

theorem ofTotal_preservesL1Integral_iff (realization : ModifiedDynamicsRealization epsilon Pro) :
    (ofTotal realization).PreservesL1Integral ↔ ModifiedFlowPreservesL1Integral realization :=
  forall_congr' fun t => forall_congr' fun f => imp_congr_right fun _ =>
    ofTotal_l1IntegralWitness_iff realization t f

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
