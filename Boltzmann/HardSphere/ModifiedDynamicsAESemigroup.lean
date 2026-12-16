module

public import Boltzmann.HardSphere.ModifiedDynamicsAEPiecewiseLiouville

/-!
# Proposition 4.5(3): the flow and transport semigroup laws

Locked source: arXiv:2408.07818v3, Proposition 4.5(3) and equation (4.3),
printed page 35; Remark 3.16, printed page 30; Appendix A.

Equation (4.3) states `H(t+s) = H(t) H(s)` and `S(t+s) = S(t) S(s)` for the
E-dynamics, and the paper notes that the T-dynamics need not satisfy them.
On an almost-everywhere realization the flow law holds off the exceptional
set exactly when three properties of the selected certificates hold: the
good set is forward invariant, the certificate at a good point is unique,
and the time shift of a certified trajectory is the certificate at the
shifted point.  These are the time-homogeneity of the governing property
(true for the E-rule, false for the history-dependent T-rule) and Remark
3.16's uniqueness.  This file records them as `SemigroupData`, proves the
flow law everywhere (the exceptional set is frozen), and derives the
transport law of (3.4) from it when the fibers are finite.

The uniqueness clause is supplied by `ofWellDefinedAE'`, which builds a
realization from Remark 3.16's almost-everywhere well-definedness with the
non-unique points placed in the exceptional set.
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

/-- **The data behind equation (4.3).**  Forward invariance of the good set,
uniqueness of the certificate at good points, and time-homogeneity: the
shift of a certified trajectory is the certificate at the shifted point. -/
structure SemigroupData (realization : ModifiedDynamicsAERealization epsilon Pro) : Prop where
  invariant : ∀ z0, z0 ∉ realization.exceptional → ∀ s : ℝ≥0,
    realization.flowMap s z0 ∉ realization.exceptional
  unique : ∀ z0 (h : z0 ∉ realization.exceptional)
    (other : ModifiedDynamicsCertificate epsilon Pro z0),
    other.trajectory = (realization.certificate z0 h).trajectory
  shift : ∀ z0 (h : z0 ∉ realization.exceptional) (s : ℝ≥0),
    ∃ shifted : ModifiedDynamicsCertificate epsilon Pro (realization.flowMap s z0),
      ∀ t : ℝ≥0, shifted.trajectory t = (realization.certificate z0 h).trajectory (t + s)

/-- Finite fibers at every time. -/
def FiniteFibers (realization : ModifiedDynamicsAERealization epsilon Pro) : Prop :=
  ∀ (t : ℝ≥0) (z : Boltzmann.Configuration d N), Finite (realization.Preimage t z)

theorem fiberSummable_of_finiteFibers {realization : ModifiedDynamicsAERealization epsilon Pro}
    (hfin : realization.FiniteFibers) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) : realization.FiberSummable t f := by
  intro z
  haveI := hfin t z
  exact Summable.of_finite

namespace SemigroupData

variable {realization : ModifiedDynamicsAERealization epsilon Pro}
  (data : realization.SemigroupData)

include data in
/-- **The E-flow law of (4.3)**: `H(t+s) = H(t) H(s)`, everywhere. -/
theorem flowMap_add (t s : ℝ≥0) (z0 : Boltzmann.Configuration d N) :
    realization.flowMap (t + s) z0 = realization.flowMap t (realization.flowMap s z0) := by
  by_cases h : z0 ∈ realization.exceptional
  · rw [realization.flowMap_of_mem _ h, realization.flowMap_of_mem _ h,
      realization.flowMap_of_mem _ h]
  · have h1 := data.invariant z0 h s
    obtain ⟨shifted, hshifted⟩ := data.shift z0 h s
    rw [realization.flowMap_of_notMem _ h, realization.flowMap_of_notMem _ h1,
      ← data.unique _ h1 shifted, hshifted]

include data in
/-- The fiber above `z` at time `t + s` splits into the fibers at time `s`
above the points of the fiber at time `t`. -/
def preimageSigmaEquiv (t s : ℝ≥0) (z : Boltzmann.Configuration d N) :
    realization.Preimage (t + s) z ≃
      Σ z1 : realization.Preimage t z, realization.Preimage s z1.1 where
  toFun z0 := ⟨⟨realization.flowMap s z0.1, by
      rw [mem_preimageSet_iff, ← data.flowMap_add t s z0.1]; exact z0.2⟩, ⟨z0.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by
    rw [mem_preimageSet_iff, data.flowMap_add t s p.2.1]
    have h2 : realization.flowMap s p.2.1 = p.1.1 := p.2.2
    rw [h2]
    exact p.1.2⟩
  left_inv z0 := rfl
  right_inv p := by
    obtain ⟨⟨z1, hz1⟩, ⟨z0, hz0⟩⟩ := p
    have h : realization.flowMap s z0 = z1 := hz0
    subst h
    rfl

include data in
/-- **The E-transport law of (4.3)**: `S(t+s) f = S(t) (S(s) f)`, for finite
fibers. -/
theorem flowOperator_add (hfin : realization.FiniteFibers) (t s : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) (z : Boltzmann.Configuration d N) :
    realization.flowOperator (t + s) f (fiberSummable_of_finiteFibers hfin (t + s) f) z =
      realization.flowOperator t
        (realization.flowOperator s f (fiberSummable_of_finiteFibers hfin s f))
        (fiberSummable_of_finiteFibers hfin t _) z := by
  simp only [flowOperator_eq_tsum]
  haveI : Finite (realization.Preimage (t + s) z) := hfin (t + s) z
  haveI : Finite (realization.Preimage t z) := hfin t z
  haveI : ∀ z1 : realization.Preimage t z, Finite (realization.Preimage s z1.1) :=
    fun z1 => hfin s z1.1
  letI : Fintype (realization.Preimage (t + s) z) := Fintype.ofFinite _
  letI : Fintype (realization.Preimage t z) := Fintype.ofFinite _
  letI : ∀ z1 : realization.Preimage t z, Fintype (realization.Preimage s z1.1) :=
    fun z1 => Fintype.ofFinite _
  rw [tsum_fintype, tsum_fintype]
  simp_rw [tsum_fintype]
  rw [← (data.preimageSigmaEquiv t s z).symm.sum_comp, Fintype.sum_sigma]
  rfl

end SemigroupData

/-- A Liouville decomposition at every time gives finite fibers. -/
theorem finiteFibers_of_piecewise (realization : ModifiedDynamicsAERealization epsilon Pro)
    (P : ∀ t : ℝ≥0, realization.PiecewiseMeasurePreservingFlow t) :
    realization.FiniteFibers :=
  fun t z => Finite.of_equiv _ ((P t).fiberEquiv z)

/-! ## Uniqueness from Remark 3.16 -/

/-- The realization built from almost-everywhere well-definedness with the
non-unique points placed in the exceptional set. -/
def ofWellDefinedAE' (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := {z0 | ¬ ModifiedDynamicsWellDefinedAt epsilon Pro z0}
  exceptional_null := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [wellDefined] with z0 hz0
    exact not_not.mpr hz0
  certificate z0 h := (not_not.mp h).choose

theorem ofWellDefinedAE'_unique (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro)
    (z0 : Boltzmann.Configuration d N) (h : z0 ∉ (ofWellDefinedAE' wellDefined).exceptional)
    (other : ModifiedDynamicsCertificate epsilon Pro z0) :
    other.trajectory = ((ofWellDefinedAE' wellDefined).certificate z0 h).trajectory :=
  (not_not.mp h).choose_spec other

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
