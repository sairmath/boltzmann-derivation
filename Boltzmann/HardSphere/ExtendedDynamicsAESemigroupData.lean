module

public import Boltzmann.HardSphere.TrajectoryTimeShift
public import Boltzmann.HardSphere.ModifiedDynamicsAESemigroup
public import Boltzmann.HardSphere.TruncatedDomainAE

/-!
# The semigroup data of the E-dynamics: shift and uniqueness discharged

Locked source: arXiv:2408.07818v3, Proposition 4.5(3) and equation (4.3),
printed page 35; Remark 3.16, printed page 30; Definition 4.1, printed page
34.

`ModifiedDynamicsAESemigroup.lean` derives both laws of (4.3) from three
properties of a realization: forward invariance of the good set, uniqueness
of the certificate at good points, and time-homogeneity.  For the
E-dynamics, time-homogeneity is `ExtendedDynamicsCertificate.shift`, and
uniqueness holds on the realization `ofWellDefinedAE'` built from Remark
3.16.  This file records that the semigroup data of that E-realization
reduces to forward invariance of its good set alone, and states equation
(4.3) for the E-flow and E-transport under that one hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}

namespace ExtendedDynamicsAERealization

/-- Forward invariance of the good set of an E-realization. -/
def GoodSetInvariant (realization : ExtendedDynamicsAERealization d N epsilon) : Prop :=
  ∀ z0, z0 ∉ realization.exceptional → ∀ s : ℝ≥0,
    realization.flowMap s z0 ∉ realization.exceptional

/-- Uniqueness of the certificate at good points. -/
def UniqueOnGoodSet (realization : ExtendedDynamicsAERealization d N epsilon) : Prop :=
  ∀ z0 (h : z0 ∉ realization.exceptional)
    (other : ExtendedDynamicsCertificate epsilon z0),
    other.trajectory = (realization.certificate z0 h).trajectory

/-- **Time-homogeneity of the E-dynamics.**  The shift clause of the semigroup
data holds for every E-realization. -/
theorem shift_clause (realization : ExtendedDynamicsAERealization d N epsilon)
    (z0 : Boltzmann.Configuration d N) (h : z0 ∉ realization.exceptional) (s : ℝ≥0) :
    ∃ shifted : ExtendedDynamicsCertificate epsilon (realization.flowMap s z0),
      ∀ t : ℝ≥0, shifted.trajectory t = (realization.certificate z0 h).trajectory (t + s) := by
  have hflow : realization.flowMap s z0 = (realization.certificate z0 h).trajectory s :=
    realization.flowMap_of_notMem s h
  rw [hflow]
  exact ⟨ExtendedDynamicsCertificate.shift (realization.certificate z0 h) s, fun _ => rfl⟩

/-- **The semigroup data of an E-realization** from invariance and uniqueness
of its good set; time-homogeneity is supplied by the certificate shift. -/
theorem semigroupData_of_invariant_of_unique
    (realization : ExtendedDynamicsAERealization d N epsilon)
    (hinv : realization.GoodSetInvariant) (huniq : realization.UniqueOnGoodSet) :
    realization.SemigroupData where
  invariant := hinv
  unique := huniq
  shift := realization.shift_clause

/-- The E-realization of Remark 3.16 with the non-unique points placed in the
exceptional set. -/
def ofWellDefinedAE' (wellDefined : ExtendedDynamicsWellDefinedAE d N epsilon) :
    ExtendedDynamicsAERealization d N epsilon :=
  ModifiedDynamicsAERealization.ofWellDefinedAE' wellDefined

theorem ofWellDefinedAE'_uniqueOnGoodSet (wellDefined : ExtendedDynamicsWellDefinedAE d N epsilon) :
    (ofWellDefinedAE' wellDefined).UniqueOnGoodSet :=
  fun z0 h other => ModifiedDynamicsAERealization.ofWellDefinedAE'_unique wellDefined z0 h other

/-- **The semigroup data of the Remark-3.16 E-realization reduces to forward
invariance of its good set.** -/
theorem semigroupData_ofWellDefinedAE'
    (wellDefined : ExtendedDynamicsWellDefinedAE d N epsilon)
    (hinv : (ofWellDefinedAE' wellDefined).GoodSetInvariant) :
    (ofWellDefinedAE' wellDefined).SemigroupData :=
  semigroupData_of_invariant_of_unique _ hinv (ofWellDefinedAE'_uniqueOnGoodSet wellDefined)

/-- **Equation (4.3), the E-flow law**, on the Remark-3.16 E-realization from
forward invariance. -/
theorem flowMap_add_ofWellDefinedAE'
    (wellDefined : ExtendedDynamicsWellDefinedAE d N epsilon)
    (hinv : (ofWellDefinedAE' wellDefined).GoodSetInvariant)
    (t s : ℝ≥0) (z0 : Boltzmann.Configuration d N) :
    (ofWellDefinedAE' wellDefined).flowMap (t + s) z0 =
      (ofWellDefinedAE' wellDefined).flowMap t ((ofWellDefinedAE' wellDefined).flowMap s z0) :=
  (semigroupData_ofWellDefinedAE' wellDefined hinv).flowMap_add t s z0

/-- **Equation (4.3), the E-transport law**, from forward invariance and finite
fibers. -/
theorem flowOperator_add_ofWellDefinedAE'
    (wellDefined : ExtendedDynamicsWellDefinedAE d N epsilon)
    (hinv : (ofWellDefinedAE' wellDefined).GoodSetInvariant)
    (hfin : (ofWellDefinedAE' wellDefined).FiniteFibers)
    (t s : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ) (z : Boltzmann.Configuration d N) :
    (ofWellDefinedAE' wellDefined).flowOperator (t + s) f
        (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers hfin (t + s) f) z =
      (ofWellDefinedAE' wellDefined).flowOperator t
        ((ofWellDefinedAE' wellDefined).flowOperator s f
          (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers hfin s f))
        (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers hfin t _) z :=
  (semigroupData_ofWellDefinedAE' wellDefined hinv).flowOperator_add hfin t s f z

end ExtendedDynamicsAERealization

end

end Boltzmann.HardSphere
