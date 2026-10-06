module

public import Boltzmann.HardSphere.ExtendedOriginalTrajectory
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow
public import Boltzmann.HardSphere.TruncatedDomainAE
public import Boltzmann.HardSphere.Proposition45

/-!
# Proposition 4.5(2) on the almost-everywhere E-realization

Locked source: arXiv:2408.07818v3, Proposition 4.5(2), printed page 35;
Definition 1.1 and Proposition 1.2, printed pages 3-5; Appendix A, printed
pages 186-188.

Proposition 4.5(2) states that on `D_N` the E-dynamics coincide with the
O-dynamics, `H^E_N(t) = H_N(t)`, and `S^E_N(t) f = S_N(t) f` for `f`
supported in `D_N`.  Appendix A proves it from strict initial separation,
and `ExtendedOriginalTrajectory.lean` records that proof: an E-certificate
with finite collision histories from strictly separated regular initial data
is the original trajectory.

This file states both halves on the almost-everywhere E-realization.  The
flow-map half is immediate on the agreement domain (regular, strictly
separated, non-exceptional initial data).  The transport half is proved
pointwise, not only almost everywhere: for an input supported in the
agreement domain, the fiber of the E-flow map above `z` carries at most one
point of the support, the original preimage of `z`, so the fiber sum of
(3.4) is the zero-extended original transport.

Finite collision histories are Proposition 4.5(5); they are taken as a
hypothesis on the realization.  The paper's non-strict domain `D_N` differs
from the strict domain by the contact boundary, which is not treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal Classical

noncomputable section

variable {d N : ℕ} {epsilon bound : ℝ}

/-- Strict pairwise separation of the initial data, Appendix A's hypothesis. -/
def StrictNonoverlap (epsilon : ℝ) (z : Boltzmann.Configuration d N) : Prop :=
  ∀ i j : Fin N, i ≠ j →
    epsilon < dist (Boltzmann.position (z i)) (Boltzmann.position (z j))

namespace ExtendedDynamicsAERealization

variable (realization : ExtendedDynamicsAERealization d N epsilon)

/-- Proposition 4.5(5)'s finite collision histories, on the selected
certificates. -/
def FiniteCollisionHistories : Prop :=
  ∀ z0 (h : z0 ∉ realization.exceptional) (horizon : ℝ≥0),
    (collisionTimesUpTo epsilon (realization.certificate z0 h).trajectory horizon).Finite

variable (original : OriginalHardSphereFlowCertificate d N epsilon bound)

/-- The domain on which the E- and O-dynamics are compared: regular for the
original flow, strictly separated, and not exceptional for the E-realization. -/
def agreementDomain : Set (Boltzmann.Configuration d N) :=
  {z0 | z0 ∈ originalRegularSet d N epsilon original.exceptional ∧
    StrictNonoverlap epsilon z0 ∧ z0 ∉ realization.exceptional}

theorem mem_agreementDomain {z0 : Boltzmann.Configuration d N} :
    z0 ∈ realization.agreementDomain original ↔
      z0 ∈ originalRegularSet d N epsilon original.exceptional ∧
        StrictNonoverlap epsilon z0 ∧ z0 ∉ realization.exceptional :=
  Iff.rfl

/-- The regular point carried by a point of the agreement domain. -/
def regularOfMem {z0 : Boltzmann.Configuration d N}
    (h : z0 ∈ realization.agreementDomain original) :
    OriginalRegularConfiguration d N epsilon original.exceptional :=
  ⟨z0, h.1⟩

/-- **The flow-map half of Proposition 4.5(2).**  On the agreement domain the
E-flow map is the original flow. -/
theorem flowMap_eq_original (finite : realization.FiniteCollisionHistories)
    {z0 : Boltzmann.Configuration d N} (h : z0 ∈ realization.agreementDomain original)
    (t : ℝ≥0) :
    realization.flowMap t z0 = original.trajectory (realization.regularOfMem original h) t := by
  rw [realization.flowMap_of_notMem t h.2.2]
  exact congrFun
    (ExtendedDynamicsCertificate.trajectory_eq_original_of_strict_initial original
      (realization.regularOfMem original h) (realization.certificate z0 h.2.2)
      (finite z0 h.2.2) h.2.1) t

theorem flowMap_eq_flow (finite : realization.FiniteCollisionHistories)
    {z0 : Boltzmann.Configuration d N} (h : z0 ∈ realization.agreementDomain original)
    (t : ℝ≥0) :
    realization.flowMap t z0 = (original.flow t (realization.regularOfMem original h) :
      Boltzmann.Configuration d N) :=
  realization.flowMap_eq_original original finite h t

/-- Inputs supported in the agreement domain. -/
def SupportedInAgreementDomain (f : Boltzmann.Configuration d N → ℝ) : Prop :=
  ∀ z0, z0 ∉ realization.agreementDomain original → f z0 = 0

/-- Two points of the agreement domain with the same E-image at time `t` are
equal: the original flow is injective. -/
theorem eq_of_flowMap_eq (finite : realization.FiniteCollisionHistories)
    {z0 z0' : Boltzmann.Configuration d N}
    (h : z0 ∈ realization.agreementDomain original)
    (h' : z0' ∈ realization.agreementDomain original) (t : ℝ≥0)
    (heq : realization.flowMap t z0 = realization.flowMap t z0') : z0 = z0' := by
  rw [realization.flowMap_eq_flow original finite h t,
    realization.flowMap_eq_flow original finite h' t] at heq
  have := (original.flow t).injective (Subtype.ext heq)
  exact congrArg Subtype.val this

/-- The original preimage of a regular point, as a candidate member of the
fiber. -/
def originalPreimage (t : ℝ≥0)
    (z : OriginalRegularConfiguration d N epsilon original.exceptional) :
    Boltzmann.Configuration d N :=
  ((original.flow t).symm z : Boltzmann.Configuration d N)

theorem flowMap_originalPreimage (finite : realization.FiniteCollisionHistories) (t : ℝ≥0)
    (z : OriginalRegularConfiguration d N epsilon original.exceptional)
    (h : originalPreimage original t z ∈ realization.agreementDomain original) :
    realization.flowMap t (originalPreimage original t z) = z := by
  rw [realization.flowMap_eq_flow original finite h t]
  show ((original.flow t) ((original.flow t).symm z) : Boltzmann.Configuration d N) = z
  rw [MeasurableEquiv.apply_symm_apply]

/-- A point of the fiber above a regular `z` lying in the agreement domain is
the original preimage. -/
theorem eq_originalPreimage_of_mem (finite : realization.FiniteCollisionHistories) (t : ℝ≥0)
    (z : OriginalRegularConfiguration d N epsilon original.exceptional)
    {z0 : Boltzmann.Configuration d N} (h : z0 ∈ realization.agreementDomain original)
    (hz0 : realization.flowMap t z0 = z) :
    z0 = originalPreimage original t z := by
  rw [realization.flowMap_eq_flow original finite h t] at hz0
  have := (original.flow t).symm_apply_apply (realization.regularOfMem original h)
  rw [Subtype.ext hz0] at this
  exact (congrArg Subtype.val this).symm

/-- A point of the fiber above a non-regular `z` is outside the agreement
domain. -/
theorem notMem_agreementDomain_of_flowMap_eq (finite : realization.FiniteCollisionHistories)
    (t : ℝ≥0) {z : Boltzmann.Configuration d N}
    (hz : z ∉ originalRegularSet d N epsilon original.exceptional)
    {z0 : Boltzmann.Configuration d N} (hz0 : realization.flowMap t z0 = z) :
    z0 ∉ realization.agreementDomain original := by
  intro h
  apply hz
  rw [← hz0, realization.flowMap_eq_flow original finite h t]
  exact (original.flow t (realization.regularOfMem original h)).2

/-- The value of the fiber sum at `z`: the input at the original preimage when
`z` is regular and that preimage lies in the agreement domain, else zero. -/
def fiberValue (f : Boltzmann.Configuration d N → ℝ) (t : ℝ≥0)
    (z : Boltzmann.Configuration d N) : ℝ :=
  if hz : z ∈ originalRegularSet d N epsilon original.exceptional then
    f (originalPreimage original t ⟨z, hz⟩)
  else 0

/-- On the fiber above `z` an input supported in the agreement domain has at
most one nonzero value, at the original preimage. -/
theorem hasSum_fiber (finite : realization.FiniteCollisionHistories)
    {f : Boltzmann.Configuration d N → ℝ}
    (hf : realization.SupportedInAgreementDomain original f) (t : ℝ≥0)
    (z : Boltzmann.Configuration d N) :
    HasSum (fun z0 : realization.Preimage t z => f z0.1)
      (fiberValue original f t z) := by
  unfold fiberValue
  split_ifs with hz
  · by_cases hmem : originalPreimage original t ⟨z, hz⟩ ∈
        realization.agreementDomain original
    · have hpre : realization.flowMap t (originalPreimage original t ⟨z, hz⟩) = z :=
        realization.flowMap_originalPreimage original finite t ⟨z, hz⟩ hmem
      let b : realization.Preimage t z := ⟨_, hpre⟩
      have := hasSum_single (f := fun z0 : realization.Preimage t z => f z0.1) b ?_
      · exact this
      · intro z0 hz0
        by_contra hne
        apply hz0
        apply Subtype.ext
        have hz0mem : z0.1 ∈ realization.agreementDomain original := by
          by_contra hnot
          exact hne (hf _ hnot)
        exact realization.eq_originalPreimage_of_mem original finite t ⟨z, hz⟩ hz0mem z0.2
    · have hzero : (fun z0 : realization.Preimage t z => f z0.1) = fun _ => 0 := by
        funext z0
        by_contra hne
        have hz0mem : z0.1 ∈ realization.agreementDomain original := by
          by_contra hnot
          exact hne (hf _ hnot)
        exact hmem (realization.eq_originalPreimage_of_mem original finite t ⟨z, hz⟩ hz0mem
          z0.2 ▸ hz0mem)
      rw [hf _ hmem, hzero]
      exact hasSum_zero
  · have hzero : (fun z0 : realization.Preimage t z => f z0.1) = fun _ => 0 := by
      funext z0
      exact hf _ (realization.notMem_agreementDomain_of_flowMap_eq original finite t hz z0.2)
    rw [hzero]
    exact hasSum_zero

theorem fiberSummable (finite : realization.FiniteCollisionHistories)
    {f : Boltzmann.Configuration d N → ℝ}
    (hf : realization.SupportedInAgreementDomain original f) (t : ℝ≥0) :
    realization.FiberSummable t f :=
  fun z => (realization.hasSum_fiber original finite hf t z).summable

/-- The zero-extended original transport agrees with the fiber value. -/
theorem originalAmbientFlowOperator_eq_fiberValue
    (f : Boltzmann.Configuration d N → ℝ) (t : ℝ≥0)
    (z : Boltzmann.Configuration d N) :
    proposition45OriginalAmbientFlowOperator original t f z =
      fiberValue original f t z := by
  unfold fiberValue
  split_ifs with hz
  · exact proposition45OriginalAmbientFlowOperator_apply_regular original t f ⟨z, hz⟩
  · unfold proposition45OriginalAmbientFlowOperator
    rw [Function.extend_apply']
    rintro ⟨w, hw⟩
    exact hz (hw ▸ w.2)

/-- **The transport half of Proposition 4.5(2)**, pointwise: for an input
supported in the agreement domain, the E-transport of (3.4) is the
zero-extended original transport. -/
theorem flowOperator_eq_originalAmbient (finite : realization.FiniteCollisionHistories)
    {f : Boltzmann.Configuration d N → ℝ}
    (hf : realization.SupportedInAgreementDomain original f) (t : ℝ≥0)
    (z : Boltzmann.Configuration d N) :
    realization.flowOperator t f (realization.fiberSummable original finite hf t) z =
      proposition45OriginalAmbientFlowOperator original t f z := by
  rw [ModifiedDynamicsAERealization.flowOperator_eq_tsum, (realization.hasSum_fiber original finite hf t z).tsum_eq,
    originalAmbientFlowOperator_eq_fiberValue original f t z]

end ExtendedDynamicsAERealization

end

end Boltzmann.HardSphere
