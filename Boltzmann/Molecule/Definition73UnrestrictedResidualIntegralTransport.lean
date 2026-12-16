module

public import Boltzmann.Molecule.Definition73LiteralResidualOrdinaryIntegral
public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Unrestricted ordinary printed-flux integral transport

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. Equations (7.3)--(7.4) use the incoming NEGATIVE PART
with the separation divided by epsilon; proof step (7.15)(ii) uses
precisely this incoming support.

At positive epsilon, failure of the existing all-atom strict incoming
condition supplies an actual atom with nonnegative incoming coefficient.
Its literal printed flux is zero, including at the grazing coefficient
zero. Thus the full original printed-flux product vanishes pointwise
outside the existing strict stratum. No contact equation is used.

This derives the ordinary-volume transport identity for ARBITRARY real
tests and kernels, removing the earlier test-support hypothesis. Both
volumes are the SAME original atom-indexed products of local output-phase
and real-time volume. On the strict stratum the actual inverse coordinates
and positive finite radial Jacobian give the usual cancellation with its
own inverse. The radial Jacobian is NEVER identified with the printed flux
away from contact. Outside the stratum the printed flux vanishes; outside
its actual residual image the existing inverse test vanishes by definition.

No test continuity, compact support, measurability or integrability is
assumed or concluded. This is an exact total Bochner identity before any
limit. It does NOT remove the compact-support hypothesis from a convergence
theorem or rule out concentration near critical fibers. It proves no
singular nullity, physical indicator or unrestricted paper Delta identity.
Every dimension, ordered phase, real clock, original bottom tuple, empty
atom carrier and empty strict stratum remains included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem printedFlux_eq_zero_of_not_incoming
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (input : ℝ × (PhasePoint d × PhasePoint d))
    (outside : input.1 ∉ definition73IncomingTimes
      (input.2.1.1 - input.2.2.1) (input.2.1.2 - input.2.2.2)) :
    definition73IncomingFlux epsilon input = 0 := by
  have coefficientNonneg : 0 ≤ ⟪input.2.1.2 - input.2.2.2,
      input.2.1.1 - input.2.2.1 + input.1 • (input.2.1.2 - input.2.2.2)⟫_ℝ :=
    not_lt.mp outside
  have printedNonneg : 0 ≤ HardSphere.collisionCoefficient input.2.1.2 input.2.2.2
      (definition73ContactNormal epsilon input) := by
    simp only [HardSphere.collisionCoefficient, definition73ContactNormal, inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le) coefficientNonneg
  simp only [definition73IncomingFlux, min_eq_right printedNonneg, neg_zero, ENNReal.ofReal_zero]

variable {M : RawIncidence} {d : ℕ}

/-- For positive epsilon, the literal all-atom printed incoming-flux
product vanishes outside the ACTUAL strict shared-history stratum. This
includes zero incoming coefficient and does not assume contact. -/
theorem definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (outside : outputs ∉ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom outputs = 0 := by
  classical
  let incoming : M.Atom → PhasePoint d × PhasePoint d := fun atom =>
    (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
  have notAll : ¬ ∀ atom : M.Atom,
      (outputs atom).2 ∈ definition73IncomingTimes
        ((incoming atom).1.1 - (incoming atom).2.1)
        ((incoming atom).1.2 - (incoming atom).2.2) := outside
  obtain ⟨atom, notIncoming⟩ := not_forall.mp notAll
  unfold definition73FixedBottomPrintedFluxProduct
  apply Finset.prod_eq_zero (Finset.mem_univ atom)
  exact printedFlux_eq_zero_of_not_incoming hepsilon
    ((outputs atom).2, incoming atom) notIncoming

/-- The actual ordinary printed-flux integral identity has NO support
restriction on either real test. Positivity of epsilon gives the missing
off-stratum zero law; inside the stratum only the radial Jacobian cancels
its own inverse. No separate integrability assertion is made. -/
theorem integral_definition73LiteralResidual_printedFlux_eq_compactTest_unrestricted
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q kernel : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    (∫ outputs,
      kernel (definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom outputs) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal * q outputs
      ∂(Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d)))) =
      ∫ residual, kernel residual *
        definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon bottom q residual
        ∂(Measure.pi fun _ : M.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  let stratum := definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  let residual := definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  let jacobian := definition73FixedBottomRadialJacobianProduct hpath presentations bottom
  let flux := definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
  let density := fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
    ((jacobian outputs)⁻¹ * flux outputs).toReal
  let inverseTest := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom q
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  change (∫ outputs, kernel (residual outputs) * (flux outputs).toReal * q outputs
      ∂originalVolume) = ∫ target, kernel target * inverseTest target ∂originalVolume
  have measurable : MeasurableSet stratum := coordinates.open_source.measurableSet
  have inverseTest_on (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (strict : outputs ∈ stratum) :
      inverseTest (residual outputs) = density outputs * q outputs := by
    have member : residual outputs ∈ residual '' stratum := ⟨outputs, strict, rfl⟩
    have inverse : coordinates.symm (residual outputs) = outputs := coordinates.left_inv strict
    change (if residual outputs ∈ residual '' stratum then
      density (coordinates.symm (residual outputs)) * q (coordinates.symm (residual outputs))
      else 0) = density outputs * q outputs
    rw [ite_eq_left member, inverse]
  have cancelDensity (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (strict : outputs ∈ stratum) :
      (jacobian outputs).toReal * density outputs = (flux outputs).toReal := by
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      hpath presentations bottom outputs strict
    have nonzero : (jacobian outputs).toReal ≠ 0 :=
      (ENNReal.toReal_pos positiveFinite.1.ne' positiveFinite.2).ne'
    change (jacobian outputs).toReal *
      ((jacobian outputs)⁻¹ * flux outputs).toReal = (flux outputs).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ nonzero, one_mul]
  have transport := schedule.integral_definition73FixedBottomLiteralPrintedResidual_radialJacobian
    hpath presentations epsilon bottom measurable (subset_refl stratum)
    (fun target => kernel target * inverseTest target)
  calc
    _ = ∫ outputs in stratum,
        kernel (residual outputs) * (flux outputs).toReal * q outputs ∂originalVolume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro outputs outside
      have zero : flux outputs = 0 :=
        definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
          hpath presentations hepsilon bottom outputs outside
      simp only [zero, ENNReal.toReal_zero, mul_zero, zero_mul]
    _ = ∫ outputs in stratum,
        (jacobian outputs).toReal *
          (kernel (residual outputs) * inverseTest (residual outputs)) ∂originalVolume := by
      apply setIntegral_congr_fun measurable
      intro outputs strict
      change kernel (residual outputs) * (flux outputs).toReal * q outputs =
        (jacobian outputs).toReal *
          (kernel (residual outputs) * inverseTest (residual outputs))
      rw [inverseTest_on outputs strict]
      calc
        _ = kernel (residual outputs) *
            ((jacobian outputs).toReal * density outputs) * q outputs := by
              rw [cancelDensity outputs strict]
        _ = _ := by ring
    _ = ∫ target in residual '' stratum,
        kernel target * inverseTest target ∂originalVolume := transport.symm
    _ = ∫ target, kernel target * inverseTest target ∂originalVolume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro target outside
      have zero : inverseTest target = 0 := by
        change (if target ∈ residual '' stratum then
          density (coordinates.symm target) * q (coordinates.symm target) else 0) = 0
        exact ite_eq_right outside
      rw [zero, mul_zero]

end

end Boltzmann.Molecule
