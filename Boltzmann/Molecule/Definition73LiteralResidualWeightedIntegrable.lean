module

public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Boltzmann.Molecule.Definition73LiteralResidualCompactTestIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Actual printed-flux weighted ordinary integrability

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. All integrals use the literal original atom-indexed product
of local phase-pair/time volumes. The printed flux appears exactly once.

For a continuous compact original test and a positive scale, the actual
scaled-profile integrand is integrable at every fixed bottom tuple. The
profile needs only its genuine unit Bochner integral: that already implies
integrability and AE strong measurability. No pointwise measurable-profile
premise, nonnegativity or compact support of the profile is required here.

The actual inverse-weighted test is bounded by the globally continuous
radius-product times the compact original test. Its proved integrability
supplies AE measurability. Haar scaling and multiplication by that bounded
test give integrability in the residual coordinates. The actual Jacobian
integrability equivalence, not equality of total Bochner integrals, then
transfers this to the strict stratum. Its positive finite radial Jacobian
cancels its own inverse; printed and radial flux are not identified away
from contact. The printed flux vanishes pointwise off the strict stratum.

No support cutoff inside the strict stratum, positive dimension, nonempty
atom carrier, solution, continuity at zero, critical-nullity or physical
prescription premise is introduced. This is an L1 prerequisite, not an
unrestricted Delta identity or a limit under bottom integration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem inverseCompactTest_bounded
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hq : Continuous q) (hcompact : HasCompactSupport q) :
    ∃ bound : ℝ, ∀ residual,
      ‖definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom q residual‖ ≤ bound := by
  let radiusProduct := fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
    ∏ atom : M.Atom,
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1
      ‖incoming.1.1 - incoming.2.1 +
        (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ / epsilon
  have radiusContinuous : Continuous radiusProduct := by
    apply continuous_finsetProd
    intro atom _
    have sectionContinuous : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (bottom, outputs)) :=
      continuous_const.prodMk continuous_id
    have incomingContinuous := (continuous_definition73HistoryIncoming
      (d := d) hpath presentations atom).comp sectionContinuous
    have timeContinuous : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (outputs atom).2) :=
      (continuous_apply atom).snd
    exact ((incomingContinuous.fst.fst.sub incomingContinuous.snd.fst).add
      (timeContinuous.smul
        (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd))).norm.div_const epsilon
  have weightedCompact : HasCompactSupport (fun outputs => radiusProduct outputs * q outputs) :=
    hcompact.mul_left
  obtain ⟨bound, bounded⟩ := weightedCompact.exists_bound_of_continuous (radiusContinuous.mul hq)
  refine ⟨max bound 0, ?_⟩
  intro residual
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  change ‖if residual ∈ coordinates.target then
      ((definition73FixedBottomRadialJacobianProduct
          hpath presentations bottom (coordinates.symm residual))⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom (coordinates.symm residual)).toReal *
        q (coordinates.symm residual) else 0‖ ≤ max bound 0
  by_cases member : residual ∈ coordinates.target
  · rw [ite_eq_left member, definition73FixedBottomFluxRatio_toReal_eq_prod_radius
      hpath presentations hepsilon bottom (coordinates.symm residual)
      (coordinates.map_target member)]
    exact (bounded (coordinates.symm residual)).trans (le_max_left bound 0)
  · simpa only [ite_eq_right member, norm_zero] using le_max_right bound 0

/-- The EXACT original scaled-profile/printed-flux integrand is integrable.
A unit Bochner integral already supplies the profile's L1 property, so no
additional measurable-profile, sign or compact-profile premise is needed. -/
theorem integrable_definition73LiteralResidual_printedFlux_scaledProfile
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hq : Continuous q) (hcompact : HasCompactSupport q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1)
    (scale : ℝ) (hscale : 0 < scale) :
    Integrable (fun outputs =>
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        profile (scale • definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs)) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal * q outputs)
      (Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  letI : MeasurableAdd (Definition73LocalPhaseTimeOutput d) := by
    change MeasurableAdd (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : Measure.IsAddHaarMeasure originalVolume := by
    exact Measure.pi.isAddHaarMeasure _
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
  let kernel := fun target : M.Atom → Definition73LocalPhaseTimeOutput d =>
    scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
      profile (scale • target)
  change Integrable (fun outputs => kernel (residual outputs) * (flux outputs).toReal * q outputs)
    originalVolume
  have profileIntegrable : Integrable profile originalVolume :=
    integrable_of_integral_eq_one hprofileOne
  have kernelIntegrable : Integrable kernel originalVolume :=
    (profileIntegrable.comp_smul hscale.ne').const_mul
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d))
  have sameAtomEnumeration :
      Fintype.ofFinite M.Atom = (inferInstance : Fintype M.Atom) := Subsingleton.elim _ _
  have inverseIntegrable : Integrable inverseTest originalVolume := by
    have known := integrable_definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations hepsilon bottom q hq hcompact
    simpa only [sameAtomEnumeration] using known
  obtain ⟨bound, bounded⟩ := inverseCompactTest_bounded
    schedule hpath presentations hepsilon bottom q hq hcompact
  have transformedIntegrable : Integrable
      (fun target => kernel target * inverseTest target) originalVolume :=
    kernelIntegrable.mul_bdd inverseIntegrable.aestronglyMeasurable
      (Filter.Eventually.of_forall bounded)
  have measurable : MeasurableSet stratum := coordinates.open_source.measurableSet
  have derivativeAt : ∀ outputs ∈ stratum, DifferentiableAt ℝ residual outputs := by
    intro outputs strict
    have expression : residual = fun current =>
        definition73FixedBottomPrintedResidual hpath presentations epsilon bottom current -
          (fun _ : M.Atom => ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
      funext current atom
      exact Prod.ext (sub_zero _).symm rfl
    rw [expression]
    exact (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs strict).sub_const _
  have injective : Set.InjOn residual stratum := coordinates.injOn
  have onStrict : IntegrableOn (fun outputs =>
      |(fderiv ℝ residual outputs).det| •
        (kernel (residual outputs) * inverseTest (residual outputs))) stratum originalVolume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul originalVolume measurable
      (fun outputs strict => (derivativeAt outputs strict).hasFDerivAt.hasFDerivWithinAt)
      injective (fun target => kernel target * inverseTest target)).mp
        transformedIntegrable.integrableOn
  have inverseTest_on (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (strict : outputs ∈ stratum) :
      inverseTest (residual outputs) = density outputs * q outputs := by
    have member : residual outputs ∈ residual '' stratum := ⟨outputs, strict, rfl⟩
    have inverse : coordinates.symm (residual outputs) = outputs := coordinates.left_inv strict
    change (if residual outputs ∈ residual '' stratum then
      density (coordinates.symm (residual outputs)) * q (coordinates.symm (residual outputs))
      else 0) = density outputs * q outputs
    rw [ite_eq_left member, inverse]
  have actualOnStrict : IntegrableOn
      (fun outputs => kernel (residual outputs) * (flux outputs).toReal * q outputs)
      stratum originalVolume := by
    refine onStrict.congr_fun ?_ measurable
    intro outputs strict
    have determinant := congrArg ENNReal.toReal
      (ofReal_abs_det_fderiv_definition73FixedBottomLiteralPrintedResidual
        schedule hpath presentations epsilon bottom outputs strict)
    have sameDeterminant : |(fderiv ℝ residual outputs).det| =
        (jacobian outputs).toReal := by
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using determinant
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      hpath presentations bottom outputs strict
    have nonzero : (jacobian outputs).toReal ≠ 0 :=
      (ENNReal.toReal_pos positiveFinite.1.ne' positiveFinite.2).ne'
    have cancelDensity : (jacobian outputs).toReal * density outputs =
        (flux outputs).toReal := by
      change (jacobian outputs).toReal *
        ((jacobian outputs)⁻¹ * flux outputs).toReal = (flux outputs).toReal
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ nonzero, one_mul]
    change |(fderiv ℝ residual outputs).det| *
      (kernel (residual outputs) * inverseTest (residual outputs)) = _
    rw [sameDeterminant, inverseTest_on outputs strict]
    calc
      _ = kernel (residual outputs) *
          ((jacobian outputs).toReal * density outputs) * q outputs := by ring
      _ = _ := by rw [cancelDensity]
  apply actualOnStrict.integrable_of_forall_notMem_eq_zero
  intro outputs outside
  have zero : flux outputs = 0 :=
    definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
      hpath presentations hepsilon bottom outputs outside
  simp only [zero, ENNReal.toReal_zero, mul_zero, zero_mul]

end

end Boltzmann.Molecule
