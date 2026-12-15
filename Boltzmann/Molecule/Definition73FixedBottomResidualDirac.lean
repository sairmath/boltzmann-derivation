module

public import Boltzmann.Molecule.Definition73FixedBottomGlobalJacobian
public import Boltzmann.Molecule.Definition73FixedBottomFluxProducts

/-!
# Independent strict fixed-bottom residual-Dirac pullback

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the fixed-bottom integrations of Proposition 7.5, printed pages 64--67.
The measure here is defined independently of every sequential contact
kernel: pull back the simultaneous zero-vector/prescribed-radius Dirac
through the actual strict fixed-bottom residual embedding, weight by the
inverse actual radial Jacobian and the printed incoming-flux product,
and include the strict subtype into the original atom-output carrier.

The explicit Jacobian bridge identifies this density with the reciprocal
of the absolute determinant of the actual global derivative, multiplied
by the printed flux. Its normalization is the one proved by the actual
ambient change-of-variables theorem, not a supplied determinant identity.
Every incoming phase is read from the same reconstructed shared state.

At a strict residual solution, separate radius equations identify the
printed and radial factors and the positive finite Jacobian cancels.
With no strict solution the actual embedding comap is zero. No solution,
unit mass, nonzero measure or physical realization is assumed globally.
All bottom phases, real diameters, dimensions and empty atom cases remain.
This does not yet identify physical indicators, grazing or time endpoints,
arbitrary fixed ends, or the full associated Delta of the paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Independently pull back the simultaneous residual Dirac on the actual
strict stratum, with inverse radial Jacobian and the literal printed flux.
There is no schedule, sequential measure, or selected solution in this definition. -/
def definition73FixedBottomResidualDiracMeasure
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Measure (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  Measure.map (Subtype.val :
    definition73FixedBottomPrintedStrictStratum hpath presentations bottom →
      (M.Atom → Definition73LocalPhaseTimeOutput d))
    (((Measure.dirac (fun _ : M.Atom ↦ (0, epsilon))).comap
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom))).withDensity
      (fun outputs ↦
        (definition73FixedBottomRadialJacobianProduct
          hpath presentations bottom outputs.1)⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs.1))

/-- The implemented radial density is exactly the inverse absolute
Jacobian of the actual fixed-bottom derivative, times the printed flux.
Only the already proved actual triangular Jacobian is used. -/
theorem definition73FixedBottomResidualDiracMeasure_eq_actualJacobian_pullback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
      Measure.map (Subtype.val :
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom →
          (M.Atom → Definition73LocalPhaseTimeOutput d))
        (((Measure.dirac (fun _ : M.Atom ↦ (0, epsilon))).comap
          ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
            (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom))).withDensity
          (fun outputs ↦
            (ENNReal.ofReal |(fderiv ℝ
              (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
                outputs.1).det|)⁻¹ *
            definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon bottom outputs.1)) := by
  unfold definition73FixedBottomResidualDiracMeasure
  congr 1
  congr 1
  funext outputs
  rw [schedule.ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
    hpath presentations epsilon bottom outputs.1 outputs.2]
  rfl

private theorem fixedBottomResidual_comap_dirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom)
    (hresidual : definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs = fun _ : M.Atom ↦ (0, epsilon)) :
    (Measure.dirac (fun _ : M.Atom ↦ (0, epsilon))).comap
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)) =
      Measure.dirac (⟨outputs, hstrict⟩ :
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom) := by
  have he := measurableEmbedding_definition73FixedBottomPrintedResidual
    schedule hpath presentations epsilon bottom
  have hm : Measure.map
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom))
      (Measure.dirac (⟨outputs, hstrict⟩ :
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom)) =
      Measure.dirac (fun _ : M.Atom ↦ (0, epsilon)) := by
    rw [Measure.map_dirac' he.measurable]
    exact congrArg Measure.dirac hresidual
  rw [← hm, he.comap_map]

/-- At an actual strict solution the independent pullback has exactly
unit Dirac mass. Cancellation is of a proved positive finite Jacobian;
the flux comparison uses the separate actual radius equation at every atom. -/
theorem definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom)
    (hresidual : definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs = fun _ : M.Atom ↦ (0, epsilon)) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
      Measure.dirac outputs := by
  letI : MeasurableSingletonClass (PhasePoint d) := by infer_instance
  letI : MeasurableSingletonClass (Definition73LocalPhaseTimeOutput d) := by infer_instance
  letI : MeasurableSingletonClass (M.Atom → Definition73LocalPhaseTimeOutput d) := by
    infer_instance
  have hflux := definition73FixedBottomRadialJacobianProduct_eq_printedFluxProduct_of_contact
    hpath presentations epsilon bottom outputs (fun atom ↦ by
      have hradius := congrArg (fun residual ↦ (residual atom).2) hresidual
      exact hradius)
  have hjacobian := definition73FixedBottomRadialJacobianProduct_pos_ne_top
    hpath presentations bottom outputs hstrict
  rw [definition73FixedBottomResidualDiracMeasure,
    fixedBottomResidual_comap_dirac schedule hpath presentations epsilon bottom
      outputs hstrict hresidual,
    dirac_withDensity, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_dirac' measurable_subtype_coe]
  change ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
      definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom outputs) •
        Measure.dirac outputs = Measure.dirac outputs
  rw [← hflux, ENNReal.inv_mul_cancel hjacobian.1.ne' hjacobian.2, one_smul]

/-- With no strict residual solution the independent pullback is zero,
including empty strict strata and targets attained only outside that stratum. -/
theorem definition73FixedBottomResidualDiracMeasure_eq_zero_of_no_residual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (habsent : ¬ ∃ outputs ∈ definition73FixedBottomPrintedStrictStratum
        hpath presentations bottom,
      definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs =
        fun _ : M.Atom ↦ (0, epsilon)) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom = 0 := by
  have he := measurableEmbedding_definition73FixedBottomPrintedResidual
    schedule hpath presentations epsilon bottom
  have hnot : (fun _ : M.Atom ↦ (0, epsilon)) ∉ Set.range
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)) := by
    rintro ⟨outputs, heq⟩
    exact habsent ⟨outputs.1, outputs.2, heq⟩
  have hz : (Measure.dirac (fun _ : M.Atom ↦ (0, epsilon))).comap
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [he.comap_apply, Set.image_univ]
    exact (dirac_eq_zero_iff_notMem he.measurableSet_range).mpr hnot
  simp [definition73FixedBottomResidualDiracMeasure, hz]

end

end Boltzmann.Molecule
