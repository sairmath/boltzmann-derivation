module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Regular full associated integrals with the literal source prefactor

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.6),
and Proposition 7.5, printed pages 64--67. On the original full-molecule
star-phase and real atom-time carrier, integrate against the independent
regular residual-Dirac measure and multiply by the existing literal real
epsilon prefactor. Its exponent uses the integer edge/atom difference.

These are explicitly regular-only associated functionals, not definitions
of the unrestricted source Delta distribution or a proof of Proposition
7.5. The real integral uses the totalized Bochner integral; its iterated
formula requires integrability of the ORIGINAL observable against the
actual constructed measure. The lower integral retains infinite values.
Its scalar is explicitly ofReal of the same real prefactor, with a
real/lower comparison proved for positive epsilon and almost-everywhere
nonnegative integrable observables. No sign-changing observable is
silently replaced by its positive part.

No time restriction is inserted: the full partial-order indicator belongs
to the source input (7.8), not to the generic operator (7.6). Every bottom
phase, including empty ends, remains under its genuine ordinary volume;
the inner measure is the actual independent singular residual fiber.
Fullness is explicit and does not mean absence of bottom ends. No physical
indicator, endpoint exclusion, grazing removal, fixed-end disintegration,
or identification of the printed input with its proof-sign variant is
claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- The unwindowed regular-only real associated functional, using the
literal source epsilon factor and an original real-carrier observable. -/
def definition73FullRegularAssociatedIntegral
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) : ℝ :=
  definition73AssociatedEpsilonFactor d M epsilon *
    ∫ input, Q input
      ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon

/-- Fubini for the actual independent regular measure. Integrability is
required on the original source carrier, not assumed separately at each
bottom or inferred from an unrelated ordinary-volume identity. -/
theorem definition73FullRegularAssociatedIntegral_eq_iterated
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73RealAssociatedVariables d M → ℝ}
    (hQ : Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q =
      definition73AssociatedEpsilonFactor d M epsilon *
        ∫ bottom, ∫ outputs,
          Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)))
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  let chart := (definition73AtomOutputHistoryMeasurableEquiv
      (d := d) hpath presentations).symm.trans
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
  have hmap : schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon =
      (schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon).map
        chart := rfl
  have hpull : Integrable (Q ∘ chart)
      (schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon) :=
    (integrable_map_equiv chart Q).mp (hmap ▸ hQ)
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon) :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  unfold definition73FullRegularAssociatedIntegral
  rw [hmap, integral_map_equiv chart Q]
  congr 1
  exact Measure.integral_compProd
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (κ := schedule.definition73ResidualDiracKernel hpath presentations epsilon)
    hpull

/-- The corresponding regular-only lower functional. Its scalar is
literally ofReal of the real source factor; no absolute value is inserted. -/
def definition73FullRegularAssociatedLIntegral
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
    ∫⁻ input, Q input
      ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon

/-- Tonelli with the literal factor outside the complete bottom integral;
there is no finiteness hypothesis and no loss of zero residual fibers. -/
theorem definition73FullRegularAssociatedLIntegral_eq_iterated
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon Q =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ bottom, ∫⁻ outputs,
          Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)))
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  unfold definition73FullRegularAssociatedLIntegral
  rw [schedule.lintegral_definition73FullRegularAssociatedMeasure
    hfull hpath presentations epsilon hQ]

/-- For the source's positive diameter and a nonnegative integrable
original observable, the real and lower functionals agree under ofReal.
Integrability prevents totalized Bochner zero from hiding divergence. -/
theorem ofReal_definition73FullRegularAssociatedIntegral
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {Q : Definition73RealAssociatedVariables d M → ℝ}
    (hQ : Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon))
    (hnonnegative : 0 ≤ᵐ[schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon] Q) :
    ENNReal.ofReal
        (schedule.definition73FullRegularAssociatedIntegral
          hfull hpath presentations epsilon Q) =
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input ↦ ENNReal.ofReal (Q input)) := by
  have hfactor : 0 ≤ definition73AssociatedEpsilonFactor d M epsilon :=
    le_of_lt (zpow_pos hepsilon _)
  unfold definition73FullRegularAssociatedIntegral definition73FullRegularAssociatedLIntegral
  rw [ENNReal.ofReal_mul hfactor, ofReal_integral_eq_lintegral_ofReal hQ hnonnegative]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
