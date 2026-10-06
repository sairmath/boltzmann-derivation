module

public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Jointly measurable ordinary profile operators at the original fixed tuple

Locked arXiv:2408.07818v3, Proposition 8.14, Remark 8.15 and the
Proposition 8.18 induction, printed pages 72--74. At a finite profile
scale the local factors are ordinary densities on the ORIGINAL star/time
volume. This constructs that operator as an actual kernel in all supplied
fixed coordinates. Its joint measurability and s-finiteness are proved
from measurable, pointwise finite profiles and the printed incoming flux.
They allow actual cut-tree recursion without assuming measurability of
the inner result. No fixed coordinate is integrated or made independent.

The source may be nonfull and have either fixed-end orientation. Epsilon
is real, dimensions and carriers may be zero. These are ordinary PROFILE
kernels, not native singular mixed-fixed kernels or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedProfileFluxKernel

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Keep the original fixed tuple separate from the original integrated
star/time coordinates. Every original local factor occurs exactly once. -/
def fixedProfileFluxDensity
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) : ℝ≥0∞ :=
  definition73AllEdgeProfileFluxProduct presentations epsilon profiles
    (definition73GlueFixedPhase d M fixed input.1, input.2)

/-- Joint measurability includes the complete original fixed block; it is
not only a separate-fiber statement. -/
theorem measurable_fixedProfileFluxDensity
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom)) :
    Measurable (Function.uncurry (fixedProfileFluxDensity presentations epsilon profiles)) := by
  apply (measurable_definition73AllEdgeProfileFluxProduct
    presentations epsilon profiles measurableProfiles).comp
  exact ((definition73StarFixedPhaseMeasurableEquiv d M).measurable.comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)

/-- Finite original profiles and the genuine incoming flux yield finite
density, including empty atom products. No uniform bound is assumed. -/
theorem fixedProfileFluxDensity_ne_top
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    fixedProfileFluxDensity presentations epsilon profiles fixed input ≠ ∞ := by
  unfold fixedProfileFluxDensity definition73AllEdgeProfileFluxProduct
  apply ENNReal.prod_ne_top
  intro atom _
  exact ENNReal.mul_ne_top (finiteProfiles atom _)
    (by unfold definition73IncomingFlux; exact ENNReal.ofReal_ne_top)

/-- Independently constructed ordinary fixed-parameter profile operator.
The exact density formula below proves the measurable-input branch of
withDensity; no zero-kernel fallback is used by any consumer. -/
def fixedProfileFluxKernel
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    Kernel (Definition73FixedPhaseConfiguration d M)
      (Definition73RealAssociatedVariables d M) :=
  (Kernel.const (Definition73FixedPhaseConfiguration d M)
    (definition73RealAssociatedLebesgueVolume d M)).withDensity
      (fixedProfileFluxDensity presentations epsilon profiles)

/-- Each actual ordinary profile operator is s-finite whenever its local
profiles are pointwise finite. This is not a native singular assertion. -/
theorem isSFiniteKernel_fixedProfileFluxKernel
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    IsSFiniteKernel (fixedProfileFluxKernel presentations epsilon profiles) :=
  Kernel.IsSFiniteKernel.withDensity _
    (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles)

/-- The original printed profile integral at EVERY supplied fixed tuple.
The same arbitrary measurable Q is retained, including infinite integrals. -/
theorem lintegral_fixedProfileFluxKernel
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (fixed : Definition73FixedPhaseConfiguration d M)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles fixed) =
      ∫⁻ input, Q input * fixedProfileFluxDensity presentations epsilon profiles fixed input
        ∂definition73RealAssociatedLebesgueVolume d M := by
  rw [fixedProfileFluxKernel, Kernel.lintegral_withDensity _
    (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles) fixed hQ]
  apply lintegral_congr
  intro input
  exact mul_comm _ _

/-- The actual inner result is jointly measurable in the supplied original
fixed block. No factorization of the test or inner L1 premise is imposed. -/
theorem measurable_lintegral_fixedProfileFluxKernel
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    {Q : Definition73FixedPhaseConfiguration d M ×
      Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun fixed =>
      ∫⁻ input, Q (fixed, input) ∂fixedProfileFluxKernel presentations epsilon profiles fixed) := by
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  exact hQ.lintegral_kernel_prod_right'

end

end Boltzmann.Molecule.FixedProfileFluxKernel
