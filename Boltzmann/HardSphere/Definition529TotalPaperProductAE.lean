module

public import Boltzmann.HardSphere.Definition529ActualComponentPaperProductAE
public import Boltzmann.HardSphere.Definition529PaperTimeSupportPartition

/-!
# Total actual-component PAPER multiplier factorization almost everywhere

On original paper-time support, the proved physical-initial genericity
removes all explicit relative-velocity and time-choice hypotheses. Off
support, the exact original/component pair-carrier equivalence supplies a
literal zero actual-component factor. Combining these branches proves the
existing total PAPER product identity without a reference-existence premise.

One original physical-initial AE set works for EVERY root-splitting
parameter. The actual stored reconstruction boundaries, full joined-pair
indices, original truncated dynamics and original initial configuration
are retained. Empty O carriers and the residual factor use the existing
definitions. This is not a newly defined surrogate multiplier.

Certified/full-trajectory order remains separate, as does independent
configuration locality and the physical operator formula (5.59). This
result concerns the PAPER-side multiplier only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The EXISTING total original PAPER multiplier factors into the EXISTING
total actual-component PAPER multipliers almost everywhere in ORIGINAL
physical initial volume, simultaneously for every root splitting. No
reference realization or nonzero-velocity premise remains. -/
theorem ae_retainedTotalPaperIndicatorProduct_eq_prod_actualComponents
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ Hprev : Finset ℕ,
        definition57ExactTotalPaperIndicatorProduct realization.truncated
            realization.retained realization.equation510Boundary z0
            realization.retainedPaperOAtomIndexing =
          ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
            definition57ExactTotalPaperIndicatorProduct realization.truncated
              (definition514ActualComponentOneLayerMolecule
                realization.retainedExactFAtRoot Hprev part)
              (realization.retainedActualComponentCarrierBoundary Hprev part) z0
              (realization.retainedActualComponentPaperOAtomIndexing Hprev part) := by
  have good := realization.ae_retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_nonempty
    hdimension hepsilon
  filter_upwards [good] with z0 supported
  intro Hprev
  by_cases htimes : Nonempty (Definition57ExactPaperOverlapTimeRealization
      realization.truncated realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)
  · exact supported Hprev htimes
  · exact realization.retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_not_nonempty
      Hprev z0 htimes

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
