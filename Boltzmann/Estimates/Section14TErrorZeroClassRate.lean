module

public import Boltzmann.Molecule.Section14FixedTopNoTwoZero

/-!
# The single-root class mass of Section 14.3 (node B6b, literal objects)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177), Points 4--5 and
the error case of Point 5 ("If `rho(M') > 0` ... if not, then `rho(M) = 1`").

The covered sub-leading and error class sums of Proposition 6.1 evaluate, at a
root phase `z`, the own-root whole-Q mass
`eps-factor * ∫ |section14InputQ tau g| dK_B(freeTransport (-(ell tau)) z)` of
one single-root molecule. `singleRootClassMass` is this literal expression for
ANY single-root molecule and any root certificates; the error class mass
`Boltzmann.Main.coveredErrorClassMass` is it, definitionally, for the canonical
representative of an error class (see
`Boltzmann.Main.Section14TErrorZeroClassRateHolds`).

A NoTwo violation has zero single-root class mass at every root phase
(`singleRootClassMass_eq_zero_of_not_noTwo`, from `Section14FixedTopNoTwoZero`).

No rate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14TErrorZeroClassRate

open Classical MeasureTheory
open Boltzmann.Molecule
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- The own-root whole-Q mass of one single-root molecule at the root phase
`phase`, with arbitrary root certificates: the epsilon factor, the literal
(14.1) integrand, the kernel `K_B` and the root chart
`freeTransport (-(ellHi tau))` of the Section 14 class sums. -/
def singleRootClassMass (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon
        (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase)

/-- A NoTwo violation has zero single-root class mass at EVERY root phase. -/
theorem singleRootClassMass_eq_zero_of_not_noTwo (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ M.data.incidence.NoTwoOvSegments) (phase : PhasePoint d) :
    singleRootClassMass M uniqueRoot connected hasAtom epsilon tau g phase = 0 := by
  unfold singleRootClassMass
  rw [Section14FixedTopNoTwoZero.section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo
    M uniqueRoot connected hasAtom hd he lowest tau g failure, mul_zero]

end

end Boltzmann.Estimates.Section14TErrorZeroClassRate
