module

public import Boltzmann.Molecule.Section14FixedTopOSiteLaw
public import Boltzmann.Molecule.Section14ChoiceTwoSpineComposition

/-!
# The sided-spine composition, unconditionally (node B4)

Locked arXiv:2408.07818v3, Proposition 8.14, Definition 8.16/(8.7) and
Proposition 8.18 (printed pp. 72--74), and Section 14.3 Points 4--5 (printed
pp. 175--177).

The O-site step law is proved (`Section14FixedTopOSite.fixedTopOSitePeel`), so
the sided-spine statements no longer carry it as a hypothesis:
* `sidedSpineKernel_eq_fixedSide`: every sided spine of a fixed-top source
  reproduces the source's native top law at EVERY fixed tuple;
* `sidedSpineComposition_holds`: `SidedSpineCompositionStatement`;
* `section14TopFixedKernel_lintegral_eq_spine`: at EVERY root phase, the
  Section 14 `K_B` integral of a measurable root-boundary test is the
  recovered integral against the composition kernel of any sided spine of the
  Point 4 regularized molecule.

Not claimed: any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopCutStepLaw

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-- **Every sided spine of a fixed-top source reproduces the source's native
top law at EVERY fixed tuple.** -/
theorem sidedSpineKernel_eq_fixedSide {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (fixedAreTop : FixedEndsAreTop data) :
    sidedSpineKernel spine d epsilon = fixedSideKernel data wf (canonicalFamily wf) .top d epsilon :=
  sidedSpineKernel_eq Section14FixedTopOSite.fixedTopOSitePeel spine hd he fixedAreTop

/-- **The sided-spine composition statement holds.** -/
theorem sidedSpineComposition_holds : SidedSpineCompositionStatement :=
  sidedSpineComposition Section14FixedTopOSite.fixedTopOSitePeel

end

end Boltzmann.Molecule.Section14FixedTopCutStepLaw

namespace Boltzmann.Molecule.Section14ChoiceTwoSpineComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

section Section14

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

/-- **The Section 14 class integral at EVERY root phase along a sided spine.**
For every sided spine of the Point 4 regularized molecule, at every root phase
`z` the `K_B` integral of a measurable root-boundary test is the integral of
the recovered test against the composition kernel of the spine at the constant
regularized fixed tuple. -/
theorem section14TopFixedKernel_lintegral_eq_spine
    {tree : CutTree (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer)}
    (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z : PhasePoint d)
    {F : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ state, F state ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon
        (fun _ => z)) =
      ∫⁻ state, F (Section14RootSegment.stateRecover
          (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) state)
        ∂sidedSpineKernel spine d epsilon (fun _ => z) :=
  section14TopFixedKernel_lintegral_eq_sidedSpine M uniqueRoot connected hasAtom noLinks singleLayer
    Section14FixedTopOSite.fixedTopOSitePeel spine hd he z hF

end Section14

end

end Boltzmann.Molecule.Section14ChoiceTwoSpineComposition
