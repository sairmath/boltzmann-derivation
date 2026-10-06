module

public import Boltzmann.Molecule.Section14FixedTopBottomPeelLaw

/-!
# The sided-spine composition of a fixed-top source (node B4)

Locked arXiv:2408.07818v3, Proposition 8.14, Definition 8.16/(8.7) and
Proposition 8.18 (printed pp. 72--74), for sources whose fixed ends are all
top ends (Section 14 root convention, printed p. 169).

* `fixedTopBottomPeel`: the bottom-sided step statement holds (from
  `bottomPeel_law`).
* `sidedSpineKernel_eq`: every sided spine of a fixed-top source reproduces
  the source's native top law at EVERY fixed tuple, given the O-site step law
  `FixedTopOSitePeelStatement`.
* `sidedSpineComposition`: the target statement `SidedSpineCompositionStatement`,
  given the same O-site step law.

Not claimed: the O-site step law itself (separate), any estimate.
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

/-- **The bottom-sided fixed-leaf step holds.** -/
theorem fixedTopBottomPeel : FixedTopBottomPeelStatement := by
  intro data wf site fixedAreTop parentless noFixed d hd epsilon he fixed
  exact Section14FixedTopBottomPeel.bottomPeel_law data wf site parentless noFixed fixedAreTop hd he
    fixed

/-- **Every sided spine of a fixed-top source reproduces the source's native
top law at EVERY fixed tuple**, given the O-site step law. -/
theorem sidedSpineKernel_eq (oLaw : FixedTopOSitePeelStatement) {data : MoleculeData}
    {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (fixedAreTop : FixedEndsAreTop data) :
    sidedSpineKernel spine d epsilon = fixedSideKernel data wf (canonicalFamily wf) .top d epsilon :=
  sidedSpineKernel_eq_of_laws fixedTopBottomPeel oLaw spine hd he fixedAreTop

/-- **The sided-spine composition statement holds**, given the O-site step law. -/
theorem sidedSpineComposition (oLaw : FixedTopOSitePeelStatement) :
    SidedSpineCompositionStatement :=
  sidedSpineComposition_of_laws fixedTopBottomPeel oLaw

end

end Boltzmann.Molecule.Section14FixedTopCutStepLaw
