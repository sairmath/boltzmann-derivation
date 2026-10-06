module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNode
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBKernel

/-!
# The step law of a serial `{33B}` cut in kernel form

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71–73), and Proposition 9.3(2), Cases 1 and 2 with the stated symmetry
(pp. 79–81).

`Geometry.leafKernel`: the explicit s-finite kernel `Geometry.kernel` of a
serial leaf at the canonical reference normal of the dimension (the zero
kernel in dimension zero, where the unit sphere is empty).

* `Geometry.leafKernel_congr`: it reads only leaf states carrying the
  prescribed ordered pair (fixed top, fixed bottom) — the fixed-tuple readback
  `Geometry.density_congr`;
* `Geometry.leafKernel_fiber`: the every-bottom leaf law, from
  `Geometry.fiber_law`, for EVERY measurable test (no support restriction);
* `Geometry.stepLaw`: for every serial `{33B}` cut with its incidence facts
  (`TwoSidedCut`), the normalized one-step law with the `{33B}` step kernel
  `twoSidedStepKernel` (`KeptStepLaw`-shaped), for every measurable
  nonnegative `Q`, in every dimension at least two and for every positive
  epsilon.

## Nonclaims

The incidence facts are produced separately; the printed Case 3 is treated
separately; no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {d : ℕ}

section Leaf

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The explicit kernel of a serial leaf at the canonical reference normal
(zero when the unit sphere is empty). -/
def Geometry.leafKernel (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ) :
    Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  if h : Nonempty (HardSphere.CollisionNormal d) then g.kernel d epsilon (Classical.choice h)
  else 0

instance Geometry.isSFiniteKernel_leafKernel (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (g.leafKernel d epsilon) := by
  unfold Geometry.leafKernel
  split
  · infer_instance
  · infer_instance

/-- In positive dimension the kernel integrates every measurable test to the
explicit density at the canonical reference normal. -/
theorem Geometry.lintegral_leafKernel (g : Geometry L lwf) (hd : 0 < d) (epsilon : ℝ)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (pair : PhasePoint d × PhasePoint d) :
    ∫⁻ state, P state ∂g.leafKernel d epsilon pair =
      g.density d epsilon (Classical.choice (collisionNormal_nonempty hd)) P pair := by
  unfold Geometry.leafKernel
  rw [dite_eq_left (collisionNormal_nonempty hd)]
  exact g.lintegral_kernel d epsilon _ hP pair

/-- **Fixed-tuple readback.** -/
theorem Geometry.leafKernel_congr (g : Geometry L lwf) {epsilon : ℝ} (he : 0 < epsilon)
    (pair : PhasePoint d × PhasePoint d)
    (P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (hP : Measurable P) (hP' : Measurable P')
    (same : ∀ leaf : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      leaf.1 g.topEdge = pair.1 → leaf.1 g.bottomEdge.1 = pair.2 → P leaf = P' leaf) :
    ∫⁻ leaf, P leaf ∂g.leafKernel d epsilon pair = ∫⁻ leaf, P' leaf ∂g.leafKernel d epsilon pair := by
  unfold Geometry.leafKernel
  split
  · rw [g.lintegral_kernel d epsilon _ hP pair, g.lintegral_kernel d epsilon _ hP' pair]
    apply g.density_congr he _ pair
    intro leaf reads
    have charted := congrArg (g.chart d) reads
    rw [MeasurableEquiv.apply_symm_apply, g.chart_restrict] at charted
    exact same leaf (congrArg Prod.fst charted) (congrArg Prod.snd charted)
  · simp

/-- **The every-bottom leaf law in kernel form**, for every measurable test. -/
theorem Geometry.leafKernel_fiber (g : Geometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (beta : PhasePoint d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P) :
    ∫⁻ rest, ∫⁻ state, P state
        ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf)
          epsilon (joinAt g.bottomEdge (beta, rest)) =
      ∫⁻ t, ∫⁻ state, P state ∂g.leafKernel d epsilon (t, beta) := by
  have hd0 : 0 < d := by omega
  rw [g.fiber_law hd he _ beta hP]
  exact lintegral_congr fun t => (g.lintegral_leafKernel hd0 epsilon hP (t, beta)).symm

end Leaf

/-! ## The normalized step law of a serial cut -/

/-- **The normalized one-step law of a serial `{33B}` cut, in kernel form.**
For every serial cut with its incidence facts, in every dimension at least
two, every positive epsilon and every measurable nonnegative `Q`. -/
theorem Geometry.stepLaw {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} {full : data.IsFull}
    {g : Geometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)}
    (cut : TwoSidedCut data wf selection full g) (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (Out data wf selection true).incidence epsilon) *
        ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, Q output ∂twoSidedStepKernel full g.topEdge_fixed g.bottomEdge_fixed
            (g.leafKernel d epsilon) state
          ∂actualSource (Out data wf selection true)
            (generalCutOutputData_wellFormed data wf selection true) d epsilon :=
  cut.toE.stepLaw (fun edge fixedEdge => g.fixed_cases edge fixedEdge) (g.leafKernel d epsilon)
    Set.univ he (fun pair P P' hP hP' same => g.leafKernel_congr he pair P P' hP hP' same)
    (fun beta _ hP _ => g.leafKernel_fiber hd he beta hP) hQ
    (fun _ _ _ _ _ outside => absurd (Set.mem_univ _) outside)

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
