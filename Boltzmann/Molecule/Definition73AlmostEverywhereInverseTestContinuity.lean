module

public import Boltzmann.Molecule.Definition73LiteralResidualCompactTestIntegrable
public import Boltzmann.Molecule.Definition73AlmostEverywhereResidualClosure

/-!
# Actual inverse-test continuity at zero on one bottom-AE set

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The distinguished residual is ZERO, not an unspecified
almost-everywhere residual parameter. A single ordinary-bottom exceptional
set is chosen before all continuous compact original tests.

On that set every zero residual in the closure of the actual strict
incoming stratum is already strict. If zero lies in its actual image,
the genuine open inverse gives local continuity of the weighted test.
Otherwise the compact set F(tsupport q intersect closure S) avoids zero.
It contains the support of the inverse test, so that test vanishes in
a whole neighborhood of zero. This uses compactness only where the
original test is supported; no global properness or global separation of
the strict image from zero is assumed.

The original test need not vanish near the incoming-stratum boundary.
The inverse test need not be globally continuous across that boundary.
Actual radius-ratio continuity, the original residual and its SAME inverse
are retained. Positive dimension and diameter are used by the proved
bottom-AE grazing avoidance. No contact solution or test-dependent AE
exceptional set is supplied. This proves continuity at zero, not a passage
under bottom integration, physical-indicator identity or full paper Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped Topology

noncomputable section

private theorem inverseTest_continuousAt_zero_of_closure_zero_regular
    {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    (coordinates : OpenPartialHomeomorph E E)
    (forwardContinuous : Continuous (coordinates : E → E))
    (density q : E → ℝ) (hdensity : ContinuousOn density coordinates.source)
    (hq : Continuous q) (hcompact : HasCompactSupport q)
    (zeroRegular : ∀ original ∈ closure coordinates.source,
      coordinates original = 0 → original ∈ coordinates.source) :
    ContinuousAt (fun residual : E =>
      if residual ∈ coordinates.target then
        density (coordinates.symm residual) * q (coordinates.symm residual)
      else 0) 0 := by
  let test := fun residual : E =>
    if residual ∈ coordinates.target then
      density (coordinates.symm residual) * q (coordinates.symm residual)
    else 0
  change ContinuousAt test 0
  by_cases zeroIn : (0 : E) ∈ coordinates.target
  · have weighted : ContinuousOn (fun original => density original * q original)
        coordinates.source := hdensity.mul hq.continuousOn
    have composed := weighted.comp coordinates.continuousOn_invFun coordinates.mapsTo_symm
    have continuousInside : ContinuousOn test coordinates.target := by
      apply composed.congr
      intro residual member
      simp only [test, ite_eq_left member, Function.comp_apply]
      rfl
    exact continuousInside.continuousAt (coordinates.open_target.mem_nhds zeroIn)
  · have compactImage : IsCompact
        (coordinates '' (tsupport q ∩ closure coordinates.source)) :=
      (hcompact.isCompact.inter_right isClosed_closure).image forwardContinuous
    have noZero : (0 : E) ∉
        coordinates '' (tsupport q ∩ closure coordinates.source) := by
      rintro ⟨original, member, zero⟩
      exact zeroIn (zero ▸ coordinates.map_source (zeroRegular original member.2 zero))
    have supportImage : Function.support test ⊆
        coordinates '' (tsupport q ∩ closure coordinates.source) := by
      intro residual hresidual
      have nonzero : test residual ≠ 0 := hresidual
      by_cases member : residual ∈ coordinates.target
      · refine ⟨coordinates.symm residual, ⟨subset_tsupport q ?_,
          subset_closure (coordinates.map_target member)⟩, coordinates.right_inv member⟩
        intro zero
        exact nonzero (by simp only [test, ite_eq_left member, zero, mul_zero])
      · exact False.elim (nonzero (by simp only [test, ite_eq_right member]))
    apply (continuousAt_const : ContinuousAt (fun _ : E => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [compactImage.isClosed.isOpen_compl.mem_nhds noZero] with residual outside
    by_contra nonzero
    exact outside (supportImage nonzero)

variable {M : RawIncidence} {d : ℕ}

/-- On one genuine bottom-AE set, the actual inverse-weighted test is
continuous at zero for EVERY continuous compact original test. There is
no strict-support cutoff and no test-dependent exceptional set. -/
theorem ae_continuousAt_definition73LiteralResidualCompactTest_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ,
        Continuous q → HasCompactSupport q →
          ContinuousAt (definition73FixedBottomLiteralResidualCompactTest
            schedule hpath presentations epsilon bottom q) 0 := by
  filter_upwards [ae_definition73LiteralResidual_zero_closure_strict
    schedule hpath presentations hd hepsilon] with bottom zeroRegular
  intro q hq hcompact
  exact inverseTest_continuousAt_zero_of_closure_zero_regular
    (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom)
    (continuous_definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom)
    (fun outputs =>
      ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal)
    q (continuousOn_definition73FixedBottomFluxRatio_toReal
      hpath presentations hepsilon bottom) hq hcompact zeroRegular

end

end Boltzmann.Molecule
