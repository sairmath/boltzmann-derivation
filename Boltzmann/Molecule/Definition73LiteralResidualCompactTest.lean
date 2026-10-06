module

public import Boltzmann.Molecule.Definition73LiteralResidualInverseCoordinates
public import Boltzmann.Molecule.Definition73FixedBottomFluxRatio
public import Mathlib.Topology.Algebra.Support

/-!
# Actual compact tests in literal residual coordinates

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The original strict incoming stratum and literal simultaneous
residual are unchanged. The test below reads the SAME actual inverse
coordinates and the SAME real inverse-radial-Jacobian-times-printed-flux
density, then extends by zero outside the exact residual image.

For a continuous compactly supported test whose entire topological support
lies in that strict stratum, the transported test is continuous and compactly
supported. Its support is contained in the image of the ORIGINAL support.
That image is compact by the actual forward continuity, hence closed; this
is what controls the zero extension at the residual-image boundary. Neither
inverse continuity nor agreement of the two fluxes away from contact is
assumed. The actual inverse continuity and off-contact radius-ratio theorem
are used instead.

All ordered phases, real atom times and shared incoming readers remain.
The original atom carrier may be empty, and the strict stratum may be empty.
There is no dimension or nonemptiness assumption. Positive epsilon is used
only for continuity of the actual flux-ratio density. This is a compact-test
analytic prerequisite, not a removal of the strict-support cutoff, a singular
nullity argument, an approximate-identity limit, or the full paper Delta
identity. No measure or flux normalization is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

private theorem inverseTest_continuous_compactSupport
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (coordinates : OpenPartialHomeomorph E E) (density q : E → ℝ)
    (hdensity : ContinuousOn density coordinates.source)
    (hq : Continuous q) (hcompact : HasCompactSupport q)
    (hsource : tsupport q ⊆ coordinates.source) :
    let test := fun residual : E =>
      if residual ∈ coordinates.target then
        density (coordinates.symm residual) * q (coordinates.symm residual)
      else 0
    Continuous test ∧ HasCompactSupport test ∧
      tsupport test ⊆ coordinates '' tsupport q := by
  classical
  let test := fun residual : E =>
    if residual ∈ coordinates.target then
      density (coordinates.symm residual) * q (coordinates.symm residual)
    else 0
  change Continuous test ∧ HasCompactSupport test ∧
    tsupport test ⊆ coordinates '' tsupport q
  have compactImage : IsCompact (coordinates '' tsupport q) :=
    hcompact.isCompact.image_of_continuousOn (coordinates.continuousOn.mono hsource)
  have supportImage : Function.support test ⊆ coordinates '' tsupport q := by
    intro residual hresidual
    have nonzero : test residual ≠ 0 := hresidual
    by_cases member : residual ∈ coordinates.target
    · refine ⟨coordinates.symm residual, subset_tsupport q ?_, coordinates.right_inv member⟩
      intro zero
      exact nonzero (by simp only [test, ite_eq_left member, zero, mul_zero])
    · exact False.elim (nonzero (by simp only [test, ite_eq_right member]))
  have topologicalSupport : tsupport test ⊆ coordinates '' tsupport q :=
    closure_minimal supportImage compactImage.isClosed
  have supportTarget : tsupport test ⊆ coordinates.target := by
    intro residual hresidual
    obtain ⟨original, horiginal, rfl⟩ := topologicalSupport hresidual
    exact coordinates.map_source (hsource horiginal)
  have continuousInside : ContinuousOn test coordinates.target := by
    have weighted : ContinuousOn (fun original => density original * q original)
        coordinates.source := hdensity.mul hq.continuousOn
    have composed := weighted.comp coordinates.continuousOn_invFun coordinates.mapsTo_symm
    apply composed.congr
    intro residual member
    simp only [test, ite_eq_left member, Function.comp_apply]
    rfl
  have continuousTest : Continuous test :=
    continuous_of_tsupport fun _ hresidual =>
      continuousInside.continuousAt (coordinates.open_target.mem_nhds (supportTarget hresidual))
  exact ⟨continuousTest,
    compactImage.of_isClosed_subset (isClosed_tsupport test) topologicalSupport,
    topologicalSupport⟩

variable {M : RawIncidence} {d : ℕ}

/-- The actual inverse-coordinate test, with the printed flux included ONCE
through the existing inverse-radial-Jacobian density. The inverse and image
are those of the original literal simultaneous residual. -/
def definition73FixedBottomLiteralResidualCompactTest
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) :
    (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ := by
  classical
  exact fun residual =>
    if residual ∈ definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
      let original := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule hpath presentations epsilon bottom).symm residual
      ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom original)⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom original).toReal * q original
    else 0

/-- Exact continuity, compact support, and literal original-support image
bound for the actual weighted inverse-coordinate test. The hypothesis on
`tsupport q` is a compact cutoff inside the original strict stratum, not an
assertion that arbitrary tests or the full critical fiber satisfy it. -/
theorem definition73FixedBottomLiteralResidualCompactTest_continuous_hasCompactSupport
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hq : Continuous q) (hcompact : HasCompactSupport q)
    (hsupport : tsupport q ⊆ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    Continuous (definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations epsilon bottom q) ∧
      HasCompactSupport (definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom q) ∧
      tsupport (definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom q) ⊆
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom '' tsupport q := by
  exact inverseTest_continuous_compactSupport
    (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom)
    (fun outputs =>
      ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
        definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon bottom outputs).toReal)
    q (continuousOn_definition73FixedBottomFluxRatio_toReal
      hpath presentations hepsilon bottom) hq hcompact hsupport

end

end Boltzmann.Molecule
