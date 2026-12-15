module

public import Boltzmann.Molecule.Definition73LiteralRadiusResidualPullback
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Actual inverse coordinates for the literal simultaneous residual

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof, and Remarks 7.6--7.7, printed
pages 64--67; in particular the four vector factors of (7.3)--(7.4)
and the fixed-bottom integrations in (7.10)--(7.15).

The forward map is the EXISTING literal fixed-bottom residual on the
EXISTING all-atom strict incoming stratum. Its actual vector expressions
are polynomial; the separation norm is smooth at each strict point because
the same incoming inequality forces nonzero separation. The already proved
actual global Jacobian is nonzero there. The inverse function theorem
therefore proves openness, while the existing causal injectivity identifies
all local inverses with the SAME inverse on the complete strict image.

The resulting partial homeomorphism has exactly that original source and
image, with no selected contact solution, supplied derivative, Jacobian,
phase alignment, or new target coordinates. The complete ordered atom-output
phase pairs and real clocks remain, including shared incoming readers, all
C/O kinds, every bottom phase and empty atom carriers. No positive diameter,
dimension bound or nonempty stratum is required.

This is an inverse-coordinate prerequisite for genuine compact-test Dirac
approximation. It changes no measure, inserts no flux, and asserts no
unrestricted critical-fiber completion, physical indicator or Proposition
7.5 integral identity. In particular it does not infer singular nullity
from ambient nullity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Filter
open scoped Topology InnerProductSpace

noncomputable section

private theorem contDiff_printedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    ContDiff ℝ 1 (fun input :
      (ℝ × (PhasePoint d × PhasePoint d)) × (PhasePoint d × PhasePoint d) =>
        definition73PrintedVectorResidual kind epsilon input.1 input.2) := by
  cases kind <;> unfold definition73PrintedVectorResidual
  · unfold HardSphere.collisionCoefficient definition73ContactNormal
    have hinner : ContDiff ℝ 1
        (fun pair : Velocity d × Velocity d => ⟪pair.1, pair.2⟫_ℝ) :=
      contDiff_inner
    fun_prop
  · fun_prop

variable {M : RawIncidence} {d : ℕ}

private theorem contDiffAt_literalResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (strict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    ContDiffAt ℝ 1
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom)
      outputs := by
  letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
  apply contDiffAt_pi.mpr
  intro atom
  let incoming : (M.Atom → Definition73LocalPhaseTimeOutput d) →
      PhasePoint d × PhasePoint d := fun current =>
    (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, current)).1
  have hincoming : ContDiffAt ℝ 1 incoming outputs :=
    (definition73HistoryIncomingContinuousLinearMap hpath presentations atom).contDiff.contDiffAt.comp
      outputs (contDiffAt_const.prodMk contDiffAt_id)
  have houtput : ContDiffAt ℝ 1
      (fun current : M.Atom → Definition73LocalPhaseTimeOutput d => current atom) outputs := by
    fun_prop
  have hvector := (contDiff_printedVectorResidual (M.atomKind atom) epsilon).contDiffAt.comp
    outputs ((houtput.snd.prodMk hincoming).prodMk houtput.fst)
  have hseparation := (hincoming.fst.fst.sub hincoming.snd.fst).add
    (houtput.snd.smul (hincoming.fst.snd.sub hincoming.snd.snd))
  have nonzero : (incoming outputs).1.1 - (incoming outputs).2.1 +
      (outputs atom).2 • ((incoming outputs).1.2 - (incoming outputs).2.2) ≠ 0 := by
    intro zero
    have negative := strict atom
    change ⟪(incoming outputs).1.2 - (incoming outputs).2.2,
      (incoming outputs).1.1 - (incoming outputs).2.1 +
        (outputs atom).2 • ((incoming outputs).1.2 - (incoming outputs).2.2)⟫_ℝ < 0 at negative
    rw [zero, inner_zero_right] at negative
    exact (lt_irrefl (0 : ℝ)) negative
  exact hvector.prodMk ((hseparation.norm ℝ nonzero).sub contDiffAt_const)

private theorem isOpen_strictOutputs
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    IsOpen (definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :=
  (isOpen_definition73PrintedHistoryStrictStratum hpath presentations).preimage
    (continuous_const.prodMk continuous_id)

private theorem literalResidual_map_nhds
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (strict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    Filter.map (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom)
        (𝓝 outputs) =
      𝓝 (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs) := by
  let residual := definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
  let derivative := fderiv ℝ residual outputs
  have jacobian := ofReal_abs_det_fderiv_definition73FixedBottomLiteralPrintedResidual
    schedule hpath presentations epsilon bottom outputs strict
  have positive := (definition73FixedBottomRadialJacobianProduct_pos_ne_top
    hpath presentations bottom outputs strict).1
  have determinant : derivative.det ≠ 0 := by
    intro zero
    change ENNReal.ofReal |derivative.det| = _ at jacobian
    rw [zero, abs_zero, ENNReal.ofReal_zero] at jacobian
    exact positive.ne' jacobian.symm
  let equivalence := derivative.toContinuousLinearEquivOfDetNeZero determinant
  have smooth := contDiffAt_literalResidual hpath presentations epsilon bottom outputs strict
  have differentiable : HasFDerivAt residual (equivalence : _ →L[ℝ] _) outputs := by
    simpa only [equivalence, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      using (smooth.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  exact (smooth.hasStrictFDerivAt' differentiable
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).map_nhds_eq_of_equiv

private theorem literalResidual_restrict_isOpenMap
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    IsOpenMap
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom)) := by
  let stratum := definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  let residual := definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
  have hopen : IsOpen stratum := isOpen_strictOutputs hpath presentations bottom
  apply isOpenMap_iff_nhds_le.mpr
  intro outputs
  have ambient := literalResidual_map_nhds schedule hpath presentations epsilon bottom
    outputs.1 outputs.2
  have subtypeNeighborhood := hopen.isOpenEmbedding_subtypeVal.map_nhds_eq outputs
  have equality : Filter.map (stratum.domRestrict residual) (𝓝 outputs) =
      𝓝 (residual outputs.1) := by
    calc
      _ = Filter.map residual (Filter.map (Subtype.val : stratum →
          (M.Atom → Definition73LocalPhaseTimeOutput d)) (𝓝 outputs)) := by
            rw [Filter.map_map]
            rfl
      _ = Filter.map residual (𝓝 outputs.1) := by rw [subtypeNeighborhood]
      _ = _ := ambient
  exact equality.ge

/-- The actual literal residual is a partial homeomorphism on its ENTIRE
strict stratum, not only near a supplied contact solution. Empty source
strata and the zero-atom output carrier require no special premise. -/
def definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    OpenPartialHomeomorph (M.Atom → Definition73LocalPhaseTimeOutput d)
      (M.Atom → Definition73LocalPhaseTimeOutput d) := by
  let stratum := definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  let residual := definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
  have injective : Set.InjOn residual stratum := by
    intro first hfirst second hsecond equal
    apply (injOn_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom) hfirst hsecond
    exact (definition73PrintedHistoryRadiusResidualMeasurableEquiv epsilon).injective equal
  have continuous : ContinuousOn residual stratum := by
    intro outputs strict
    exact (contDiffAt_literalResidual hpath presentations epsilon bottom outputs strict).continuousAt.continuousWithinAt
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    (injective.toPartialEquiv residual stratum) continuous
    (literalResidual_restrict_isOpenMap schedule hpath presentations epsilon bottom)
    (isOpen_strictOutputs hpath presentations bottom)

/-- All three coordinate readers are literal: the forward function is the
old residual, the source is the old strict stratum, and the target is its
complete actual image. In particular no residual solution is assumed. -/
theorem definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph_coordinates
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom
    (coordinates : (M.Atom → Definition73LocalPhaseTimeOutput d) →
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ∧
      coordinates.source = definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
      coordinates.target = definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom :=
  ⟨rfl, rfl, rfl⟩

/-- The SAME inverse is continuous on the exact original residual image.
The partial-homeomorphism inverse identities also hold there literally;
there is no assumed continuous choice of contact solutions. -/
theorem continuousOn_definition73FixedBottomLiteralPrintedResidual_inverse
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ContinuousOn
      (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule hpath presentations epsilon bottom).symm
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :=
  (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom).continuousOn_invFun

end

end Boltzmann.Molecule
