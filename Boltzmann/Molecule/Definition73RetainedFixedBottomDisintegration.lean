module

public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Definition73ResidualDiracJointAssembly
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Actual fixed-bottom disintegration with all original fixed labels retained

The native bottom volume is split by membership in the ORIGINAL fixed-end
carrier. Only the complementary bottom phases are integrated in the new
kernel. Its values are constructed from the actual regular raw boundary
kernel, not supplied as a disintegration assumption. The exact joint law
retains every fixed-end phase as an output/test coordinate; in particular
fixed top ends are not assigned an artificial independent volume.

All identities keep the actual kernel mass, including zero fibers. The
fixed-bottom readback is almost everywhere for EACH supplied bottom-fixed
tuple, not a choice of conditional kernels at almost every parameter.
Empty bottom subcarriers, empty ends, arbitrary dimensions and real radii
are retained, with no fullness assumption or epsilon normalization.

This is a disintegration of the existing REGULAR scheduled joint measure
and its independently constructed residual-Dirac realization. It does not
prove an unrestricted Delta identity, a pointwise density in fixed-top
parameters, the independent source/cut gluing identity, or Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedFixedBottomDisintegration

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- Literal bottom ends which are original fixed nonempty ends. -/
abbrev FixedBottomEdge (M : RawIncidence) :=
  {edge : M.BottomEnd // edge.1 ∈ M.fixedEndEdges}

/-- Every remaining literal bottom end, including all empty ends. -/
abbrev ComplementBottomEdge (M : RawIncidence) :=
  {edge : M.BottomEnd // edge.1 ∉ M.fixedEndEdges}

abbrev FixedBottomPhase (d : ℕ) (M : RawIncidence) :=
  FixedBottomEdge M → PhasePoint d

abbrev ComplementBottomPhase (d : ℕ) (M : RawIncidence) :=
  ComplementBottomEdge M → PhasePoint d

/-- Exact original-bottom partition; both branches retain raw edge identities. -/
def bottomSplit (d : ℕ) (M : RawIncidence) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      FixedBottomPhase d M × ComplementBottomPhase d M :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.BottomEnd => PhasePoint d)
    (fun edge => edge.1 ∈ M.fixedEndEdges)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance fixedBottomVolume_sigmaFinite :
    SigmaFinite (volume : Measure (FixedBottomPhase d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance complementBottomVolume_sigmaFinite :
    SigmaFinite (volume : Measure (ComplementBottomPhase d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Native bottom phase volume splits with scalar one, without fullness. -/
theorem measurePreserving_bottomSplit (d : ℕ) (M : RawIncidence) :
    MeasurePreserving (bottomSplit d M)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
      ((volume : Measure (FixedBottomPhase d M)).prod
        (volume : Measure (ComplementBottomPhase d M))) := by
  have hfixed : Fintype.ofFinite (FixedBottomEdge M) =
      Subtype.fintype (fun edge : M.BottomEnd => edge.1 ∈ M.fixedEndEdges) :=
    Subsingleton.elim _ _
  have hother : Fintype.ofFinite (ComplementBottomEdge M) =
      Subtype.fintype (fun edge : M.BottomEnd => edge.1 ∉ M.fixedEndEdges) :=
    Subsingleton.elim _ _
  have fixedVolume : (volume : Measure (FixedBottomPhase d M)) =
      @Measure.pi (FixedBottomEdge M) (fun _ => PhasePoint d)
        (Subtype.fintype (fun edge : M.BottomEnd => edge.1 ∈ M.fixedEndEdges))
        (fun _ => inferInstance) (fun _ => volume) := by
    rw [volume_pi]
    exact congrArg (fun enumeration : Fintype (FixedBottomEdge M) =>
      @Measure.pi (FixedBottomEdge M) (fun _ => PhasePoint d) enumeration
        (fun _ => inferInstance) (fun _ => volume)) hfixed
  have otherVolume : (volume : Measure (ComplementBottomPhase d M)) =
      @Measure.pi (ComplementBottomEdge M) (fun _ => PhasePoint d)
        (Subtype.fintype (fun edge : M.BottomEnd => edge.1 ∉ M.fixedEndEdges))
        (fun _ => inferInstance) (fun _ => volume) := by
    rw [volume_pi]
    exact congrArg (fun enumeration : Fintype (ComplementBottomEdge M) =>
      @Measure.pi (ComplementBottomEdge M) (fun _ => PhasePoint d) enumeration
        (fun _ => inferInstance) (fun _ => volume)) hother
  rw [fixedVolume, otherVolume]
  exact measurePreserving_piEquivPiSubtypeProd
    (fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    (fun edge => edge.1 ∈ M.fixedEndEdges)

/-- Read the actual original fixed-bottom coordinates from a complete state. -/
def fixedBottomReader (state : Definition73AllEdgeRealAssociatedVariables d M) :
    FixedBottomPhase d M :=
  fun edge => state.1 edge.1.1

theorem measurable_fixedBottomReader :
    Measurable (fixedBottomReader (d := d) (M := M)) := by
  exact measurable_pi_lambda _ fun edge =>
    (measurable_pi_apply edge.1.1).comp measurable_fst

/-- Fixed-bottom coordinates are the first genuine bottom-partition block. -/
theorem fixedBottomReader_eq_split
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedBottomReader state =
      (bottomSplit d M (definition73BottomEndPhaseRestriction state.1)).1 := rfl

/-- Integrate exactly the complementary bottom phases through the actual raw
kernel, retaining the whole output state and all its original fixed labels. -/
def retainedFixedBottomKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (FixedBottomPhase d M) (Definition73AllEdgeRealAssociatedVariables d M) :=
  ((schedule.definition73RawBottomBoundaryKernel presentations epsilon).comap
    (bottomSplit d M).symm (bottomSplit d M).symm.measurable) ∘ₖ
      (Kernel.id ×ₖ Kernel.const (FixedBottomPhase d M)
        (volume : Measure (ComplementBottomPhase d M)))

/-- The constructed partial kernel is genuinely s-finite; no probability or
uniform mass hypothesis is needed for any kernel composition. -/
theorem isSFiniteKernel_retainedFixedBottomKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (retainedFixedBottomKernel (d := d) schedule presentations epsilon) := by
  letI := schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel
    (d := d) presentations epsilon
  unfold retainedFixedBottomKernel
  infer_instance

/-- Every supplied fixed-bottom tuple has its literal complementary-volume
formula, using the actual raw fibers rather than a normalized replacement. -/
theorem lintegral_retainedFixedBottomKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ state, F state ∂retainedFixedBottomKernel schedule presentations epsilon fixed =
      ∫⁻ other, ∫⁻ state, F state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          ((bottomSplit d M).symm (fixed, other))
        ∂(volume : Measure (ComplementBottomPhase d M)) := by
  rw [retainedFixedBottomKernel, Kernel.lintegral_comp _ _ _ hF]
  exact Kernel.lintegral_id_prod hF.lintegral_kernel
    (Kernel.const (FixedBottomPhase d M)
      (volume : Measure (ComplementBottomPhase d M))) fixed

/-- The corresponding measurable-set formula is used to retain pointwise
parameter readback under the partially integrated kernel. -/
theorem retainedFixedBottomKernel_apply
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M)
    {s : Set (Definition73AllEdgeRealAssociatedVariables d M)} (hs : MeasurableSet s) :
    retainedFixedBottomKernel schedule presentations epsilon fixed s =
      ∫⁻ other, schedule.definition73RawBottomBoundaryKernel presentations epsilon
        ((bottomSplit d M).symm (fixed, other)) s
        ∂(volume : Measure (ComplementBottomPhase d M)) := by
  rw [retainedFixedBottomKernel, Kernel.comp_apply' _ _ _ hs]
  exact Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs)
    (Kernel.const (FixedBottomPhase d M)
      (volume : Measure (ComplementBottomPhase d M))) fixed

/-- For EVERY fixed-bottom tuple, the output reads back that exact tuple
almost everywhere. Fixed-top coordinates are still genuine kernel outputs. -/
theorem retainedFixedBottomKernel_ae_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M) :
    ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
      fixedBottomReader state = fixed := by
  rw [ae_iff]
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ¬ fixedBottomReader state = fixed} :=
    (measurableSet_eq_fun measurable_fixedBottomReader measurable_const).compl
  rw [retainedFixedBottomKernel_apply schedule presentations epsilon fixed hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro other
  apply ae_iff.mp
  filter_upwards [schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
    hpath presentations epsilon ((bottomSplit d M).symm (fixed, other))] with state hstate
  rw [fixedBottomReader_eq_split, hstate, (bottomSplit d M).apply_symm_apply]

/-- Support gives actual total mass times a Dirac measure, not unit mass. -/
theorem retainedFixedBottomKernel_map_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M) :
    (retainedFixedBottomKernel schedule presentations epsilon fixed).map
        fixedBottomReader =
      (retainedFixedBottomKernel schedule presentations epsilon fixed Set.univ) •
        Measure.dirac fixed := by
  rw [Measure.map_congr
    (retainedFixedBottomKernel_ae_readback schedule hpath presentations epsilon fixed)]
  exact Measure.map_const _ _

/-- Native bottom Fubini reconstructs the already defined regular joint
measure from the new actual fixed-bottom fibers. No marginal is assumed. -/
theorem lintegral_joint_eq_retainedFixedBottom
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ state, F state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, F state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed
        ∂(volume : Measure (FixedBottomPhase d M)) := by
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hF]
  have hinner : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
      ∫⁻ state, F state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) :=
    hF.lintegral_kernel
  calc
    _ = ∫⁻ pair : FixedBottomPhase d M × ComplementBottomPhase d M,
        ∫⁻ state, F state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
            ((bottomSplit d M).symm pair)
          ∂((volume : Measure (FixedBottomPhase d M)).prod
            (volume : Measure (ComplementBottomPhase d M))) :=
      (((measurePreserving_bottomSplit d M).symm (bottomSplit d M)).lintegral_comp hinner).symm
    _ = ∫⁻ fixed, ∫⁻ other, ∫⁻ state, F state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
            ((bottomSplit d M).symm (fixed, other))
          ∂(volume : Measure (ComplementBottomPhase d M))
          ∂(volume : Measure (FixedBottomPhase d M)) :=
      MeasureTheory.lintegral_prod _
        (hinner.comp (bottomSplit d M).symm.measurable).aemeasurable
    _ = _ := lintegral_congr fun fixed =>
      (lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hF).symm

/-- The same arbitrary joint test retains the actual fixed-bottom parameter
alongside the complete output; no product-test hypothesis is used. -/
theorem lintegral_joint_retainedFixedBottom_test
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : FixedBottomPhase d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ state, Q (fixedBottomReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, Q (fixed, state)
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed
        ∂(volume : Measure (FixedBottomPhase d M)) := by
  have htest : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q (fixedBottomReader state, state)) :=
    hQ.comp (measurable_fixedBottomReader.prodMk measurable_id)
  rw [lintegral_joint_eq_retainedFixedBottom schedule presentations epsilon htest]
  apply lintegral_congr
  intro fixed
  apply lintegral_congr_ae
  filter_upwards [retainedFixedBottomKernel_ae_readback
    schedule hpath presentations epsilon fixed] with state hstate
  rw [hstate]

/-- Measure-level retained-parameter identity for the actual regular joint
law. The right-hand composition-product is proved genuinely s-finite. -/
theorem joint_map_retainedFixedBottom_eq_compProd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon).map
        (fun state => (fixedBottomReader state, state)) =
      (volume : Measure (FixedBottomPhase d M)) ⊗ₘ
        retainedFixedBottomKernel schedule presentations epsilon := by
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule presentations epsilon
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (fixedBottomReader state, state)) :=
    measurable_fixedBottomReader.prodMk measurable_id
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ hread,
    lintegral_joint_retainedFixedBottom_test schedule hpath presentations epsilon hQ,
    Measure.lintegral_compProd hQ]

/-- All original fixed labels, including fixed top ends, remain in the SAME
joint test. Only fixed-bottom labels are external fiber parameters here. -/
theorem lintegral_joint_allFixedLabels_retained
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : FixedBottomPhase d M ×
      (Definition73FixedPhaseConfiguration d M × Definition73AllEdgeRealAssociatedVariables d M)
        → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (fixedBottomReader state,
        (definition73RestrictFixedPhase d M state.1, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, Q (fixed,
        (definition73RestrictFixedPhase d M state.1, state))
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed
        ∂(volume : Measure (FixedBottomPhase d M)) := by
  exact lintegral_joint_retainedFixedBottom_test schedule hpath presentations epsilon
    (Q := fun pair => Q (pair.1,
      (definition73RestrictFixedPhase d M pair.2.1, pair.2)))
    (hQ.comp (measurable_fst.prodMk
      (((measurable_definition73RestrictFixedPhase d M).comp
        (measurable_fst.comp measurable_snd)).prodMk measurable_snd)))

/-- The independently constructed residual-Dirac joint source has the SAME
retained-fixed-bottom law after its proved literal history decoding. -/
theorem residualJoint_map_retainedFixedBottom_eq_compProd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ResidualDiracJointHistoryMeasure
      (d := d) hpath presentations epsilon).map
        (fun history =>
          let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
          (fixedBottomReader state, state)) =
      (volume : Measure (FixedBottomPhase d M)) ⊗ₘ
        retainedFixedBottomKernel schedule presentations epsilon := by
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (fixedBottomReader state, state)) :=
    measurable_fixedBottomReader.prodMk measurable_id
  rw [← joint_map_retainedFixedBottom_eq_compProd schedule hpath presentations epsilon,
    ← schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse hpath presentations epsilon,
    Measure.map_map hread
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable]
  rfl
end

end Boltzmann.Molecule.RetainedFixedBottomDisintegration
