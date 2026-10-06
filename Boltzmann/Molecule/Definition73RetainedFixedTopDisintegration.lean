module

public import Boltzmann.Molecule.Definition73BackwardRawTopReadback
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Simultaneous literal fixed-top fibers of the actual regular source

Original particle lines are partitioned by whether their actual top end is
in the ORIGINAL fixed-end carrier. The selected line block is then reindexed
by those literal fixed top edges, using the proved line/top-end bijection.
This is a native volume chart with scalar one. Empty ends belong to the
complement, and either block may be empty.

The new kernel integrates the actual backward raw kernel over exactly the
complementary top coordinates. EVERY supplied fixed-top tuple is read back
almost everywhere under its own constructed fiber, for arbitrary real
radius and dimension. The fibers retain all original edge and atom-time
coordinates and their actual mass, not normalized probabilities.

For positive radius and dimension, the already proved backward assembly
identifies the original regular source with native fixed-top volume bound
to these actual fibers, including the FULL retained-parameter joint law.
This does not condition the original fixed-bottom coordinates as well,
prove every-input regular-contact support, identify unrestricted Delta, or
close the fixed-end/star operator identity of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedFixedTopDisintegration

open Classical MeasureTheory ProbabilityTheory
open RegularJointBackwardAssembly BackwardRawTopReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The literal original top edges which are fixed nonempty ends. -/
abbrev FixedTopEdge (M : RawIncidence) :=
  {edge : M.TopEnd // edge.1 ∈ M.fixedEndEdges}

abbrev FixedTopPhase (d : ℕ) (M : RawIncidence) :=
  FixedTopEdge M → PhasePoint d

/-- Original lines selected by the status of their actual top end. -/
abbrev FixedTopLine (hpath : M.LinePathWellFormed) :=
  {line : M.Line // (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges}

/-- The literal complementary line carrier, including every empty line. -/
abbrev ComplementTopLine (hpath : M.LinePathWellFormed) :=
  {line : M.Line // (hpath.lineEnds.topEndOf line).1 ∉ M.fixedEndEdges}

abbrev ComplementTopPhase (d : ℕ) {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :=
  ComplementTopLine hpath → PhasePoint d

/-- Exact selected-line to literal-fixed-top-edge identification. The inverse
uses the original edge's own line; no cardinality-only matching is chosen. -/
def fixedTopLineEquiv (hpath : M.LinePathWellFormed) :
    FixedTopLine hpath ≃ FixedTopEdge M where
  toFun line := ⟨hpath.lineEnds.topEndOf line.1, line.2⟩
  invFun edge := ⟨M.lineOfEdge edge.1.1, by
    rw [hpath.lineEnds.topEndOf_lineOfEdge edge.1]
    exact edge.2⟩
  left_inv line := by
    apply Subtype.ext
    exact hpath.lineEnds.lineOfEdge_topEndOf line.1
  right_inv edge := by
    apply Subtype.ext
    exact hpath.lineEnds.topEndOf_lineOfEdge edge.1

/-- Empty top ends cannot disappear into the fixed block. -/
theorem emptyTopEnd_mem_complement (hpath : M.LinePathWellFormed)
    (line : M.Line) (hempty : M.edgeForm (hpath.lineEnds.topEndOf line).1 = .emptyEnd) :
    (hpath.lineEnds.topEndOf line).1 ∉ M.fixedEndEdges := by
  intro hfixed
  have hform := (M.mem_fixedEndEdges (hpath.lineEnds.topEndOf line).1).mp hfixed
  rw [hempty] at hform
  cases hform

/-- Simultaneous native chart: fixed coordinates have their literal original
top-edge identities; all complementary original line identities remain. -/
def topSplit (hpath : M.LinePathWellFormed) :
    Definition73LinePhaseConfiguration d M ≃ᵐ
      FixedTopPhase d M × ComplementTopPhase d hpath :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : M.Line => PhasePoint d)
    (fun line => (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : FixedTopEdge M => PhasePoint d)
        (fixedTopLineEquiv hpath))
      (MeasurableEquiv.refl (ComplementTopPhase d hpath)))

theorem topSplit_apply (hpath : M.LinePathWellFormed)
    (top : Definition73LinePhaseConfiguration d M) :
    topSplit hpath top =
      ((fun edge : FixedTopEdge M => top (M.lineOfEdge edge.1.1)),
        fun line : ComplementTopLine hpath => top line.1) := by
  apply Prod.ext
  · funext edge
    obtain ⟨line, rfl⟩ := (fixedTopLineEquiv hpath).surjective edge
    change MeasurableEquiv.piCongrLeft (fun _ : FixedTopEdge M => PhasePoint d)
        (fixedTopLineEquiv hpath) (fun source => top source.1)
        (fixedTopLineEquiv hpath line) =
      top (M.lineOfEdge (hpath.lineEnds.topEndOf line.1).1)
    rw [MeasurableEquiv.piCongrLeft_apply_apply,
      hpath.lineEnds.lineOfEdge_topEndOf]
  · rfl

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance fixedTopVolume_sigmaFinite :
    SigmaFinite (volume : Measure (FixedTopPhase d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance complementTopVolume_sigmaFinite (hpath : M.LinePathWellFormed) :
    SigmaFinite (volume : Measure (ComplementTopPhase d hpath)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance lineVolume_sigmaFinite :
    SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The exact simultaneous fixed-top/complement chart preserves native
volume with scalar one, including empty index blocks and dimension zero. -/
theorem measurePreserving_topSplit (hpath : M.LinePathWellFormed) :
    MeasurePreserving (topSplit (d := d) hpath)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (FixedTopPhase d M)).prod
        (volume : Measure (ComplementTopPhase d hpath))) := by
  letI : Fintype (FixedTopLine hpath) :=
    Subtype.fintype (fun line : M.Line =>
      (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges)
  letI : SigmaFinite (volume : Measure (FixedTopLine hpath → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Line => PhasePoint d)
    (fun line => (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges)
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : FixedTopEdge M => PhasePoint d) (fixedTopLineEquiv hpath)
  exact (reindex.prod
    (MeasurePreserving.id (volume : Measure (ComplementTopPhase d hpath)))).comp split

/-- Read all original fixed TOP coordinates while retaining the entire raw
state elsewhere. Original fixed-bottom coordinates are not discarded. -/
def fixedTopReader (state : Definition73AllEdgeRealAssociatedVariables d M) :
    FixedTopPhase d M :=
  fun edge => state.1 edge.1.1

theorem measurable_fixedTopReader :
    Measurable (fixedTopReader (d := d) (M := M)) := by
  exact measurable_pi_lambda _ fun edge =>
    (measurable_pi_apply edge.1.1).comp measurable_fst

/-- The selected native line block is EXACTLY the literal fixed-top reader,
not an abstract relabeling identified only almost everywhere. -/
theorem fixedTopReader_eq_split (hpath : M.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedTopReader state = (topSplit hpath (originalTopReader hpath state)).1 := by
  rw [topSplit_apply]
  funext edge
  change state.1 edge.1.1 = state.1 (hpath.lineEnds.topEndOf (M.lineOfEdge edge.1.1)).1
  rw [hpath.lineEnds.topEndOf_lineOfEdge edge.1]

/-- Integrate only the literal complementary top-line phase volume against
the actually constructed backward raw kernel. No disintegration is assumed. -/
def retainedFixedTopKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (FixedTopPhase d M) (Definition73AllEdgeRealAssociatedVariables d M) :=
  ((backwardRegularStateKernel schedule hpath presentations epsilon).comap
    (topSplit hpath).symm (topSplit hpath).symm.measurable) ∘ₖ
      (Kernel.id ×ₖ Kernel.const (FixedTopPhase d M)
        (volume : Measure (ComplementTopPhase d hpath)))

theorem isSFiniteKernel_retainedFixedTopKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (retainedFixedTopKernel (d := d) schedule hpath presentations epsilon) := by
  letI := isSFiniteKernel_backwardRegularStateKernel
    (d := d) schedule hpath presentations epsilon
  unfold retainedFixedTopKernel
  infer_instance

/-- EVERY fixed-top input has the literal complementary-volume formula,
with the full original state and actual (possibly zero/infinite) mass. -/
theorem lintegral_retainedFixedTopKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedTopPhase d M)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ state, F state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      ∫⁻ other, ∫⁻ state, F state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon
          ((topSplit hpath).symm (fixed, other))
        ∂(volume : Measure (ComplementTopPhase d hpath)) := by
  rw [retainedFixedTopKernel, Kernel.lintegral_comp _ _ _ hF]
  exact Kernel.lintegral_id_prod hF.lintegral_kernel
    (Kernel.const (FixedTopPhase d M)
      (volume : Measure (ComplementTopPhase d hpath))) fixed

theorem retainedFixedTopKernel_apply
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedTopPhase d M)
    {s : Set (Definition73AllEdgeRealAssociatedVariables d M)} (hs : MeasurableSet s) :
    retainedFixedTopKernel schedule hpath presentations epsilon fixed s =
      ∫⁻ other, backwardRegularStateKernel schedule hpath presentations epsilon
        ((topSplit hpath).symm (fixed, other)) s
        ∂(volume : Measure (ComplementTopPhase d hpath)) := by
  rw [retainedFixedTopKernel, Kernel.comp_apply' _ _ _ hs]
  exact Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs)
    (Kernel.const (FixedTopPhase d M)
      (volume : Measure (ComplementTopPhase d hpath))) fixed

/-- Simultaneous literal fixed-top readback for EACH supplied fixed tuple.
This is derived from every-input backward readback, never by restricting a
native-volume almost-everywhere assertion to a singular fixed slice. -/
theorem retainedFixedTopKernel_ae_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedTopPhase d M) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      fixedTopReader state = fixed := by
  rw [ae_iff]
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ¬ fixedTopReader state = fixed} :=
    (measurableSet_eq_fun measurable_fixedTopReader measurable_const).compl
  rw [retainedFixedTopKernel_apply schedule hpath presentations epsilon fixed hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro other
  apply ae_iff.mp
  filter_upwards [backwardRegularStateKernel_ae_originalTop
    schedule hpath presentations epsilon ((topSplit hpath).symm (fixed, other))]
      with state hstate
  rw [fixedTopReader_eq_split hpath, hstate, (topSplit hpath).apply_symm_apply]

/-- Actual mass times Dirac: no probability normalization or cancellation
at zero/infinite mass is performed. -/
theorem retainedFixedTopKernel_map_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel schedule hpath presentations epsilon fixed).map
        fixedTopReader =
      (retainedFixedTopKernel schedule hpath presentations epsilon fixed Set.univ) •
        Measure.dirac fixed := by
  rw [Measure.map_congr
    (retainedFixedTopKernel_ae_readback schedule hpath presentations epsilon fixed)]
  exact Measure.map_const _ _

/-- Reconstruct the ORIGINAL regular joint source by actual fixed-top
fibers. Positivity appears only through the existing backward assembly;
fiber construction and every-input readback above needed no positivity. -/
theorem lintegral_joint_eq_retainedFixedTop
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ state, F state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, F state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
        ∂(volume : Measure (FixedTopPhase d M)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel
    (d := d) schedule hpath presentations epsilon
  rw [regularJointMeasure_eq_backwardRegularStateKernel_comp
    schedule hpath presentations hd he]
  rw [Measure.lintegral_bind
    (Kernel.aemeasurable (backwardRegularStateKernel schedule hpath presentations epsilon))
    hF.aemeasurable]
  have hinner : Measurable (fun top : Definition73LinePhaseConfiguration d M =>
      ∫⁻ state, F state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon top) :=
    hF.lintegral_kernel
  calc
    _ = ∫⁻ pair : FixedTopPhase d M × ComplementTopPhase d hpath,
        ∫⁻ state, F state
          ∂backwardRegularStateKernel schedule hpath presentations epsilon
            ((topSplit hpath).symm pair)
          ∂((volume : Measure (FixedTopPhase d M)).prod
            (volume : Measure (ComplementTopPhase d hpath))) :=
      (((measurePreserving_topSplit hpath).symm (topSplit hpath)).lintegral_comp hinner).symm
    _ = ∫⁻ fixed, ∫⁻ other, ∫⁻ state, F state
          ∂backwardRegularStateKernel schedule hpath presentations epsilon
            ((topSplit hpath).symm (fixed, other))
          ∂(volume : Measure (ComplementTopPhase d hpath))
          ∂(volume : Measure (FixedTopPhase d M)) :=
      MeasureTheory.lintegral_prod _
        (hinner.comp (topSplit hpath).symm.measurable).aemeasurable
    _ = _ := lintegral_congr fun fixed =>
      (lintegral_retainedFixedTopKernel schedule hpath presentations epsilon fixed hF).symm

/-- The SAME arbitrary measurable nonnegative test of the retained tuple
and the COMPLETE original raw state, without a product-test assumption. -/
theorem lintegral_joint_retainedFixedTop_test
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : FixedTopPhase d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ state, Q (fixedTopReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, Q (fixed, state)
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
        ∂(volume : Measure (FixedTopPhase d M)) := by
  have htest : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q (fixedTopReader state, state)) :=
    hQ.comp (measurable_fixedTopReader.prodMk measurable_id)
  rw [lintegral_joint_eq_retainedFixedTop schedule hpath presentations hd he htest]
  apply lintegral_congr
  intro fixed
  apply lintegral_congr_ae
  filter_upwards [retainedFixedTopKernel_ae_readback
    schedule hpath presentations epsilon fixed] with state hstate
  rw [hstate]

/-- Exact retained-fixed-TOP joint law of the EXISTING regular source, with
all original bottom coordinates and signed atom times still present. -/
theorem joint_map_retainedFixedTop_eq_compProd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon).map
        (fun state => (fixedTopReader state, state)) =
      (volume : Measure (FixedTopPhase d M)) ⊗ₘ
        retainedFixedTopKernel schedule hpath presentations epsilon := by
  letI := isSFiniteKernel_retainedFixedTopKernel
    (d := d) schedule hpath presentations epsilon
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (fixedTopReader state, state)) :=
    measurable_fixedTopReader.prodMk measurable_id
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ hread,
    lintegral_joint_retainedFixedTop_test schedule hpath presentations hd he hQ,
    Measure.lintegral_compProd hQ]

/-- All original fixed labels, including fixed BOTTOM labels, remain in the
same joint test. Only original fixed TOP phases are external here. -/
theorem lintegral_joint_allFixedLabels_retained
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : FixedTopPhase d M ×
      (Definition73FixedPhaseConfiguration d M × Definition73AllEdgeRealAssociatedVariables d M)
        → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (fixedTopReader state,
        (definition73RestrictFixedPhase d M state.1, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ fixed, ∫⁻ state, Q (fixed,
        (definition73RestrictFixedPhase d M state.1, state))
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
        ∂(volume : Measure (FixedTopPhase d M)) := by
  exact lintegral_joint_retainedFixedTop_test schedule hpath presentations hd he
    (Q := fun pair => Q (pair.1,
      (definition73RestrictFixedPhase d M pair.2.1, pair.2)))
    (hQ.comp (measurable_fst.prodMk
      (((measurable_definition73RestrictFixedPhase d M).comp
        (measurable_fst.comp measurable_snd)).prodMk measurable_snd)))

/-- The independently constructed residual-Dirac source has the SAME native
fixed-top joint law after its proved literal complete-history decoding. -/
theorem residualJoint_map_retainedFixedTop_eq_compProd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (schedule.definition73ResidualDiracJointHistoryMeasure
      (d := d) hpath presentations epsilon).map
        (fun history =>
          let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
          (fixedTopReader state, state)) =
      (volume : Measure (FixedTopPhase d M)) ⊗ₘ
        retainedFixedTopKernel schedule hpath presentations epsilon := by
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (fixedTopReader state, state)) :=
    measurable_fixedTopReader.prodMk measurable_id
  rw [← joint_map_retainedFixedTop_eq_compProd schedule hpath presentations hd he,
    ← schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse hpath presentations epsilon,
    Measure.map_map hread
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable]
  rfl

end

end Boltzmann.Molecule.RetainedFixedTopDisintegration
