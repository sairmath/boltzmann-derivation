module

public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# One native complementary top coordinate at every literal fixed-top tuple

The domain of the chart below is the EXISTING `ComplementTopPhase`: only
the native volume already present in `retainedFixedTopKernel` is split.
The first coordinate is an original line whose actual top end is not in
the original fixed-end carrier. The remaining carrier is the literal
subtype of original lines satisfying both original conditions. Its exact
identification with the nested subtype used in the native Pi split is
exhibited, not chosen by cardinality.

All literal fixed-top phases are held pointwise. The inverse is assembled
through the EXISTING `topSplit`, so all original line coordinates, including
empty lines, retain their identities. The native-volume coefficient is one;
the remaining carrier may be empty and dimension and radius are arbitrary.

The final identity tests the complete original raw state against the
EXISTING retained kernel. No actual singular source marginal is replaced
by product volume. No terminal C surface formula, mixed fixed-bottom
disintegration, unrestricted Delta, or global Proposition 8.14 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeFixedTopComplementSplit

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly BackwardRawTopReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The unchanged ORIGINAL complementary lines other than the first line. -/
abbrev RemainingTopLine (hpath : M.LinePathWellFormed) (first : M.Line) :=
  {line : M.Line //
    (hpath.lineEnds.topEndOf line).1 ∉ M.fixedEndEdges ∧ line ≠ first}

abbrev RemainingTopPhase (d : ℕ) {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (first : M.Line) :=
  RemainingTopLine hpath first → PhasePoint d

private def firstIndexEquiv (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges) :
    Unit ≃ {line : ComplementTopLine hpath // line.1 = first} where
  toFun _ := ⟨⟨first, hfirst⟩, rfl⟩
  invFun _ := ()
  left_inv := by intro index; cases index; rfl
  right_inv line := by
    apply Subtype.ext
    apply Subtype.ext
    exact line.2.symm

/-- Exact original-line identification of the native split's nested
remaining subtype. Both maps retain the very same original line. -/
def remainingIndexEquiv (hpath : M.LinePathWellFormed) (first : M.Line) :
    {line : ComplementTopLine hpath // line.1 ≠ first} ≃
      RemainingTopLine hpath first where
  toFun line := ⟨line.1.1, line.1.2, line.2⟩
  invFun line := ⟨⟨line.1, line.2.1⟩, line.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split the literal existing complementary top phase carrier, with its
first original line phase and every other original complementary line. -/
def complementSplit (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges) :
    ComplementTopPhase d hpath ≃ᵐ
      PhasePoint d × RemainingTopPhase d hpath first :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ComplementTopLine hpath => PhasePoint d)
    (fun line => line.1 = first)).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.piCongrLeft
        (fun _ : {line : ComplementTopLine hpath // line.1 = first} => PhasePoint d)
        (firstIndexEquiv hpath first hfirst)).symm.trans
          (MeasurableEquiv.funUnique Unit (PhasePoint d)))
      (MeasurableEquiv.piCongrLeft
        (fun _ : RemainingTopLine hpath first => PhasePoint d)
        (remainingIndexEquiv hpath first)))

/-- The chart reads the actual first phase and each remaining line's OWN
phase from the original complementary tuple. -/
theorem complementSplit_apply (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (other : ComplementTopPhase d hpath) :
    complementSplit hpath first hfirst other =
      (other ⟨first, hfirst⟩,
        fun line : RemainingTopLine hpath first => other ⟨line.1, line.2.1⟩) := rfl

/-- Exact inverse in the EXISTING complementary phase carrier. -/
def assembleComplement (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (phase : PhasePoint d) (remaining : RemainingTopPhase d hpath first) :
    ComplementTopPhase d hpath :=
  (complementSplit hpath first hfirst).symm (phase, remaining)

theorem measurable_assembleComplement (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges) :
    Measurable (fun pair : PhasePoint d × RemainingTopPhase d hpath first =>
      assembleComplement hpath first hfirst pair.1 pair.2) :=
  (complementSplit hpath first hfirst).symm.measurable

theorem assembleComplement_first (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (phase : PhasePoint d) (remaining : RemainingTopPhase d hpath first) :
    assembleComplement hpath first hfirst phase remaining ⟨first, hfirst⟩ = phase := by
  have readers := (complementSplit (d := d) hpath first hfirst).apply_symm_apply
    (phase, remaining)
  rw [complementSplit_apply] at readers
  exact congrArg Prod.fst readers

theorem assembleComplement_remaining (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (phase : PhasePoint d) (remaining : RemainingTopPhase d hpath first)
    (line : RemainingTopLine hpath first) :
    assembleComplement hpath first hfirst phase remaining ⟨line.1, line.2.1⟩ =
      remaining line := by
  have readers := (complementSplit (d := d) hpath first hfirst).apply_symm_apply
    (phase, remaining)
  rw [complementSplit_apply] at readers
  exact congrFun (congrArg Prod.snd readers) line

theorem assembleComplement_readback (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (other : ComplementTopPhase d hpath) :
    assembleComplement hpath first hfirst (other ⟨first, hfirst⟩)
      (fun line : RemainingTopLine hpath first => other ⟨line.1, line.2.1⟩) = other := by
  have inverse := (complementSplit (d := d) hpath first hfirst).symm_apply_apply other
  rw [complementSplit_apply] at inverse
  exact inverse

instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

instance remainingVolume_sigmaFinite (hpath : M.LinePathWellFormed) (first : M.Line) :
    SigmaFinite (volume : Measure (RemainingTopPhase d hpath first)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Native phase volume, coefficient ONE, on precisely the complementary
carrier appearing in the original retained kernel definition. -/
theorem measurePreserving_complementSplit (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges) :
    MeasurePreserving (complementSplit (d := d) hpath first hfirst)
      (volume : Measure (ComplementTopPhase d hpath))
      ((volume : Measure (PhasePoint d)).prod
        (volume : Measure (RemainingTopPhase d hpath first))) := by
  letI : Fintype {line : ComplementTopLine hpath // line.1 = first} :=
    Subtype.fintype (fun line : ComplementTopLine hpath => line.1 = first)
  letI : SigmaFinite (volume : Measure
      ({line : ComplementTopLine hpath // line.1 = first} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      ({line : ComplementTopLine hpath // line.1 ≠ first} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : ComplementTopLine hpath => PhasePoint d) (fun line => line.1 = first)
  have reindexFirst := (volume_measurePreserving_piCongrLeft
    (fun _ : {line : ComplementTopLine hpath // line.1 = first} => PhasePoint d)
    (firstIndexEquiv hpath first hfirst)).symm _
  have pack := (volume_preserving_funUnique Unit (PhasePoint d)).comp reindexFirst
  have reindexRemaining := volume_measurePreserving_piCongrLeft
    (fun _ : RemainingTopLine hpath first => PhasePoint d)
    (remainingIndexEquiv hpath first)
  exact (pack.prod reindexRemaining).comp split

theorem measurePreserving_assembleComplement (hpath : M.LinePathWellFormed)
    (first : M.Line) (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges) :
    MeasurePreserving (fun pair : PhasePoint d × RemainingTopPhase d hpath first =>
      assembleComplement hpath first hfirst pair.1 pair.2)
      ((volume : Measure (PhasePoint d)).prod
        (volume : Measure (RemainingTopPhase d hpath first)))
      (volume : Measure (ComplementTopPhase d hpath)) :=
  (measurePreserving_complementSplit (d := d) hpath first hfirst).symm
    (complementSplit hpath first hfirst)

/-- Tonelli in the useful order: the first phase is integrated INSIDE the
arbitrary remaining complementary tuple. This is only native volume. -/
theorem lintegral_complement_eq_remaining_first (hpath : M.LinePathWellFormed)
    (first : M.Line) (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    {Q : ComplementTopPhase d hpath → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ other, Q other ∂(volume : Measure (ComplementTopPhase d hpath))) =
      ∫⁻ remaining : RemainingTopPhase d hpath first,
        ∫⁻ phase : PhasePoint d,
          Q (assembleComplement hpath first hfirst phase remaining) := by
  have htest := hQ.comp (measurable_assembleComplement (d := d) hpath first hfirst)
  calc
    _ = ∫⁻ pair, Q (assembleComplement hpath first hfirst pair.1 pair.2)
        ∂(volume : Measure (PhasePoint d)).prod
          (volume : Measure (RemainingTopPhase d hpath first)) :=
      ((measurePreserving_assembleComplement hpath first hfirst).lintegral_comp hQ).symm
    _ = _ := lintegral_prod_symm _ htest.aemeasurable

/-- Reassemble the COMPLETE original top configuration through the
EXISTING fixed-top chart. Every supplied fixed coordinate stays external. -/
def assembleTop (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) :
    Definition73LinePhaseConfiguration d M :=
  (topSplit hpath).symm
    (fixed, assembleComplement hpath first hfirst phase remaining)

theorem measurable_assembleTop (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) :
    Measurable (fun pair : PhasePoint d × RemainingTopPhase d hpath first =>
      assembleTop hpath first hfirst fixed pair.1 pair.2) :=
  (topSplit hpath).symm.measurable.comp
    (measurable_const.prodMk (measurable_assembleComplement hpath first hfirst))

theorem topSplit_assembleTop (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) :
    topSplit hpath (assembleTop hpath first hfirst fixed phase remaining) =
      (fixed, assembleComplement hpath first hfirst phase remaining) :=
  (topSplit hpath).apply_symm_apply _

/-- Every literal original fixed top edge reads its supplied fixed phase. -/
theorem assembleTop_fixed (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) (edge : FixedTopEdge M) :
    assembleTop hpath first hfirst fixed phase remaining (M.lineOfEdge edge.1.1) =
      fixed edge := by
  have readers := topSplit_assembleTop hpath first hfirst fixed phase remaining
  rw [topSplit_apply] at readers
  exact congrFun (congrArg Prod.fst readers) edge

private theorem assembleTop_complement (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) (line : ComplementTopLine hpath) :
    assembleTop hpath first hfirst fixed phase remaining line.1 =
      assembleComplement hpath first hfirst phase remaining line := by
  have readers := topSplit_assembleTop hpath first hfirst fixed phase remaining
  rw [topSplit_apply] at readers
  exact congrFun (congrArg Prod.snd readers) line

theorem assembleTop_first (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) :
    assembleTop hpath first hfirst fixed phase remaining first = phase :=
  (assembleTop_complement hpath first hfirst fixed phase remaining ⟨first, hfirst⟩).trans
    (assembleComplement_first hpath first hfirst phase remaining)

theorem assembleTop_remaining (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) (line : RemainingTopLine hpath first) :
    assembleTop hpath first hfirst fixed phase remaining line.1 = remaining line :=
  (assembleTop_complement hpath first hfirst fixed phase remaining
    ⟨line.1, line.2.1⟩).trans
      (assembleComplement_remaining hpath first hfirst phase remaining line)

/-- The entire original-line formula: fixed labels, first line, and every
other complementary line are all read without relabeling or defaults. -/
theorem assembleTop_apply (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (phase : PhasePoint d)
    (remaining : RemainingTopPhase d hpath first) (line : M.Line) :
    assembleTop hpath first hfirst fixed phase remaining line =
      if hfixed : (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges then
        fixed ⟨hpath.lineEnds.topEndOf line, hfixed⟩
      else if same : line = first then phase else remaining ⟨line, hfixed, same⟩ := by
  by_cases hfixed : (hpath.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges
  · rw [dite_eq_left hfixed]
    have read := assembleTop_fixed hpath first hfirst fixed phase remaining
      ⟨hpath.lineEnds.topEndOf line, hfixed⟩
    simpa only [hpath.lineEnds.lineOfEdge_topEndOf] using read
  · rw [dite_eq_right hfixed]
    by_cases same : line = first
    · subst line
      rw [dite_eq_left rfl]
      exact assembleTop_first hpath first hfirst fixed phase remaining
    · rw [dite_eq_right same]
      exact assembleTop_remaining hpath first hfirst fixed phase remaining
        ⟨line, hfixed, same⟩

/-- Reading and rebuilding recovers the WHOLE original top configuration. -/
theorem assembleTop_readback (hpath : M.LinePathWellFormed) (first : M.Line)
    (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (top : Definition73LinePhaseConfiguration d M) :
    assembleTop hpath first hfirst
      (fun edge : FixedTopEdge M => top (M.lineOfEdge edge.1.1))
      (top first) (fun line : RemainingTopLine hpath first => top line.1) = top := by
  have hcomp := assembleComplement_readback hpath first hfirst
    (fun line : ComplementTopLine hpath => top line.1)
  unfold assembleTop
  rw [hcomp]
  have inverse := (topSplit (d := d) hpath).symm_apply_apply top
  rw [topSplit_apply] at inverse
  exact inverse

/-- The SAME arbitrary measurable nonnegative test of the COMPLETE raw
state, for EVERY literal fixed-top tuple. The first native phase is inside
the remaining native tuple; only the original complement volume is split.
No positivity, normalization, product-test, or empty-complement premise. -/
theorem lintegral_retainedFixedTopKernel_eq_remaining_first
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first : M.Line) (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      ∫⁻ remaining : RemainingTopPhase d hpath first,
        ∫⁻ phase : PhasePoint d,
          ∫⁻ state, Q state
            ∂backwardRegularStateKernel schedule hpath presentations epsilon
              (assembleTop hpath first hfirst fixed phase remaining) := by
  rw [lintegral_retainedFixedTopKernel schedule hpath presentations epsilon fixed hQ]
  have hinner : Measurable (fun other : ComplementTopPhase d hpath =>
      ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon
          ((topSplit hpath).symm (fixed, other))) :=
    hQ.lintegral_kernel.comp
      ((topSplit hpath).symm.measurable.comp (measurable_const.prodMk measurable_id))
  exact lintegral_complement_eq_remaining_first hpath first hfirst hinner

/-- The same pointwise identity also permits arbitrary joint dependence
on ALL supplied literal fixed-top parameters and the complete raw state. -/
theorem lintegral_retainedFixedTopKernel_joint_test
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first : M.Line) (hfirst : (hpath.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M)
    {Q : FixedTopPhase d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ state, Q (fixed, state)
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      ∫⁻ remaining : RemainingTopPhase d hpath first,
        ∫⁻ phase : PhasePoint d,
          ∫⁻ state, Q (fixed, state)
            ∂backwardRegularStateKernel schedule hpath presentations epsilon
              (assembleTop hpath first hfirst fixed phase remaining) :=
  lintegral_retainedFixedTopKernel_eq_remaining_first
    schedule hpath presentations epsilon first hfirst fixed
    (hQ.comp (measurable_const.prodMk measurable_id))

end

end Boltzmann.Molecule.NativeFixedTopComplementSplit
