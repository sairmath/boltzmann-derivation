module

public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native ALL-fixed coordinates for an original single fixed port


Locked arXiv:2408.07818v3, Definition 7.3, Definition 8.11 and
Proposition 9.1(2), printed pages 64--65, 71 and 75--77. The actual
whole-{3} constructor supplies a genuine presentation whose slot0 on its
original side is the unique fixed edge. Here that exact singleton shape
derives the fixed-end side and a scalar-one measurable reindexing between
ALL original fixed phases and the retained-side parameter carrier.

The arbitrary measurable boundary/raw-state test is then transported
through the existing actual retained-bottom or retained-top joint law.
Neither its test nor its signed clocks or original edge labels change.
No atom-count, no-empty, fullness, source-law, finite-mass, integrability
or kind premise is added to these carrier facts. Other empty edges remain
in the actual complementary source. Only the existing top joint law needs
positive dimension and epsilon; both charts and the bottom law do not.

This is a native measure bridge, not a top/bottom symmetry, a replacement
of the actual source, a physical Delta assertion or an analytic estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedNativeChart

open Classical MeasureTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

section Bottom

variable (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations atom).bottomEdgeAtSlot 0)

include fixed_shape in
/-- The unique original fixed label is a genuine bottom end. -/
theorem fixedEnd_isBottomEnd (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) :
    M.IsBottomEnd edge := by
  have form := (M.mem_fixedEndEdges edge).mp fixed
  have endMember := (M.mem_endEdges edge).mpr (Or.inr (Or.inl form))
  have same := (fixed_shape edge).mp fixed
  rw [same] at endMember ⊢
  exact (M.isBottomEnd_iff _).mpr
    ⟨endMember, Or.inr ⟨(presentations atom).bottomPortAtSlot 0,
      (M.mem_portsOfEdge _ _).mpr rfl,
      ((M.mem_bottomPortsAt atom _).mp
        ((presentations atom).bottomPortAtSlot_mem 0)).2⟩⟩

private def fixedBottomEdgeEquiv : FixedBottomEdge M ≃ Definition73FixedEdge M where
  toFun edge := ⟨edge.val.val, edge.property⟩
  invFun edge := ⟨⟨edge.val,
    fixedEnd_isBottomEnd atom presentations fixed_shape edge.val edge.property⟩,
    edge.property⟩
  left_inv edge := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv edge := by
    apply Subtype.ext
    rfl

/-- The ALL-fixed tuple is read at the same literal retained-bottom labels. -/
def fixedBottomChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d M ≃ᵐ FixedBottomPhase d M :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedBottomEdgeEquiv atom presentations fixed_shape)).symm

/-- This chart changes subtype proofs only, not a phase or an edge label. -/
theorem fixedBottomChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d M) (edge : FixedBottomEdge M) :
    fixedBottomChart atom presentations fixed_shape d fixed edge =
      fixed ⟨edge.val.val, edge.property⟩ := rfl

/-- Native ALL-fixed and retained-bottom volumes agree with scalar one. -/
theorem measurePreserving_fixedBottomChart (d : ℕ) :
    MeasurePreserving (fixedBottomChart atom presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
      (volume : Measure (FixedBottomPhase d M)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedBottomEdgeEquiv atom presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge M => PhasePoint d)
        (fixedBottomEdgeEquiv atom presentations fixed_shape))

/-- The SAME arbitrary ALL-fixed/raw-state test under the actual original
joint law, with its actual retained-bottom source and native outer volume. -/
theorem lintegral_joint_allFixed_retainedBottom_test
    {d : ℕ} (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    {Q : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73RestrictFixedPhase d M state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
        ∫⁻ state, Q (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon
            (fixedBottomChart atom presentations fixed_shape d fixed)
        ∂volume := by
  let chart := fixedBottomChart atom presentations fixed_shape d
  let test : FixedBottomPhase d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    fun pair => Q (chart.symm pair.1, pair.2)
  have htest : Measurable test :=
    hQ.comp ((chart.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have reader (state : Definition73AllEdgeRealAssociatedVariables d M) :
      chart.symm (fixedBottomReader state) = definition73RestrictFixedPhase d M state.1 := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = ∫⁻ state, test (fixedBottomReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr
      intro state
      change Q (definition73RestrictFixedPhase d M state.1, state) =
        Q (chart.symm (fixedBottomReader state), state)
      rw [reader state]
    _ = ∫⁻ fixed : FixedBottomPhase d M,
        ∫⁻ state, test (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed
        ∂volume := by
      convert lintegral_joint_retainedFixedBottom_test
        schedule hpath presentations epsilon htest using 1; congr!
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
        ∫⁻ state, test (chart fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)
        ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun fixed : FixedBottomPhase d M => ∫⁻ state, test (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed)
        chart (measurePreserving_fixedBottomChart atom presentations fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro state
      change Q (chart.symm (chart fixed), state) = Q (fixed, state)
      rw [chart.symm_apply_apply]

end Bottom

section Top

variable (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations atom).topEdgeAtSlot 0)

include fixed_shape in
/-- The unique original fixed label is a genuine top end. -/
theorem fixedEnd_isTopEnd (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) :
    M.IsTopEnd edge := by
  have form := (M.mem_fixedEndEdges edge).mp fixed
  have endMember := (M.mem_endEdges edge).mpr (Or.inr (Or.inl form))
  have same := (fixed_shape edge).mp fixed
  rw [same] at endMember ⊢
  exact (M.isTopEnd_iff _).mpr
    ⟨endMember, Or.inr ⟨(presentations atom).topPortAtSlot 0,
      (M.mem_portsOfEdge _ _).mpr rfl,
      ((M.mem_topPortsAt atom _).mp
        ((presentations atom).topPortAtSlot_mem 0)).2⟩⟩

private def fixedTopEdgeEquiv : FixedTopEdge M ≃ Definition73FixedEdge M where
  toFun edge := ⟨edge.val.val, edge.property⟩
  invFun edge := ⟨⟨edge.val,
    fixedEnd_isTopEnd atom presentations fixed_shape edge.val edge.property⟩,
    edge.property⟩
  left_inv edge := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv edge := by
    apply Subtype.ext
    rfl

/-- The ALL-fixed tuple is read at the same literal retained-top labels. -/
def fixedTopChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d M ≃ᵐ FixedTopPhase d M :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedTopEdgeEquiv atom presentations fixed_shape)).symm

/-- This chart changes subtype proofs only, not a phase or an edge label. -/
theorem fixedTopChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d M) (edge : FixedTopEdge M) :
    fixedTopChart atom presentations fixed_shape d fixed edge =
      fixed ⟨edge.val.val, edge.property⟩ := rfl

/-- Native ALL-fixed and retained-top volumes agree with scalar one. -/
theorem measurePreserving_fixedTopChart (d : ℕ) :
    MeasurePreserving (fixedTopChart atom presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
      (volume : Measure (FixedTopPhase d M)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedTopEdgeEquiv atom presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge M => PhasePoint d)
        (fixedTopEdgeEquiv atom presentations fixed_shape))

/-- The SAME arbitrary ALL-fixed/raw-state test under the actual original
joint law, with its actual retained-top source and native outer volume. -/
theorem lintegral_joint_allFixed_retainedTop_test
    {d : ℕ} (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73RestrictFixedPhase d M state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
        ∫⁻ state, Q (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon
            (fixedTopChart atom presentations fixed_shape d fixed)
        ∂volume := by
  let chart := fixedTopChart atom presentations fixed_shape d
  let test : FixedTopPhase d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    fun pair => Q (chart.symm pair.1, pair.2)
  have htest : Measurable test :=
    hQ.comp ((chart.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have reader (state : Definition73AllEdgeRealAssociatedVariables d M) :
      chart.symm (fixedTopReader state) = definition73RestrictFixedPhase d M state.1 := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = ∫⁻ state, test (fixedTopReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr
      intro state
      change Q (definition73RestrictFixedPhase d M state.1, state) =
        Q (chart.symm (fixedTopReader state), state)
      rw [reader state]
    _ = ∫⁻ fixed : FixedTopPhase d M,
        ∫⁻ state, test (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
        ∂volume :=
      lintegral_joint_retainedFixedTop_test schedule hpath presentations hd he htest
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
        ∫⁻ state, test (chart fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)
        ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun fixed : FixedTopPhase d M => ∫⁻ state, test (fixed, state)
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed)
        chart (measurePreserving_fixedTopChart atom presentations fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro state
      change Q (chart.symm (chart fixed), state) = Q (fixed, state)
      rw [chart.symm_apply_apply]

end Top

end

end Boltzmann.Molecule.ActualSingleFixedNativeChart
