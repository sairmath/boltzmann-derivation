module

public import Boltzmann.Molecule.Section14BackwardWholeBottomTime
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Proposition 14.2: every literal fixed-top tuple

Split only the existing native complementary top volume into the selected
two free phases and all remaining complementary lines. The fixed-top tuple
is held pointwise throughout. Apply the proved whole backward bottom/time
identity inside this literal finite-product split. No new kernel or
conditional law is constructed and no AE-to-pointwise upgrade is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor
open FixedTopLiveLineSurface RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private abbrev PairRest (path : M.LinePathWellFormed) (first second : M.Line) :=
  {line : ComplementTopLine path // ¬ (line.1 = first ∨ line.1 = second)}

private def activeIndex (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges) :
    Fin 2 ≃ {line : ComplementTopLine path // line.1 = first ∨ line.1 = second} where
  toFun index := if index = 0 then ⟨⟨first, hfirst⟩, Or.inl rfl⟩
    else ⟨⟨second, hsecond⟩, Or.inr rfl⟩
  invFun line := if line.1.1 = first then 0 else 1
  left_inv := by intro index; fin_cases index <;> simp [distinct.symm]
  right_inv := by rintro ⟨⟨line, _⟩, rfl | rfl⟩ <;> simp [distinct.symm]

private def pairChart (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges) :
    ComplementTopPhase d path ≃ᵐ
      (PhasePoint d × PhasePoint d) × (PairRest path first second → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ComplementTopLine path => PhasePoint d)
    (fun line => line.1 = first ∨ line.1 = second)).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.piCongrLeft
        (fun _ : {line : ComplementTopLine path // line.1 = first ∨ line.1 = second} => PhasePoint d)
        (activeIndex path first second distinct hfirst hsecond)).symm.trans
          (MeasurableEquiv.finTwoArrow : (Fin 2 → PhasePoint d) ≃ᵐ PhasePoint d × PhasePoint d))
      (MeasurableEquiv.refl (PairRest path first second → PhasePoint d)))

private theorem pairChart_apply (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges)
    (other : ComplementTopPhase d path) :
    pairChart path first second distinct hfirst hsecond other =
      ((other ⟨first, hfirst⟩, other ⟨second, hsecond⟩), fun line => other line.1) := by
  change ((other (activeIndex path first second distinct hfirst hsecond 0).1,
    other (activeIndex path first second distinct hfirst hsecond 1).1), _) = _
  simp [activeIndex]

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem pairChart_volume (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges) :
    MeasurePreserving (pairChart (d := d) path first second distinct hfirst hsecond)
      (volume : Measure (ComplementTopPhase d path))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod
        (volume : Measure (PairRest path first second → PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure
      ({line : ComplementTopLine path // line.1 = first ∨ line.1 = second} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (PairRest path first second → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : ComplementTopLine path => PhasePoint d) (fun line => line.1 = first ∨ line.1 = second)
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : {line : ComplementTopLine path // line.1 = first ∨ line.1 = second} => PhasePoint d)
    (activeIndex path first second distinct hfirst hsecond)).symm _
  exact (((volume_preserving_finTwoArrow (PhasePoint d)).comp reindex).prod
    (MeasurePreserving.id (volume : Measure (PairRest path first second → PhasePoint d)))).comp split

private theorem free_read (path : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d path) (line : ComplementTopLine path) :
    (topSplit path).symm (fixed, other) line.1 = other line := by
  have readers := (topSplit (d := d) path).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at readers
  exact congrFun (congrArg Prod.snd readers) line

private theorem fixed_read (path : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d path) (line : FixedTopLine path) :
    (topSplit path).symm (fixed, other) line.1 = fixed ⟨path.lineEnds.topEndOf line.1, line.2⟩ := by
  have readers := (topSplit (d := d) path).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at readers
  have atLine := congrFun (congrArg Prod.fst readers) ⟨path.lineEnds.topEndOf line.1, line.2⟩
  simpa only [path.lineEnds.lineOfEdge_topEndOf] using atLine

private theorem assembled_top (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) (rest : PairRest path first second → PhasePoint d)
    (pair : PhasePoint d × PhasePoint d) :
    let chart := pairChart path first second distinct hfirst hsecond
    let spectators : Spectators d first second :=
      fun line => (topSplit path).symm (fixed, chart.symm ((0, 0), rest)) line.1
    (topSplit path).symm (fixed, chart.symm (pair, rest)) =
      topState first second distinct pair.2 spectators pair.1 := by
  dsimp only
  let chart := pairChart (d := d) path first second distinct hfirst hsecond
  have readers (values : PhasePoint d × PhasePoint d) :
      ((chart.symm (values, rest) ⟨first, hfirst⟩, chart.symm (values, rest) ⟨second, hsecond⟩),
        fun line : PairRest path first second => chart.symm (values, rest) line.1) =
      (values, rest) := by
    have equal := chart.apply_symm_apply (values, rest)
    rw [pairChart_apply] at equal
    exact equal
  funext line
  by_cases one : line = first
  · subst line
    rw [free_read path fixed _ ⟨first, hfirst⟩, topState_first]
    exact congrArg (fun output => output.1.1) (readers pair)
  · by_cases two : line = second
    · subst line
      rw [free_read path fixed _ ⟨second, hsecond⟩, topState_second]
      exact congrArg (fun output => output.1.2) (readers pair)
    · rw [topState_spectator first second distinct _ _ _ ⟨line, not_or_intro one two⟩]
      by_cases isFixed : (path.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges
      · rw [fixed_read path fixed _ ⟨line, isFixed⟩, fixed_read path fixed _ ⟨line, isFixed⟩]
      · rw [free_read path fixed _ ⟨line, isFixed⟩, free_read path fixed _ ⟨line, isFixed⟩]
        exact (congrFun (congrArg Prod.snd (readers pair))
          ⟨⟨line, isFixed⟩, not_or_intro one two⟩).trans
          (congrFun (congrArg Prod.snd (readers (0, 0)))
            ⟨⟨line, isFixed⟩, not_or_intro one two⟩).symm

private theorem integrate_free_pair (path : M.LinePathWellFormed) (first second : M.Line)
    (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) {F : Definition73LinePhaseConfiguration d M → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ other : ComplementTopPhase d path, F ((topSplit path).symm (fixed, other))) =
      ∫⁻ rest : PairRest path first second → PhasePoint d,
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          F (topState first second distinct pair.2
            (fun line => (topSplit path).symm
              (fixed, (pairChart path first second distinct hfirst hsecond).symm ((0, 0), rest)) line.1)
            pair.1) := by
  let chart := pairChart (d := d) path first second distinct hfirst hsecond
  let G := fun other : ComplementTopPhase d path => F ((topSplit path).symm (fixed, other))
  have hG : Measurable G := hF.comp
    ((topSplit path).symm.measurable.comp (measurable_const.prodMk measurable_id))
  letI : SigmaFinite (volume : Measure (PairRest path first second → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  calc
    _ = ∫⁻ point, G (chart.symm point)
        ∂(volume : Measure (PhasePoint d × PhasePoint d)).prod
          (volume : Measure (PairRest path first second → PhasePoint d)) :=
      (((pairChart_volume path first second distinct hfirst hsecond).symm chart).lintegral_comp hG).symm
    _ = ∫⁻ rest : PairRest path first second → PhasePoint d,
        ∫⁻ pair : PhasePoint d × PhasePoint d, G (chart.symm (pair, rest)) :=
      lintegral_prod_symm _ (hG.comp chart.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro rest
      apply lintegral_congr
      intro pair
      exact congrArg F (assembled_top path first second distinct hfirst hsecond fixed rest pair)

private theorem raw_fixed_split
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first second : M.Line) (distinct : first ≠ second)
    (hfirst : (path.lineEnds.topEndOf first).1 ∉ M.fixedEndEdges)
    (hsecond : (path.lineEnds.topEndOf second).1 ∉ M.fixedEndEdges)
    (fixed : FixedTopPhase d M)
    {Q : Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫⁻ rest : PairRest path first second → PhasePoint d,
        ∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ state,
          Q (definition73BottomEndPhaseRestriction state.1, state.2)
          ∂backwardRegularStateKernel schedule path presentations epsilon
            (topState first second distinct pair.2
              (fun line => (topSplit path).symm
                (fixed, (pairChart path first second distinct hfirst hsecond).symm
                  ((0, 0), rest)) line.1) pair.1) := by
  have hraw : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q (definition73BottomEndPhaseRestriction state.1, state.2)) :=
    hQ.comp ((measurable_definition73BottomEndPhaseRestriction.comp
      measurable_fst).prodMk measurable_snd)
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) schedule path presentations epsilon
  rw [lintegral_retainedFixedTopKernel schedule path presentations epsilon fixed hraw]
  exact integrate_free_pair path first second distinct hfirst hsecond fixed hraw.lintegral_kernel

/-- Equality of the existing retained kernels for EVERY literal fixed-top
input, on all original bottom/time tests. The selected two original top
ends are assumed free; no conditional equality or AE conclusion is assumed. -/
theorem section14_backward_fixed_top_bottom_time_twist
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (current : M.Atom)
    (last : (schedule.indexOf current).val + 1 = M.atomCount)
    (firstFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1).1 ∉ M.fixedEndEdges)
    (secondFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2).1 ∉ M.fixedEndEdges)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    {Q : Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫⁻ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂retainedFixedTopKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon fixed := by
  let index := schedule.indexOf current
  let owners := actualBottomOwnerPair schedule presentations index
  let distinct := actualBottomOwnerPair_distinct schedule path presentations index
  have first := raw_fixed_split schedule path presentations epsilon owners.1 owners.2
    distinct firstFree secondFree fixed hQ
  have second := raw_fixed_split (schedule.section14Twist current)
    (M.section14TwistAt_linePath path current)
    (fun atom => (presentations atom).section14Twist current) epsilon owners.1 owners.2
    distinct firstFree secondFree fixed (Q := Q) hQ
  refine first.trans ((lintegral_congr (fun rest => ?_)).trans second.symm)
  exact section14_backward_whole_bottom_time_twist schedule path presentations current last
    hd positiveEpsilon (fun line => (topSplit path).symm
      (fixed, (pairChart path owners.1 owners.2 distinct firstFree secondFree).symm
        ((0, 0), rest)) line.1) hQ

end

end Boltzmann.Molecule
