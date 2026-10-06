module

public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Molecule.Definition814TerminalFreeBackwardKernel

/-!
# The actual all-top-fixed source and its one-atom reverse law

Locked source: arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79, where the inner molecule has
two fixed top ends. This file isolates the original retained-top source
identity needed before any local evaluation or cutting equality.

Every literal original top end is assumed fixed. This proves that the
EXISTING retained-top kernel integrates over an empty complementary line
carrier, whose native volume is the unit Dirac. At arbitrary atom count
this is only a retained-TOP assertion: any additional fixed bottom labels
are not conditioned by this kernel. No orientation equivalence is assumed.

For one actual atom the already constructed backward recursion is its
actualReverseLiveKernel, mapped through the existing terminal raw chart
and the literal zero-history seed. All original coordinates and the signed
clock are retained, including the distinct genuine C and O reverse laws.
No replacement source, contact/support assumption, epsilon normalization,
weak-contact AE transfer, or native cutting equality is claimed. Dimension
and real epsilon are arbitrary. No empty spectator is silently removed:
the all-top-fixed hypothesis itself excludes empty top ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedTopSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalFreeBackwardKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Read the supplied fixed value at each original line's literal top end. -/
def originalTopFromFixed (hpath : M.LinePathWellFormed)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (fixed : FixedTopPhase d M) : Definition73LinePhaseConfiguration d M :=
  fun line => fixed ⟨hpath.lineEnds.topEndOf line,
    allTopFixed (hpath.lineEnds.topEndOf line)⟩

/-- Collapse only the native complementary-top volume. This holds at
EVERY supplied fixed-top tuple and does not normalize the backward law. -/
theorem retainedFixedTopKernel_eq_backwardRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      backwardRegularStateKernel schedule hpath presentations epsilon
        (originalTopFromFixed hpath allTopFixed fixed) := by
  letI : Fintype (ComplementTopLine hpath) := inferInstance
  letI : IsEmpty (ComplementTopLine hpath) := ⟨fun line =>
    line.2 (allTopFixed (hpath.lineEnds.topEndOf line.1))⟩
  let other : ComplementTopPhase d hpath := fun line => isEmptyElim line
  have volumeOther : (volume : Measure (ComplementTopPhase d hpath)) =
      Measure.dirac other := Measure.volume_pi_eq_dirac other
  have splitTop : topSplit hpath (originalTopFromFixed hpath allTopFixed fixed) =
      (fixed, other) := by
    rw [topSplit_apply]
    apply Prod.ext
    · funext edge
      change fixed ⟨hpath.lineEnds.topEndOf (M.lineOfEdge edge.1.1),
        allTopFixed _⟩ = fixed edge
      apply congrArg fixed
      apply Subtype.ext
      exact hpath.lineEnds.topEndOf_lineOfEdge edge.1
    · exact Subsingleton.elim _ _
  have assembled : (topSplit hpath).symm (fixed, other) =
      originalTopFromFixed hpath allTopFixed fixed := by
    rw [← splitTop]
    exact (topSplit hpath).symm_apply_apply _
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_retainedFixedTopKernel schedule hpath presentations epsilon fixed hQ,
    volumeOther, lintegral_dirac, assembled]

/-- The original one-atom retained-top source is the actual local reverse
law followed by its existing complete original-edge/time decoder. -/
theorem retainedFixedTopKernel_eq_local_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    let top := originalTopFromFixed hpath allTopFixed fixed
    retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      (actualReverseLiveKernel schedule hpath presentations
        (⟨0, by omega⟩ : Fin M.atomCount) epsilon top).map
        (fun step => terminalRawChart schedule hpath presentations
          (⟨0, by omega⟩ : Fin M.atomCount) one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hpath step.2,
              (actualTopOutputPair schedule presentations
                (⟨0, by omega⟩ : Fin M.atomCount) top, step.1)))) := by
  dsimp only
  rw [retainedFixedTopKernel_eq_backwardRegularStateKernel
    schedule hpath presentations allTopFixed epsilon fixed]
  exact (singletonBackwardRegularState_map_explicit
    schedule hpath presentations one epsilon
    (originalTopFromFixed hpath allTopFixed fixed)).symm

/-- SAME arbitrary measurable nonnegative original raw-state observable.
Neither the original top parameters nor the signed local time are erased. -/
theorem lintegral_retainedFixedTopKernel_eq_local
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let top := originalTopFromFixed hpath allTopFixed fixed
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ step, Q (terminalRawChart schedule hpath presentations
        (⟨0, by omega⟩ : Fin M.atomCount) one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath step.2,
            (actualTopOutputPair schedule presentations
              (⟨0, by omega⟩ : Fin M.atomCount) top, step.1))))
        ∂actualReverseLiveKernel schedule hpath presentations
          (⟨0, by omega⟩ : Fin M.atomCount) epsilon top := by
  let top := originalTopFromFixed hpath allTopFixed fixed
  have decoderMeasurable : Measurable
      (fun step : ℝ × Definition73LinePhaseConfiguration d M =>
        terminalRawChart schedule hpath presentations
          (⟨0, by omega⟩ : Fin M.atomCount) one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hpath step.2,
              (actualTopOutputPair schedule presentations
                (⟨0, by omega⟩ : Fin M.atomCount) top, step.1)))) :=
    (terminalRawChart schedule hpath presentations
      (⟨0, by omega⟩ : Fin M.atomCount) one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
        (((measurable_backwardZeroHistory (d := d) hpath).comp measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst)))
  rw [retainedFixedTopKernel_eq_local_map
    schedule hpath presentations one allTopFixed epsilon fixed]
  exact lintegral_map hQ decoderMeasurable

end

end Boltzmann.Molecule.ActualTwoFixedTopSource
