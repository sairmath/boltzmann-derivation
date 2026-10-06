module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525PaperRootCarrier
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardMap
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Recombination

/-!
# Paper-root faithfulness boundary for equation (5.26)

This file restricts the unconditional physical forward map to the created
classes whose intrinsic root-label set is the paper's fixed set `[s]`.  On
that support, external rerooting loses no root-marker information.  Forward
injectivity is therefore equivalent to the single remaining raw obligation:
physical equivalences of the retained and discarded complete-component
restrictions must recombine to an equivalence of the full created targets.

The broad-carrier counterexample excluded by this support diagnoses only the
omitted equation-(5.18) root condition.  The recombination criterion below is
still not inhabited, so this file does not assert injectivity or the paper's
final bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Restricted forward map and exact reroot stability -/

/-- The unconditional equation-(5.26) forward map restricted to the
paper-root created subcarrier. -/
def definition510Equation526PhysicalPaperRootForwardMap
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation525PhysicalPaperRootCreatedClass
        N ell s parameters s_le_N →
      Definition510Equation526PhysicalPairClass N ell s parameters :=
  fun createdClass ↦
    definition510Equation526PhysicalForwardMap two_le_Lambda createdClass.1

/-- The paper-root condition makes the externally rerooted retained
coordinate lossless: the raw retained restriction already has intrinsic
root-label set `[s]`. -/
theorem
    definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (paperRoots : Definition510Equation525PhysicalSourceHasPaperRoots
      split.source) :
    split.Definition510Equation526RetainedRerootStable := by
  have targetRoots :
      split.source.2.2.1.labels.rootLabelSet
          split.source.2.2.1.data.layers = Finset.Icc 1 s :=
    split.trace.target_rootLabelSet_eq_base.trans paperRoots
  unfold
    Definition510Equation525526PhysicalSplitBoundary.Definition510Equation526RetainedRerootStable
  unfold
    Definition510RetainedDiscardedRestrictionRealization.Definition510Equation526RetainedRerootStable
  apply Finset.ext
  intro label
  constructor
  · intro hlabel
    let root : Definition510Root s := ⟨label, hlabel⟩
    let targetLine := split.trace.targetExternalRootLine s_le_N root
    have targetLineRetained : targetLine ∈
        split.trace.targetRetainedLines s_le_N :=
      Definition510RetainedDiscardedRestrictionRealization.targetExternalRootLine_mem_targetRetainedLines
        (trace := split.trace) root
    let restrictedLine : ComponentRestrictionLine split.source.2.2.1.data
        split.source.2.2.1.wellFormed.lineEndWellFormed
        (split.trace.targetRetainedComponents s_le_N) :=
      ⟨targetLine,
        (Definition510RetainedDiscardedRestrictionRealization.mem_retainedRestrictionLineCarrier_iff
          (trace := split.trace) targetLine).mpr targetLineRetained⟩
    have targetLabel : split.source.2.2.1.labels targetLine = label :=
      split.trace.targetExternalRootLine_label s_le_N root
    have targetLineRoot :
        split.source.2.2.1.data.layers.IsRootLine targetLine := by
      have hmem : label ∈
          split.source.2.2.1.labels.rootLabelSet
            split.source.2.2.1.data.layers := by
        rw [targetRoots]
        exact hlabel
      rcases (split.source.2.2.1.labels.mem_rootLabelSet
          split.source.2.2.1.data.layers label).mp hmem with
        ⟨otherLine, hotherRoot, hotherLabel⟩
      have hline : otherLine = targetLine :=
        split.source.2.2.1.labels.injective
          (hotherLabel.trans targetLabel.symm)
      simpa [hline] using hotherRoot
    apply (split.realization.retained.labels.mem_rootLabelSet
      split.realization.retained.data.layers label).mpr
    refine
      ⟨split.realization.retainedRestriction.lineEquiv restrictedLine,
        ?_, ?_⟩
    · exact
        (split.realization.retainedIsRootLine_iff_target restrictedLine).mpr
          targetLineRoot
    · exact
        (split.realization.retainedLabel_map restrictedLine).trans targetLabel
  · intro hlabel
    rcases (split.realization.retained.labels.mem_rootLabelSet
        split.realization.retained.data.layers label).mp hlabel with
      ⟨retainedLine, hretainedRoot, hretainedLabel⟩
    let restrictedLine :=
      split.realization.retainedRestriction.lineEquiv.symm retainedLine
    have targetLineRoot : split.source.2.2.1.data.layers.IsRootLine
        restrictedLine.1 := by
      apply (split.realization.retainedIsRootLine_iff_target
        restrictedLine).mp
      simpa [restrictedLine] using hretainedRoot
    have targetLabel : split.source.2.2.1.labels restrictedLine.1 = label := by
      have hmap := split.realization.retainedLabel_map restrictedLine
      have hmapped :
          split.realization.retainedRestriction.lineEquiv restrictedLine =
            retainedLine :=
        split.realization.retainedRestriction.lineEquiv.apply_symm_apply
          retainedLine
      rw [hmapped] at hmap
      exact hmap.symm.trans hretainedLabel
    have hmem : label ∈
        split.source.2.2.1.labels.rootLabelSet
          split.source.2.2.1.data.layers :=
      (split.source.2.2.1.labels.mem_rootLabelSet
        split.source.2.2.1.data.layers label).mpr
          ⟨restrictedLine.1, targetLineRoot, targetLabel⟩
    rw [targetRoots] at hmem
    exact hmem

/-! ## Support-relative recombination -/

/-- Raw complete-component recombination restricted to split endpoints on
the paper-root support. -/
def Definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    Definition510Equation525PhysicalSourceHasPaperRoots first.source →
    Definition510Equation525PhysicalSourceHasPaperRoots second.source →
    PhysicalLabeledMoleculeEquivalent
        first.realization.retained second.realization.retained →
      PhysicalLabeledMoleculeEquivalent
          first.realization.discarded second.realization.discarded →
        PhysicalLabeledMoleculeEquivalent
          (definition510Equation525PhysicalForget first.source).1
          (definition510Equation525PhysicalForget second.source).1

/-- A split's created class lies on paper-root support exactly when its
source base has the paper root set. -/
private theorem
    definition510Equation526PhysicalSplit_createdClassHasPaperRoots_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots
        (definition510Equation526PhysicalSplitCreatedProjection split) ↔
      Definition510Equation525PhysicalSourceHasPaperRoots split.source := by
  change Definition57RootLabelsAreInitialSegment s split.source.2.2.1 ↔
    Definition57RootLabelsAreInitialSegment s
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase split.source.1))
  unfold Definition57RootLabelsAreInitialSegment
  rw [split.trace.target_rootLabelSet_eq_base]

/-- Restricted forward injectivity is exactly quotient pair faithfulness on
paper-root split endpoints. -/
private theorem
    definition510Equation526PhysicalPaperRootForwardMap_injective_iff_pairFaithful
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda) ↔
      ∀ first second : Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
        Definition510Equation525PhysicalSourceHasPaperRoots first.source →
        Definition510Equation525PhysicalSourceHasPaperRoots second.source →
        definition510Equation526PhysicalSplitPairProjection first =
            definition510Equation526PhysicalSplitPairProjection second →
          definition510Equation526PhysicalSplitCreatedProjection first =
            definition510Equation526PhysicalSplitCreatedProjection second := by
  constructor
  · intro hinjective first second firstRoots secondRoots hpair
    let firstCreated :
        Definition510Equation525PhysicalPaperRootCreatedClass
          N ell s parameters s_le_N :=
      ⟨definition510Equation526PhysicalSplitCreatedProjection first,
        (definition510Equation526PhysicalSplit_createdClassHasPaperRoots_iff
          first).mpr firstRoots⟩
    let secondCreated :
        Definition510Equation525PhysicalPaperRootCreatedClass
          N ell s parameters s_le_N :=
      ⟨definition510Equation526PhysicalSplitCreatedProjection second,
        (definition510Equation526PhysicalSplit_createdClassHasPaperRoots_iff
          second).mpr secondRoots⟩
    have hsubtype : firstCreated = secondCreated := by
      apply hinjective
      change definition510Equation526PhysicalForwardMap two_le_Lambda
          (definition510Equation526PhysicalSplitCreatedProjection first) =
        definition510Equation526PhysicalForwardMap two_le_Lambda
          (definition510Equation526PhysicalSplitCreatedProjection second)
      rw [definition510Equation526PhysicalForwardMap_createdProjection,
        definition510Equation526PhysicalForwardMap_createdProjection]
      exact hpair
    exact congrArg Subtype.val hsubtype
  · intro faithful firstCreated secondCreated hforward
    let firstSplit := definition510Equation526PhysicalSelectedSplit
      two_le_Lambda firstCreated.1
    let secondSplit := definition510Equation526PhysicalSelectedSplit
      two_le_Lambda secondCreated.1
    have firstRoots :
        Definition510Equation525PhysicalSourceHasPaperRoots
          firstSplit.source :=
      (definition510Equation526PhysicalSplit_createdClassHasPaperRoots_iff
        firstSplit).mp (by
          rw [definition510Equation526PhysicalSelectedSplit_createdProjection]
          exact firstCreated.2)
    have secondRoots :
        Definition510Equation525PhysicalSourceHasPaperRoots
          secondSplit.source :=
      (definition510Equation526PhysicalSplit_createdClassHasPaperRoots_iff
        secondSplit).mp (by
          rw [definition510Equation526PhysicalSelectedSplit_createdProjection]
          exact secondCreated.2)
    apply Subtype.ext
    calc
      firstCreated.1 =
          definition510Equation526PhysicalSplitCreatedProjection firstSplit :=
        (definition510Equation526PhysicalSelectedSplit_createdProjection
          two_le_Lambda firstCreated.1).symm
      _ = definition510Equation526PhysicalSplitCreatedProjection secondSplit := by
        apply faithful firstSplit secondSplit firstRoots secondRoots
        exact hforward
      _ = secondCreated.1 :=
        definition510Equation526PhysicalSelectedSplit_createdProjection
          two_le_Lambda secondCreated.1

/-- On paper-root endpoints, raw restriction recombination is exactly
quotient pair faithfulness. -/
private theorem
    definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion_iff_pairFaithful
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion
        N ell s parameters s_le_N ↔
      ∀ first second : Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
        Definition510Equation525PhysicalSourceHasPaperRoots first.source →
        Definition510Equation525PhysicalSourceHasPaperRoots second.source →
        definition510Equation526PhysicalSplitPairProjection first =
            definition510Equation526PhysicalSplitPairProjection second →
          definition510Equation526PhysicalSplitCreatedProjection first =
            definition510Equation526PhysicalSplitCreatedProjection second := by
  constructor
  · intro recombine first second firstRoots secondRoots pairEq
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mpr
    apply recombine first second firstRoots secondRoots
    · exact
        definition510Equation526PhysicalRawRetainedEquivalent_of_pairEquivalent
          first second
          (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots
            first firstRoots)
          (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots
            second secondRoots)
          ((definition510Equation526PhysicalPairClass_eq_iff
            first.physicalEquation526Pair
            second.physicalEquation526Pair).mp pairEq)
    · exact
        ((definition510Equation526PhysicalPairClass_eq_iff
          first.physicalEquation526Pair
          second.physicalEquation526Pair).mp pairEq).2
  · intro pairFaithful first second firstRoots secondRoots
      retainedEquivalent discardedEquivalent
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mp
    apply pairFaithful first second firstRoots secondRoots
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        first.physicalEquation526Pair
        second.physicalEquation526Pair).mpr
    constructor
    · rcases retainedEquivalent with ⟨retainedIso⟩
      exact ⟨
        (first.retainedPhysicalIsoPhysicalEquation526PairRetained
          (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots
            first firstRoots)).symm |>.trans
          (retainedIso.trans
            (second.retainedPhysicalIsoPhysicalEquation526PairRetained
              (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots
                second secondRoots)))⟩
    · exact discardedEquivalent

/-! ## Exact paper-root faithfulness boundary -/

/-- On the paper-root created carrier, forward injectivity is equivalent to
support-relative raw retained/discarded restriction recombination.  This is
an exact reduction; it does not inhabit the recombination criterion. -/
theorem
    definition510Equation526PhysicalPaperRootForwardMap_injective_iff_restrictionRecombination
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda) ↔
      Definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion
        N ell s parameters s_le_N := by
  rw [
    definition510Equation526PhysicalPaperRootForwardMap_injective_iff_pairFaithful]
  exact
    definition510Equation526PhysicalPaperRootRestrictionRecombinationCriterion_iff_pairFaithful.symm

end

end Boltzmann.HardSphere
