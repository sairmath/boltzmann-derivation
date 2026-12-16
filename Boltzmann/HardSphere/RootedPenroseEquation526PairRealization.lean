module

public import Boltzmann.HardSphere.ExactPenroseEquation525526

/-!
# Local equation-(5.26) pair realized by one certified Penrose trace

The global reindexing from a created molecule to the printed pair `(M,M')`
is an explicit bijection boundary in `ExactPenroseEquation525526`.  This file
proves the exact local statement available from one certified creation trace
and one supplied retained/discarded whole-component restriction.

The retained coordinate is the externally rerooted exact Definition-5.7
regular/error representative.  The discarded coordinate is the standalone
one-layer C-molecule with the inherited cluster bounds and the literal label
complement.  The construction does not assert that restriction realizations
exist canonically or that these local pairs assemble into the global
equation-(5.26) bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda Gamma : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- The literal equation-(5.26) pair produced by one supplied exact
retained/discarded restriction realization. -/
def equation526Pair
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    Definition510Equation526PairIndex N ell s ⟨Lambda, Gamma⟩ where
  retained := ⟨realization.retainedWithExternalRoots,
    realization.retainedWithExternalRoots_exactRepresentativeClassification
      two_le_Lambda hbounded⟩
  retainedLabels_subset :=
    realization.retainedWithExternalRoots_labelSet_subset_full
  discarded := realization.discarded
  discarded_singleLayer := realization.discarded_isSingleLayerAt
  discarded_isCMolecule := realization.discarded_isCMolecule
  discarded_bounded :=
    realization.discarded_exactEveryClusterWithinBounds hbounded
  discardedLabels_eq := by
    change realization.discarded.labels.labelSet =
      Finset.Icc 1 N \ realization.retained.labels.labelSet
    exact realization.discardedLabelSet_eq_full_sdiff_retainedLabelSet

@[simp]
theorem equation526Pair_retained
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    (realization.equation526Pair two_le_Lambda hbounded).retained.1 =
      realization.retainedWithExternalRoots :=
  rfl

@[simp]
theorem equation526Pair_discarded
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    (realization.equation526Pair two_le_Lambda hbounded).discarded =
      realization.discarded :=
  rfl

/-! ## Exact source index and split-relation witness -/

/-- The equation-(5.25) source index certified by the concrete bounded base,
selection forest, schedule, trace, and literal target.  Schedule and trace
remain proposition-valued inside the created-target coordinate. -/
def equation525SourceIndex
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (trace : Definition510CreationTrace base F.1 schedule target) :
    Definition510Equation525SourceIndex N ell s ⟨Lambda, Gamma⟩ s_le_N :=
  ⟨⟨base, hbounded⟩, F,
    ⟨target, ⟨schedule, ⟨trace⟩⟩⟩⟩

@[simp]
theorem equation525SourceIndex_target
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (trace : Definition510CreationTrace base F.1 schedule target) :
    (equation525SourceIndex hbounded trace).2.2.1 = target :=
  rfl

/-- One supplied trace and restriction realization satisfies the exact
equation-(5.26) split relation at the created molecule indexed by that source.
This is a local relation witness, not a construction of the global bijection. -/
theorem equation526Pair_splitRelation
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s ⟨Lambda, Gamma⟩ s_le_N) :
    Definition510Equation526SplitRelation equation525
      (equation525.equiv (equation525SourceIndex hbounded trace))
      (realization.equation526Pair two_le_Lambda hbounded) := by
  refine ⟨equation525SourceIndex hbounded trace, rfl,
    schedule, trace, realization, rfl, rfl⟩

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
