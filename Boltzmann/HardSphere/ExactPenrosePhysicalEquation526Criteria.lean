module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction

/-!
# Exact reconstruction and fiber criteria for physical equation (5.26)

The physical equation-(5.26) split span has a created-class projection and
a printed-pair-class projection.  The global bijection boundary requires
coverage of both projections and equality of their fibers.  This file
expresses the pair-coverage and fiber obligations directly on raw physical
molecules and proves that they are exactly the corresponding quotient-level
conditions.

The canonical pair-reconstruction criterion asks every raw printed pair to
be physically equivalent to the canonical retained/discarded restriction of
some explicit physical source, overlap schedule, and certified creation
trace.  This is exactly surjectivity of the pair projection.  The proof uses
fixed-trace restriction-choice independence only to replace an arbitrary
split witness by the existing canonical restriction witness.

The raw split-naturality criterion says that physically equivalent created
targets produce physically equivalent printed pairs.  The raw recombination
faithfulness criterion states the converse.  They are respectively exactly
the forward and reverse implications in the quotient fiber equality.

No criterion is inhabited here.  In particular, this file constructs no
inverse Penrose gluing, no creation trace for an arbitrary printed pair, and
no recombination isomorphism from independently presented retained and
discarded molecules.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Canonical raw reconstruction and pair-projection coverage -/

/-- Exact raw reconstruction obligation for the printed physical pair in
equation (5.26).

For every raw pair, the witness supplies all data that are absent from the
printed pair carrier: a bounded physical base, a selected forest, a literal
created target, the numerical capacity premise, a chronological schedule,
and a certified creation trace.  The retained and discarded standalone
molecules are then the existing canonical complete-component restrictions.
Only physical equivalence to the requested pair is required, since finite
carrier names are presentation data.

This criterion does not assert that such witnesses exist. -/
def Definition510Equation526PhysicalCanonicalPairReconstructionCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters,
    ∃ source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N,
      ∃ two_le_Lambda : 2 ≤ parameters.Lambda,
        ∃ schedule : Definition510OverlapSchedule
            (definition510Equation525PhysicalUnderlyingBase source.1)
            source.2.1.1,
          ∃ trace : Definition510CreationTrace
              (definition510Equation525PhysicalUnderlyingBase source.1)
              source.2.1.1 schedule source.2.2.1,
            Definition510Equation526PhysicalPairEquivalent
              (definition510Equation526PhysicalCanonicalSplitBoundary
                source two_le_Lambda schedule trace
              ).physicalEquation526Pair
              pair

/-- Canonical raw reconstruction of every printed pair is exactly
surjectivity of the physical split pair projection.

The reverse implication does not create any missing gluing data.  It opens a
surjectivity witness already containing an arbitrary split boundary and uses
the proved fixed-trace restriction-choice independence theorem to replace
its standalone restrictions by the canonical restrictions for the same
source, schedule, and trace. -/
theorem
    definition510Equation526PhysicalCanonicalPairReconstructionCriterion_iff_pairProjection_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalCanonicalPairReconstructionCriterion
        N ell s parameters s_le_N ↔
      Function.Surjective
        (definition510Equation526PhysicalSplitPairProjection
          (N := N) (ell := ell) (s := s)
          (parameters := parameters) (s_le_N := s_le_N)) := by
  constructor
  · intro reconstruction pairClass
    refine Quotient.inductionOn pairClass ?_
    intro pair
    rcases reconstruction pair with
      ⟨source, two_le_Lambda, schedule, trace, equivalent⟩
    let split := definition510Equation526PhysicalCanonicalSplitBoundary
      source two_le_Lambda schedule trace
    refine ⟨split, ?_⟩
    change definition510Equation526PhysicalPairClass
        split.physicalEquation526Pair =
      definition510Equation526PhysicalPairClass pair
    exact
      (definition510Equation526PhysicalPairClass_eq_iff
        split.physicalEquation526Pair pair).mpr equivalent
  · intro surjective pair
    rcases surjective
        (definition510Equation526PhysicalPairClass pair) with
      ⟨split, hsplit⟩
    let canonical :=
      definition510Equation526PhysicalCanonicalSplitBoundary
        split.source split.two_le_Lambda split.schedule split.trace
    refine ⟨split.source, split.two_le_Lambda, split.schedule,
      split.trace, ?_⟩
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        canonical.physicalEquation526Pair pair).mp
    change canonical.physicalEquation526PairClass =
      definition510Equation526PhysicalPairClass pair
    calc
      canonical.physicalEquation526PairClass =
          split.physicalEquation526PairClass := by
        exact definition510Equation526PhysicalPairClass_eq_of_commonTrace
          split.source split.two_le_Lambda split.schedule split.trace
          canonical.realization split.realization
      _ = definition510Equation526PhysicalPairClass pair := hsplit

/-! ## Raw naturality and quotient choice independence -/

/-- Raw split naturality for equation (5.26): a physical isomorphism class
of created targets determines at most one physical printed-pair class.

Schedules, traces, bases, forests, and standalone restriction carriers may
all differ between the two boundaries.  Consequently this is strictly
stronger than the already proved independence of restriction carrier names
for one fixed trace.  No inhabitant is asserted. -/
def Definition510Equation526PhysicalRawSplitNaturalityCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first.source).1
        (definition510Equation525PhysicalForget second.source).1 →
      Definition510Equation526PhysicalPairEquivalent
        first.physicalEquation526Pair second.physicalEquation526Pair

/-- Raw split naturality is exactly the quotient-level
`choice_independent` clause of the existing physical bijection boundary. -/
theorem
    definition510Equation526PhysicalRawSplitNaturalityCriterion_iff_choice_independent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalRawSplitNaturalityCriterion
        N ell s parameters s_le_N ↔
      ∀ first second : Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
        definition510Equation526PhysicalSplitCreatedProjection first =
            definition510Equation526PhysicalSplitCreatedProjection second →
          definition510Equation526PhysicalSplitPairProjection first =
            definition510Equation526PhysicalSplitPairProjection second := by
  constructor
  · intro naturality first second hcreated
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        first.physicalEquation526Pair
        second.physicalEquation526Pair).mpr
    apply naturality first second
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mp
    exact hcreated
  · intro choice_independent first second htarget
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        first.physicalEquation526Pair
        second.physicalEquation526Pair).mp
    apply choice_independent first second
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mpr
    exact htarget

/-! ## Raw recombination and quotient pair faithfulness -/

/-- Raw recombination faithfulness for equation (5.26): physical
equivalence of both printed pieces determines the physical isomorphism class
of the full created target.

This is the precise raw obligation hidden by the reverse implication of the
split-span fiber equality.  It includes all compatibility required to
recombine independently presented retained and discarded molecules.  No
recombination construction or inhabitant is asserted. -/
def
    Definition510Equation526PhysicalRawPairRecombinationFaithfulnessCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    Definition510Equation526PhysicalPairEquivalent
        first.physicalEquation526Pair second.physicalEquation526Pair →
      PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first.source).1
        (definition510Equation525PhysicalForget second.source).1

/-- Raw pair recombination faithfulness is exactly the quotient-level
`pair_faithful` clause of the existing physical bijection boundary. -/
theorem
    definition510Equation526PhysicalRawPairRecombinationFaithfulnessCriterion_iff_pair_faithful
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalRawPairRecombinationFaithfulnessCriterion
        N ell s parameters s_le_N ↔
      ∀ first second : Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
        definition510Equation526PhysicalSplitPairProjection first =
            definition510Equation526PhysicalSplitPairProjection second →
          definition510Equation526PhysicalSplitCreatedProjection first =
            definition510Equation526PhysicalSplitCreatedProjection second := by
  constructor
  · intro faithfulness first second hpair
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mpr
    apply faithfulness first second
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        first.physicalEquation526Pair
        second.physicalEquation526Pair).mp
    exact hpair
  · intro pair_faithful first second hpair
    apply
      (definition510Equation525PhysicalCreatedClass_eq_iff
        (definition510Equation525PhysicalForget first.source)
        (definition510Equation525PhysicalForget second.source)).mp
    apply pair_faithful first second
    apply
      (definition510Equation526PhysicalPairClass_eq_iff
        first.physicalEquation526Pair
        second.physicalEquation526Pair).mpr
    exact hpair

end

end Boltzmann.HardSphere
