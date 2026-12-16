module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Carrier
public import Boltzmann.HardSphere.RootedPenroseEquation526PairRealization

/-!
# Physical local split boundary from equation (5.25) to equation (5.26)

A raw physical source presentation for equation (5.25) remembers a bounded
no-initial-link base, a selected Penrose forest, and a target whose creation
is only propositionally witnessed.  Proposition-valued existence is enough
to define the created target carrier, but it cannot choose the chronological
schedule, certified creation trace, or retained/discarded restrictions needed
to construct the pair printed in equation (5.26).

This file therefore isolates the exact additional data in
`Definition510Equation525526PhysicalSplitBoundary`.  From one such boundary
it constructs the faithful physical pair representative and its quotient
class.  The construction proves:

* exact regular/error classification of the rerooted retained molecule;
* the retained label bound and the exact discarded-label complement;
* the one-layer C-molecule and exact cluster bounds of the discarded part;
* absence of initial links in both restrictions.

The last point is derived, not assumed: the physical base has no initial
links, a certified creation trace preserves their number, and restriction to
complete components cannot create them.  No unconditional realization,
choice-independent map from created classes, injectivity, surjectivity, or
bijection is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Explicit local boundary data -/

/-- Exact data needed to split one raw physical equation-(5.25) source into
the pair printed in equation (5.26).

The source's subtype predicate stores only proposition-valued creation
realizability.  The schedule and trace below are therefore supplied again as
explicit data, with the trace ending at the source's literal created target.
The retained/discarded realization remains explicit in this low-level
interface.  The later canonical-restriction modules construct this field
without an additional existence hypothesis for every supplied trace.  The
condition `2 <= Lambda` is the exact numerical premise used by the Penrose
classification theorem. -/
structure Definition510Equation525526PhysicalSplitBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) where
  source : Definition510Equation525PhysicalSourceRepresentative
    N ell s parameters s_le_N
  two_le_Lambda : 2 ≤ parameters.Lambda
  schedule : Definition510OverlapSchedule
    (definition510Equation525PhysicalUnderlyingBase source.1)
    source.2.1.1
  trace : Definition510CreationTrace
    (definition510Equation525PhysicalUnderlyingBase source.1)
    source.2.1.1 schedule source.2.2.1
  realization : Definition510RetainedDiscardedRestrictionRealization
    source.2.1 trace

namespace Definition510Equation525526PhysicalSplitBoundary

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-- The exact old component-bound certificate carried by the physical base.
This is the premise consumed by the existing local classification and
discarded-cluster theorems. -/
theorem base_allComponentsBounded
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition55AllComponentsBounded
      (Lambda := parameters.Lambda) (Gamma := parameters.Gamma)
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) :=
  boundary.source.1.allComponentsBounded

/-- The literal created target selected by the boundary is exactly the
target obtained by forgetting the equation-(5.25) source presentation. -/
@[simp]
theorem physicalForget_val
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    (definition510Equation525PhysicalForget boundary.source).1 =
      boundary.source.2.2.1 :=
  rfl

/-- The certified creation trace transports the physical base's absence of
initial links to the literal created target. -/
theorem target_linkCount_eq_zero
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.source.2.2.1.data.incidence.linkCount = 0 :=
  boundary.trace.target_linkCount_eq_zero
    (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
      boundary.source.1)

/-- Restricting the no-link created target to retained complete components,
and then changing only its root markers, leaves no initial links. -/
theorem retainedWithExternalRoots_linkCount_eq_zero
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.realization.retainedWithExternalRoots.data.incidence.linkCount =
      0 := by
  change boundary.realization.retained.data.incidence.linkCount = 0
  exact boundary.realization.retainedRestriction
    |>.target_linkCount_eq_zero_of_source boundary.target_linkCount_eq_zero

/-- Restricting the no-link created target to discarded complete components
leaves no initial links. -/
theorem discarded_linkCount_eq_zero
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.realization.discarded.data.incidence.linkCount = 0 :=
  boundary.realization.discardedRestriction
    |>.target_linkCount_eq_zero_of_source boundary.target_linkCount_eq_zero

/-- The retained restriction belongs to the untagged physical exact
regular/error union.  The exact Definition-5.7 classification comes from the
certified Penrose construction; the physical conjunct is supplied by the
restriction theorem above. -/
theorem retainedWithExternalRoots_physicalExactRepresentativeClassification
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition57PhysicalExactIsFRepresentative parameters ell s
        boundary.realization.retainedWithExternalRoots ∨
      Definition57PhysicalExactIsFErrorRepresentative parameters ell s
        boundary.realization.retainedWithExternalRoots := by
  rcases boundary.realization
      |>.retainedWithExternalRoots_exactRepresentativeClassification
        boundary.two_le_Lambda boundary.base_allComponentsBounded with
    regular | error
  · exact Or.inl
      ⟨regular, boundary.retainedWithExternalRoots_linkCount_eq_zero⟩
  · exact Or.inr
      ⟨error, boundary.retainedWithExternalRoots_linkCount_eq_zero⟩

/-! ## The physical equation-(5.26) output -/

/-- The faithful raw physical equation-(5.26) pair produced by one explicit
local split boundary. -/
def physicalEquation526Pair
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairRepresentative
      N ell s parameters where
  retained := ⟨boundary.realization.retainedWithExternalRoots,
    boundary.retainedWithExternalRoots_physicalExactRepresentativeClassification⟩
  retainedLabels_subset :=
    boundary.realization.retainedWithExternalRoots_labelSet_subset_full
  discarded := boundary.realization.discarded
  discarded_singleLayer := boundary.realization.discarded_isSingleLayerAt
  discarded_isCMolecule := boundary.realization.discarded_isCMolecule
  discarded_bounded :=
    boundary.realization.discarded_exactEveryClusterWithinBounds
      boundary.base_allComponentsBounded
  discardedLabels_eq := by
    change boundary.realization.discarded.labels.labelSet =
      Finset.Icc 1 N \
        boundary.realization.retained.labels.labelSet
    exact boundary.realization
      |>.discardedLabelSet_eq_full_sdiff_retainedLabelSet
  discarded_linkCount_eq_zero := boundary.discarded_linkCount_eq_zero

@[simp]
theorem physicalEquation526Pair_retained
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.physicalEquation526Pair.retained.1 =
      boundary.realization.retainedWithExternalRoots :=
  rfl

@[simp]
theorem physicalEquation526Pair_discarded
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.physicalEquation526Pair.discarded =
      boundary.realization.discarded :=
  rfl

/-- Forgetting the physical certificates recovers exactly the pre-existing
local equation-(5.26) pair constructed from the same trace and restriction
realization. -/
theorem physicalEquation526Pair_toLiteralPairIndex_eq
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.physicalEquation526Pair.toLiteralPairIndex =
      boundary.realization.equation526Pair
        boundary.two_le_Lambda boundary.base_allComponentsBounded := by
  rfl

/-- The quotient class determined by one explicit physical split boundary.
This is a map from boundary data, not from created quotient classes: no
choice-independence theorem for different schedules or restrictions is used
or claimed. -/
def physicalEquation526PairClass
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairClass N ell s parameters :=
  definition510Equation526PhysicalPairClass
    boundary.physicalEquation526Pair

@[simp]
theorem physicalEquation526PairClass_eq_mk
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.physicalEquation526PairClass =
      Quotient.mk _ boundary.physicalEquation526Pair :=
  rfl

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
