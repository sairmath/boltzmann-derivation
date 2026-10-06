module

public import Boltzmann.HardSphere.RootedPenroseMolecule
public import Boltzmann.Molecule.ComponentRestriction

/-!
# A Definition-5.3 realization of equation (5.27)

Equation (5.27) splits the noninteraction product over `AL(F)` into the
residual product over `AL'(F)` and the product internal to the discarded
C-molecule.  `RootedPenroseMolecule.definition510Equation527` proves the
finite-product identity for an arbitrary commutative-ring-valued event.

This file supplies a source-facing interaction event.  An explicit boundary
chooses the standalone C-molecule representing every exact component of the
base C-molecule through a complete singleton-component restriction, and
supplies the Definition-5.3 interaction context whenever both component
events hold.  The restriction equivalence, rather than a free edge map,
determines the precise target edge.  Off that support the interaction event
is totalized by `False`, so its complementary noninteraction factor is the
neutral value `1`.

The component-extraction predicate remains an explicit parameter.  Thus the
results below do not claim that the still-unconstructed carrier extraction
from the base molecule exists unconditionally.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact component and source-edge boundary -/

/-- The index of the standalone component containing a source edge. -/
def definition510Equation527ComponentIndexOfEdge
    {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {base : Definition55FullOneLayerCMolecule N ell}
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (edge : base.1.data.incidence.Edge) : Definition55ComponentLabel k :=
  components.componentEquiv.symm
    (base.1.data.incidence.moleculeComponentOfEdge edge)

/-- The chosen standalone C-molecule containing a source edge. -/
abbrev definition510Equation527ComponentMoleculeOfEdge
    {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {base : Definition55FullOneLayerCMolecule N ell}
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (edge : base.1.data.incidence.Edge) : Definition53OneLayerCMolecule N ell :=
  components.component
    (definition510Equation527ComponentIndexOfEdge components edge)

/-- A certified physical realization of every possible-overlap factor used
in equation (5.27).

`componentRestriction` is a full `ComponentRestrictionRealization` for the
singleton containing one exact base component.  Consequently its edge map
preserves the complete incidence structure, edge forms, line fibers, layers,
and endpoints.  `componentLineLabel` adds compatibility with the physical
particle labels, which are not fields of bare `MoleculeData`.

`interactionContext` is conditional on the two truncated component events,
exactly as required by Definition 5.3; it is not an unconditional existence
assertion for a reduction. -/
structure Definition510Equation527InteractionBoundary
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (IsComponent : Definition55ComponentRealizationPredicate N ell)
    (base : Definition55FullOneLayerCMolecule N ell) where
  components : Definition55IndexedComponentFamily (k := k) IsComponent base
  componentRestriction : ∀ index,
    ComponentRestrictionRealization base.1.data
      (components.component index).data
      {components.componentEquiv index}
  componentLineLabel : ∀ index
      (line : ComponentRestrictionLine base.1.data
        (componentRestriction index).sourceWellFormed.lineEndWellFormed
        {components.componentEquiv index}),
    (components.component index).particleLabel
        ((componentRestriction index).lineEquiv line) =
      base.1.particleLabel line.1
  interactionContext : ∀
      (z0 : Definition51FullConfiguration d N)
      (overlap : Definition510PossibleOverlap base),
    Definition53TruncatedMoleculeEvent truncated
        (definition510Equation527ComponentMoleculeOfEdge components
          overlap.firstEdge) z0 →
      Definition53TruncatedMoleculeEvent truncated
        (definition510Equation527ComponentMoleculeOfEdge components
          overlap.secondEdge) z0 →
        Definition57FixedInteractionContext truncated
          (definition510Equation527ComponentMoleculeOfEdge components
            overlap.firstEdge)
          (definition510Equation527ComponentMoleculeOfEdge components
            overlap.secondEdge) z0

namespace Definition510Equation527InteractionBoundary

variable {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {base : Definition55FullOneLayerCMolecule N ell}

/-- The complete singleton-component restriction selected by a source edge. -/
abbrev componentRestrictionOfEdge
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :=
  boundary.componentRestriction
    (definition510Equation527ComponentIndexOfEdge boundary.components edge)

/-- A source edge packaged in the exact singleton-component carrier selected
by its complete edge-incidence component. -/
def restrictedSourceEdge
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    ComponentRestrictionEdge base.1.data
      {boundary.components.componentEquiv
        (definition510Equation527ComponentIndexOfEdge
          boundary.components edge)} := by
  refine ⟨edge, ?_⟩
  rw [base.1.data.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  simp [definition510Equation527ComponentIndexOfEdge]

/-- The source edge belongs to the exact singleton component selected for
it.  This is derived from its quotient owner, not stored in the boundary. -/
theorem sourceEdge_mem_component
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    edge ∈ base.1.data.edgesInMoleculeComponents
      {boundary.components.componentEquiv
        (definition510Equation527ComponentIndexOfEdge
          boundary.components edge)} :=
  (boundary.restrictedSourceEdge edge).2

/-- The precise target edge corresponding to a base edge under the complete
singleton-component restriction.  In particular, this is not an arbitrary
edge on the same particle line. -/
def realizedEdge
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    (definition510Equation527ComponentMoleculeOfEdge boundary.components
      edge).data.incidence.Edge :=
  (boundary.componentRestrictionOfEdge edge).edgeEquiv
    (boundary.restrictedSourceEdge edge)

/-- The realized target edge is definitionally the exact edge-equivalence
image of the retained source edge. -/
theorem realizedEdge_eq_edgeEquiv
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    boundary.realizedEdge edge =
      (boundary.componentRestrictionOfEdge edge).edgeEquiv
        (boundary.restrictedSourceEdge edge) :=
  rfl

/-- The realized target edge has exactly the source edge form. -/
theorem realizedEdge_edgeForm
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    (definition510Equation527ComponentMoleculeOfEdge boundary.components
        edge).data.incidence.edgeForm (boundary.realizedEdge edge) =
      base.1.data.incidence.edgeForm edge := by
  exact (boundary.componentRestrictionOfEdge edge).edgeForm_map
    (boundary.restrictedSourceEdge edge)

/-- Physical particle labels commute with exact source-edge transport. -/
theorem realizedEdge_lineLabel
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (edge : base.1.data.incidence.Edge) :
    (definition510Equation527ComponentMoleculeOfEdge boundary.components
        edge).particleLabel
        ((definition510Equation527ComponentMoleculeOfEdge boundary.components
          edge).data.incidence.lineOfEdge (boundary.realizedEdge edge)) =
      base.1.particleLabel (base.1.data.incidence.lineOfEdge edge) := by
  rw [realizedEdge,
    (boundary.componentRestrictionOfEdge edge).lineOfEdge_map]
  exact boundary.componentLineLabel _ _

/-- The two source edges of a possible overlap select different members of
the exact component family. -/
theorem componentIndices_ne
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base) :
    definition510Equation527ComponentIndexOfEdge boundary.components
        overlap.firstEdge ≠
      definition510Equation527ComponentIndexOfEdge boundary.components
        overlap.secondEdge := by
  intro heq
  apply overlap.endpoint_components_ne
  have hcomponents := congrArg boundary.components.componentEquiv heq
  simpa [definition510Equation527ComponentIndexOfEdge] using hcomponents

/-- Hence the two standalone component particle sets used by Definition 5.3
are disjoint. -/
theorem componentParticleSets_disjoint
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base) :
    Disjoint
      (definition510Equation527ComponentMoleculeOfEdge boundary.components
        overlap.firstEdge).particleSet
      (definition510Equation527ComponentMoleculeOfEdge boundary.components
        overlap.secondEdge).particleSet :=
  boundary.components.particleSets_disjoint _ _
    (boundary.componentIndices_ne overlap)

/-! ## Totalized Definition-5.3 factors -/

/-- The first component event needed to interpret one possible-overlap
factor. -/
def firstComponentEvent
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Definition53TruncatedMoleculeEvent truncated
    (definition510Equation527ComponentMoleculeOfEdge boundary.components
      overlap.firstEdge) z0

/-- The second component event needed to interpret one possible-overlap
factor. -/
def secondComponentEvent
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Definition53TruncatedMoleculeEvent truncated
    (definition510Equation527ComponentMoleculeOfEdge boundary.components
      overlap.secondEdge) z0

/-- The literal Definition-5.3 interaction event on simultaneous component
support, totalized by `False` off that support. -/
def interactionEvent
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) : Prop := by
  classical
  exact if hfirst : boundary.firstComponentEvent overlap z0 then
    if hsecond : boundary.secondComponentEvent overlap z0 then
      Definition53EdgeInteraction
        ((boundary.interactionContext z0 overlap hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (boundary.realizedEdge overlap.firstEdge)
        (boundary.realizedEdge overlap.secondEdge)
    else False
  else False

/-- The zero-one interaction indicator appearing as `1_{A_o}` in the
Penrose expansion. -/
def interactionIndicator
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  penroseEventIndicator (boundary.interactionEvent overlap z0)

/-- Definition 5.3's noninteraction factor on simultaneous component
support, totalized by the neutral product factor `1` off support. -/
def noninteractionFactor
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if hfirst : boundary.firstComponentEvent overlap z0 then
    if hsecond : boundary.secondComponentEvent overlap z0 then
      definition53EdgeNoninteractionIndicator
        ((boundary.interactionContext z0 overlap hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (boundary.realizedEdge overlap.firstEdge)
        (boundary.realizedEdge overlap.secondEdge)
    else 1
  else 1

/-- On simultaneous component support the total factor is literally the
Definition-5.3 noninteraction indicator for the two realized source edges. -/
theorem noninteractionFactor_eq_definition53
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N)
    (hfirst : boundary.firstComponentEvent overlap z0)
    (hsecond : boundary.secondComponentEvent overlap z0) :
    boundary.noninteractionFactor overlap z0 =
      definition53EdgeNoninteractionIndicator
        ((boundary.interactionContext z0 overlap hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (boundary.realizedEdge overlap.firstEdge)
        (boundary.realizedEdge overlap.secondEdge) := by
  classical
  simp [noninteractionFactor, hfirst, hsecond]

/-- The complement of the totalized interaction indicator is exactly the
totalized Definition-5.3 noninteraction factor. -/
theorem one_sub_interactionIndicator_eq_noninteractionFactor
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlap : Definition510PossibleOverlap base)
    (z0 : Definition51FullConfiguration d N) :
    1 - boundary.interactionIndicator overlap z0 =
      boundary.noninteractionFactor overlap z0 := by
  classical
  by_cases hfirst : boundary.firstComponentEvent overlap z0
  · by_cases hsecond : boundary.secondComponentEvent overlap z0
    · let context :=
        (boundary.interactionContext z0 overlap hfirst hsecond)
          |>.toDefinition53InteractionContext
      by_cases hnon : Definition53EdgeNoninteraction context
          (boundary.realizedEdge overlap.firstEdge)
          (boundary.realizedEdge overlap.secondEdge)
      · simp [interactionIndicator, interactionEvent, noninteractionFactor,
          hfirst, hsecond, penroseEventIndicator,
          Definition53EdgeInteraction,
          definition53EdgeNoninteractionIndicator, context, hnon]
      · simp [interactionIndicator, interactionEvent, noninteractionFactor,
          hfirst, hsecond, penroseEventIndicator,
          Definition53EdgeInteraction,
          definition53EdgeNoninteractionIndicator, context, hnon]
    · simp [interactionIndicator, interactionEvent, noninteractionFactor,
        hfirst, hsecond, penroseEventIndicator]
  · simp [interactionIndicator, interactionEvent, noninteractionFactor,
      hfirst, penroseEventIndicator]

/-- On simultaneous component support, a product over any finite set of
possible overlaps is literally the corresponding product of Definition-5.3
noninteraction indicators. -/
theorem noninteractionProduct_eq_definition53_product
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (overlaps : Finset (Definition510PossibleOverlap base))
    (z0 : Definition51FullConfiguration d N)
    (hsupport : ∀ overlap ∈ overlaps,
      boundary.firstComponentEvent overlap z0 ∧
        boundary.secondComponentEvent overlap z0) :
    (∏ index : {overlap : Definition510PossibleOverlap base //
        overlap ∈ overlaps},
      boundary.noninteractionFactor index.1 z0) =
      ∏ index : {overlap : Definition510PossibleOverlap base //
          overlap ∈ overlaps},
        definition53EdgeNoninteractionIndicator
          ((boundary.interactionContext z0 index.1
              (hsupport index.1 index.2).1
              (hsupport index.1 index.2).2)
            |>.toDefinition53InteractionContext)
          (boundary.realizedEdge index.1.firstEdge)
          (boundary.realizedEdge index.1.secondEdge) := by
  apply Finset.prod_congr rfl
  intro index _
  exact boundary.noninteractionFactor_eq_definition53 index.1 z0
    (hsupport index.1 index.2).1 (hsupport index.1 index.2).2

/-! ## The three products in equation (5.27) -/

/-- The full `AL(F)` noninteraction multiplier on the ambient phase carrier. -/
def allowedNoninteractionMultiplier
    {s : ℕ} {s_le_N : s ≤ N}
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (LambdaPenrose : ℕ) (two_le_LambdaPenrose : 2 ≤ LambdaPenrose)
    (F : Definition510SelectionForest base s_le_N LambdaPenrose) :
    Definition57Function (Definition51FullConfiguration d N) :=
  fun z0 ↦ ∏ overlap ∈ definition510PenroseAllowedSet base s_le_N
      LambdaPenrose two_le_LambdaPenrose F,
    boundary.noninteractionFactor overlap z0

/-- The residual `AL'(F)` noninteraction multiplier. -/
def allowedPrimeNoninteractionMultiplier
    {s : ℕ} {s_le_N : s ≤ N}
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (LambdaPenrose : ℕ) (two_le_LambdaPenrose : 2 ≤ LambdaPenrose)
    (F : Definition510SelectionForest base s_le_N LambdaPenrose) :
    Definition57Function (Definition51FullConfiguration d N) :=
  fun z0 ↦ ∏ overlap ∈ definition510PenroseAllowedPrime base s_le_N
      LambdaPenrose two_le_LambdaPenrose F,
    boundary.noninteractionFactor overlap z0

/-- The noninteraction multiplier over possible overlaps internal to the
discarded C-molecule. -/
def discardedInternalNoninteractionMultiplier
    {s : ℕ} {s_le_N : s ≤ N}
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (LambdaPenrose : ℕ)
    (F : Definition510SelectionForest base s_le_N LambdaPenrose) :
    Definition57Function (Definition51FullConfiguration d N) :=
  fun z0 ↦ ∏ overlap ∈ definition510DiscardedInternalOverlapSet
      base s_le_N LambdaPenrose F,
    boundary.noninteractionFactor overlap z0

/-- Pointwise physical form of equation (5.27).  Every factor is the
Definition-5.3 noninteraction indicator on simultaneous component support. -/
theorem definition510Equation527_noninteractionMultipliers
    {s : ℕ} {s_le_N : s ≤ N}
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (LambdaPenrose : ℕ) (two_le_LambdaPenrose : 2 ≤ LambdaPenrose)
    (F : Definition510SelectionForest base s_le_N LambdaPenrose)
    (z0 : Definition51FullConfiguration d N) :
    boundary.allowedNoninteractionMultiplier
        LambdaPenrose two_le_LambdaPenrose F z0 =
      boundary.allowedPrimeNoninteractionMultiplier
          LambdaPenrose two_le_LambdaPenrose F z0 *
        boundary.discardedInternalNoninteractionMultiplier
          LambdaPenrose F z0 := by
  simpa [allowedNoninteractionMultiplier,
    allowedPrimeNoninteractionMultiplier,
    discardedInternalNoninteractionMultiplier,
    boundary.one_sub_interactionIndicator_eq_noninteractionFactor] using
    definition510Equation527 base s_le_N LambdaPenrose
      two_le_LambdaPenrose F
      (fun overlap ↦ boundary.interactionIndicator overlap z0)

/-- Operator form of equation (5.27).  Since all three operators are
multiplication operators, the printed product order is represented by
composition with the discarded-internal multiplier acting first. -/
theorem definition510Equation527_noninteractionMultiplicationOperators
    {s : ℕ} {s_le_N : s ≤ N}
    (boundary : Definition510Equation527InteractionBoundary (k := k)
      truncated IsComponent base)
    (LambdaPenrose : ℕ) (two_le_LambdaPenrose : 2 ≤ LambdaPenrose)
    (F : Definition510SelectionForest base s_le_N LambdaPenrose) :
    definition57MultiplicationOperator
        (boundary.allowedNoninteractionMultiplier
          LambdaPenrose two_le_LambdaPenrose F) =
      (definition57MultiplicationOperator
          (boundary.allowedPrimeNoninteractionMultiplier
            LambdaPenrose two_le_LambdaPenrose F)).comp
        (definition57MultiplicationOperator
          (boundary.discardedInternalNoninteractionMultiplier
            LambdaPenrose F)) := by
  apply LinearMap.ext
  intro f
  funext z0
  change boundary.allowedNoninteractionMultiplier
      LambdaPenrose two_le_LambdaPenrose F z0 * f z0 =
    boundary.allowedPrimeNoninteractionMultiplier
        LambdaPenrose two_le_LambdaPenrose F z0 *
      (boundary.discardedInternalNoninteractionMultiplier
        LambdaPenrose F z0 * f z0)
  rw [boundary.definition510Equation527_noninteractionMultipliers
    LambdaPenrose two_le_LambdaPenrose F z0]
  ring

end Definition510Equation527InteractionBoundary

end

end Boltzmann.HardSphere
