module

public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators
public import Boltzmann.Molecule.GoverningSoundness

/-!
# Support-restricted partial-to-molecule operator bridge

Lemma 5.6 supplies a componentwise equality between the Definition-5.1
partial flow and the Definition-3.17 molecule-prescribed flow only when the
initial configuration realizes the displayed truncated molecule.  This file
passes that pointwise statement faithfully to the fiber-sum operator level.

The operator lemmas are first stated relative to an explicitly supplied
componentwise prescription predicate.  This generic layer does not identify
an arbitrary predicate with Definition 3.17.  The exact specialization is
the family `definition56Definition317ComponentPrescriptionPredicates`, whose
entries are literally `definition317MoleculePrescriptionPredicate` for the
supplied oracle-bearing prescription contexts.
For conclusions that claim semantic agreement with the paper's
history-local reduction, the stronger family
`definition56Definition317ExtensionInvariantComponentPrescriptionPredicates`
also requires the available extension-invariance certificate.

The prescribed component flow is first extended to the full configuration
carrier by leaving every complementary particle coordinate fixed.  The two
extended point maps are proved equal on the exact support of
`1_M^{Lambda,Gamma}`.  Consequently their fiber-sum operators agree on every
density supported there.  Specializing the density to multiplication by the
exact truncated molecule indicator gives the localized operator equality

`S_{p(M)}^{Lambda,Gamma}(t) o 1_M^{Lambda,Gamma}
  = S_M(t) o 1_M^{Lambda,Gamma}`.

All signed fiber-sum convergence premises remain explicit.  In particular,
the final linear-operator theorem assumes universal summability of both
displayed full-configuration flow maps.  No equality of the two bare flow
maps or bare transport operators is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Exact Definition-3.17 component prescriptions -/

/-- A Definition-3.17 prescription context for every explicitly indexed
component.  Each context contains the paper's dimension, positivity,
C-molecule, well-formedness, and unique-prefix-reduction-oracle data for the
corresponding standalone component molecule. -/
abbrev Definition56Definition317ComponentContexts
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (tau : ℝ≥0) :=
  (index : Definition55ComponentLabel k) →
    CMoleculePrescriptionContext d (family.component index).data epsilon tau

/-- The exact componentwise prescription family obtained by instantiating
every entry with Definition 3.17's oracle-based governing predicate. -/
def definition56Definition317ComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {tau : ℝ≥0}
    (contexts : Definition56Definition317ComponentContexts
      (d := d) (epsilon := epsilon) family tau) :
    Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family :=
  fun index ↦ definition317MoleculePrescriptionPredicate (contexts index)

/-- The strongest currently formalized Definition-3.17 component
specialization.  Besides the literal oracle-based governing predicate, every
entry requires the selected reduction view to be invariant under all
admissible global trajectory extensions.  Construction of these witnesses
is deliberately not asserted here. -/
def
    definition56Definition317ExtensionInvariantComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {tau : ℝ≥0}
    (contexts : Definition56Definition317ComponentContexts
      (d := d) (epsilon := epsilon) family tau) :
    Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family :=
  fun index ↦
    definition317ExtensionInvariantMoleculePrescriptionPredicate
      (contexts index)

/-! ## The molecule-prescribed flow on the common ambient carrier -/

/-- Extend one molecule-prescribed component flow to the full configuration
carrier by leaving the complementary particle coordinates fixed. -/
def definition56ExtendedMoleculePrescribedComponentFlowMap
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Fin k) (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  fun z0 ↦
    definition51MergeConfiguration
      (family.componentAtFin index).particleSet
      (definition56MoleculePrescribedComponentFlowAtFin
        prescribed index time
        (definition51RestrictConfiguration
          (family.componentAtFin index).particleSet z0))
      (definition51RestrictComplementConfiguration
        (family.componentAtFin index).particleSet z0)

/-- One-based equation-(5.28) wrapper for the same ambient prescribed flow.
The conversion to the zero-based implementation index is exactly the
existing component-label equivalence. -/
abbrev definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Definition55ComponentLabel k) (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition56ExtendedMoleculePrescribedComponentFlowMap prescribed
    (definition46ParticleLabelEquivFin k index) time

/-- The molecule-prescribed component transport as a real linear fiber-sum
operator on the common full-configuration carrier.  Its universal
summability hypothesis is data, not a dynamical conclusion. -/
def definition56MoleculePrescribedComponentTransportOperator
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Fin k) (time : ℝ≥0)
    (summable : Definition55FlowUniversallySummable
      (definition56ExtendedMoleculePrescribedComponentFlowMap
        prescribed index time)) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition56ExtendedMoleculePrescribedComponentFlowMap
      prescribed index time) summable

/-- One-based equation-(5.28) wrapper for the molecule-prescribed component
transport operator. -/
abbrev
    definition56MoleculePrescribedComponentTransportOperatorAtComponentLabel
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Definition55ComponentLabel k) (time : ℝ≥0)
    (summable : Definition55FlowUniversallySummable
      (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
        prescribed index time)) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition56MoleculePrescribedComponentTransportOperator prescribed
    (definition46ParticleLabelEquivFin k index) time summable

/-! ## Exact support and point-map agreement -/

/-- Multiplication by the exact Definition-5.3 indicator gives a density
supported on the corresponding truncated molecule event. -/
theorem definition53TruncatedMoleculeIndicator_mul_supported
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (f : Definition55Density d N) :
    Definition55SupportedOn (definition55MoleculeSupportSet truncated M)
      (fun z0 ↦ definition53TruncatedMoleculeIndicator truncated M z0 *
        f z0) := by
  intro z0 hnotMem
  have hnotEvent :
      ¬ Definition53TruncatedMoleculeEvent truncated M z0 := hnotMem
  change definition53TruncatedMoleculeIndicator truncated M z0 * f z0 = 0
  rw [(definition53TruncatedMoleculeIndicator_eq_zero_iff
    truncated M z0).2 hnotEvent, zero_mul]

/-- The Lemma-5.6 component bridge identifies the two extended point maps
on the exact truncated molecule event, at every printed time in `[0,tau]`.
The complementary coordinates agree definitionally. -/
theorem definition56ExtendedPartialFlowMap_eq_moleculePrescribed_on_event
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (index : Fin k) (z0 : Definition51FullConfiguration d N)
    (hevent : Definition53TruncatedMoleculeEvent truncated
      (family.componentAtFin index) z0)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau) :
    definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.componentAtFin index).particleSet time z0 =
      definition56ExtendedMoleculePrescribedComponentFlowMap
        prescribed index time z0 := by
  unfold definition51ExtendedPartialFlowMap
    definition56ExtendedMoleculePrescribedComponentFlowMap
  rw [bridge index z0 hevent time htime]

/-- One-based component-label form of the support-restricted point-map
agreement used by equation (5.28). -/
theorem
    definition56ExtendedPartialFlowMap_eq_moleculePrescribed_on_event_atComponentLabel
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (index : Definition55ComponentLabel k)
    (z0 : Definition51FullConfiguration d N)
    (hevent : Definition53TruncatedMoleculeEvent truncated
      (family.component index) z0)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau) :
    definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.component index).particleSet time z0 =
      definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
        prescribed index time z0 := by
  have hcomponent : family.componentAtFin
      (definition46ParticleLabelEquivFin k index) =
        family.component index := by
    unfold Definition55IndexedComponentFamily.componentAtFin
    rw [(definition46ParticleLabelEquivFin k).symm_apply_apply]
  have heventAtFin : Definition53TruncatedMoleculeEvent truncated
      (family.componentAtFin
        (definition46ParticleLabelEquivFin k index)) z0 := by
    simpa only [hcomponent] using hevent
  simpa only [hcomponent] using
    definition56ExtendedPartialFlowMap_eq_moleculePrescribed_on_event
      bridge (definition46ParticleLabelEquivFin k index) z0 heventAtFin
        time htime

/-! ## Fiber-sum and linear-operator consequences -/

/-- The two component transports agree on any explicitly supported density.
Both signed fiber-sum convergence premises are retained in the statement. -/
theorem definition56PartialToMoleculeFlowOperator_eq_on_supportedDensity
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (index : Fin k) (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (f : Definition55Density d N)
    (supported : Definition55SupportedOn
      (definition55MoleculeSupportSet truncated
        (family.componentAtFin index)) f)
    (partialSummable : Definition55FlowFiberSummable
      (definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.componentAtFin index).particleSet time) f)
    (prescribedSummable : Definition55FlowFiberSummable
      (definition56ExtendedMoleculePrescribedComponentFlowMap
        prescribed index time) f) :
    definition55FlowOperator
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (family.componentAtFin index).particleSet time)
        f partialSummable =
      definition55FlowOperator
        (definition56ExtendedMoleculePrescribedComponentFlowMap
          prescribed index time)
        f prescribedSummable := by
  apply definition55FlowOperator_eq_of_agrees_on_support
    (definition55MoleculeSupportSet truncated
      (family.componentAtFin index))
  · intro z0 hevent
    exact definition56ExtendedPartialFlowMap_eq_moleculePrescribed_on_event
      bridge index z0 hevent time htime
  · exact supported

/-- Faithful per-component operator form of the Lemma-5.6 bridge.

The Definition-5.1 extended partial-flow operator and the
molecule-prescribed transport operator become equal only after composition
on the right with multiplication by the exact Definition-5.3 truncated
molecule indicator.  Universal summability of both bare flow maps is an
explicit analytic premise needed to form the two displayed linear maps; the
theorem does not conclude equality of those bare maps. -/
theorem definition56PartialToMoleculeLocalizedOperator_eq
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (index : Fin k) (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (partialSummable : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.componentAtFin index).particleSet time))
    (prescribedSummable : Definition55FlowUniversallySummable
      (definition56ExtendedMoleculePrescribedComponentFlowMap
        prescribed index time)) :
    (definition55FlowLinearOperator
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (family.componentAtFin index).particleSet time)
        partialSummable).comp
        (definition57MultiplicationOperator
          (definition53TruncatedMoleculeIndicator truncated
            (family.componentAtFin index))) =
      (definition56MoleculePrescribedComponentTransportOperator
        prescribed index time prescribedSummable).comp
        (definition57MultiplicationOperator
          (definition53TruncatedMoleculeIndicator truncated
            (family.componentAtFin index))) := by
  apply LinearMap.ext
  intro f
  exact definition56PartialToMoleculeFlowOperator_eq_on_supportedDensity
    bridge index time htime
    (fun z0 ↦ definition53TruncatedMoleculeIndicator truncated
      (family.componentAtFin index) z0 * f z0)
    (definition53TruncatedMoleculeIndicator_mul_supported
      truncated (family.componentAtFin index) f)
    (partialSummable _)
    (prescribedSummable _)

/-- One-based component-label form of the localized operator equality.
This is the indexing convention of the retained and discarded component
lists in equation (5.28). -/
theorem definition56PartialToMoleculeLocalizedOperator_eq_atComponentLabel
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (index : Definition55ComponentLabel k)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (partialSummable : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.component index).particleSet time))
    (prescribedSummable : Definition55FlowUniversallySummable
      (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
        prescribed index time)) :
    (definition55FlowLinearOperator
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (family.component index).particleSet time)
        partialSummable).comp
        (definition57MultiplicationOperator
          (definition53TruncatedMoleculeIndicator truncated
            (family.component index))) =
      (definition56MoleculePrescribedComponentTransportOperatorAtComponentLabel
        prescribed index time prescribedSummable).comp
      (definition57MultiplicationOperator
          (definition53TruncatedMoleculeIndicator truncated
            (family.component index))) := by
  have hcomponent : family.componentAtFin
      (definition46ParticleLabelEquivFin k index) =
        family.component index := by
    unfold Definition55IndexedComponentFamily.componentAtFin
    rw [(definition46ParticleLabelEquivFin k).symm_apply_apply]
  have partialSummableAtFin : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap truncated.partialDynamics
        (family.componentAtFin
          (definition46ParticleLabelEquivFin k index)).particleSet time) := by
    simpa only [hcomponent] using partialSummable
  simpa only [hcomponent] using
    definition56PartialToMoleculeLocalizedOperator_eq
      bridge (definition46ParticleLabelEquivFin k index) time htime
        partialSummableAtFin prescribedSummable

end

end Boltzmann.HardSphere
