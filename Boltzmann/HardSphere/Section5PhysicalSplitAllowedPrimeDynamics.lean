module

public import Boltzmann.HardSphere.Section5PhysicalSplitRetainedBoundary
public import Boltzmann.HardSphere.Section5ComposedTrajectoryAEContext
public import Boltzmann.HardSphere.ReductionWitnessComparison

/-!
# Actual physical AL-prime factors and equation (5.29) from supplied dynamics

The original retained split geometry selects each actual raw-edge pair.
Genuine interaction-context existence defines its noninteraction factor
without a global context choice. Distinct reconstructed cluster line fibers
have disjoint particle sets, so the same original full-volume good set gives
the original Definition-5.3 factor on both complete molecule events.

The finite product is consumed by the original signed transport composition
with the same physical chart and complete complementary coordinates. Any
old global-builder version agrees pointwise, by genuine witness independence
and equality of the full input function. The AE assertion concerns factors
before transport; it does not construct an old global builder or identify
the post-transport paper operator from an ambient AE identity alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics MeasureTheory
open scoped BigOperators NNReal

noncomputable section

namespace Definition510Equation525526PhysicalSplitBoundary

private theorem rawExactClusterParticleSets_disjoint
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (first second : Definition57ExactCluster M.molecule)
    (hne : first ≠ second) :
    Disjoint (boundary.clusters.molecule first).particleSet
      (boundary.clusters.molecule second).particleSet := by
  classical
  have labels_injective : Function.Injective M.molecule.labels := by
    intro source target equal
    apply boundary.ambient.lineLabelEquiv.injective
    apply Subtype.ext
    apply Subtype.ext
    exact (boundary.ambient.label_eq source).trans
      (equal.trans (boundary.ambient.label_eq target).symm)
  apply Finset.disjoint_left.mpr
  intro label firstMember secondMember
  let firstLine := (boundary.clusters.molecule first).lineLabelEquiv.symm
    ⟨label, firstMember⟩
  let secondLine := (boundary.clusters.molecule second).lineLabelEquiv.symm
    ⟨label, secondMember⟩
  have firstLabel :
      (boundary.clusters.molecule first).particleLabel firstLine = label := by
    change ((boundary.clusters.molecule first).lineLabelEquiv firstLine).1 = label
    exact congrArg Subtype.val
      ((boundary.clusters.molecule first).lineLabelEquiv.apply_symm_apply
        ⟨label, firstMember⟩)
  have secondLabel :
      (boundary.clusters.molecule second).particleLabel secondLine = label := by
    change ((boundary.clusters.molecule second).lineLabelEquiv secondLine).1 = label
    exact congrArg Subtype.val
      ((boundary.clusters.molecule second).lineLabelEquiv.apply_symm_apply
        ⟨label, secondMember⟩)
  have sourceLabels :
      M.molecule.labels ((boundary.clusters.realizes first).lineEquiv firstLine).1 =
        M.molecule.labels ((boundary.clusters.realizes second).lineEquiv secondLine).1 := by
    calc
      M.molecule.labels ((boundary.clusters.realizes first).lineEquiv firstLine).1 =
          ((boundary.clusters.molecule first).particleLabel firstLine).1 :=
        ((boundary.clusters.realizes first).label_eq firstLine).symm
      _ = label.1 := congrArg Subtype.val firstLabel
      _ = ((boundary.clusters.molecule second).particleLabel secondLine).1 :=
        (congrArg Subtype.val secondLabel).symm
      _ = M.molecule.labels
          ((boundary.clusters.realizes second).lineEquiv secondLine).1 :=
        (boundary.clusters.realizes second).label_eq secondLine
  have sameLine := labels_injective sourceLabels
  apply hne
  exact ((boundary.clusters.realizes first).lineEquiv firstLine).2.symm.trans
    ((congrArg (definition57ExactClusterOfLine M.molecule) sameLine).trans
      ((boundary.clusters.realizes second).lineEquiv secondLine).2)

private theorem rawFixedContextFactor_eq_definition53
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    1 - penroseEventIndicator
        (∃ other : Definition57FixedInteractionContext truncated first second z0,
          Definition53EdgeInteraction other.toDefinition53InteractionContext
            firstEdge secondEdge) =
      definition53EdgeNoninteractionIndicator
        context.toDefinition53InteractionContext firstEdge secondEdge := by
  classical
  have events :
      (∃ other : Definition57FixedInteractionContext truncated first second z0,
        Definition53EdgeInteraction other.toDefinition53InteractionContext
          firstEdge secondEdge) ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge := by
    constructor
    · rintro ⟨other, interaction⟩
      exact (definition57FixedInteractionContext_edgeInteraction_iff
        other context firstEdge secondEdge).mp interaction
    · intro interaction
      exact ⟨context, interaction⟩
  rw [propext events]
  by_cases noninteraction : Definition53EdgeNoninteraction
      context.toDefinition53InteractionContext firstEdge secondEdge
  · simp [penroseEventIndicator, Definition53EdgeInteraction,
      definition53EdgeNoninteractionIndicator, noninteraction]
  · simp [penroseEventIndicator, Definition53EdgeInteraction,
      definition53EdgeNoninteractionIndicator, noninteraction]

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  (split : Definition510Equation525526PhysicalSplitBoundary
    N ell s parameters s_le_N)
  (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots)
  (small : (definition510RootedTruncatedPenroseData
    (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular))
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)

/-- The original retained pair's noninteraction factor, defined from genuine
context existence without an everywhere-defined context choice. -/
def retainedAllowedPrimeNoninteractionFactorOfDynamics
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  let pair := split.retainedAllowedPrimePair regular small boundary.clusters index
  1 - penroseEventIndicator
    (∃ context : Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule pair.first.1)
      (boundary.clusters.molecule pair.second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        pair.firstEdge pair.secondEdge)

/-- The complete finite product over the original physical split's AL-prime
carrier, evaluated at the same full initial configuration. -/
def retainedAllowedPrimeNoninteractionMultiplierOfDynamics
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  ∏ index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1,
    split.retainedAllowedPrimeNoninteractionFactorOfDynamics
      regular small boundary truncated index z0

/-- On one original full-volume good set, both complete molecule events
produce a genuine context identifying the actual raw noninteraction factor. -/
theorem ae_retainedAllowedPrimeNoninteractionFactorOfDynamics_eq_definition53 :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ index : Definition510AllowedPrimeIndex
        (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
        parameters.Lambda split.two_le_Lambda split.source.2.1,
      let pair := split.retainedAllowedPrimePair regular small boundary.clusters index
      Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule pair.first.1) z0 →
      Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule pair.second.1) z0 →
      ∃ context : Definition57FixedInteractionContext truncated
        (boundary.clusters.molecule pair.first.1)
        (boundary.clusters.molecule pair.second.1) z0,
        split.retainedAllowedPrimeNoninteractionFactorOfDynamics
            regular small boundary truncated index z0 =
          definition53EdgeNoninteractionIndicator
            context.toDefinition53InteractionContext
            pair.firstEdge pair.secondEdge := by
  filter_upwards [ae_definition57FixedInteractionContext_nonempty_allMolecules
    truncated] with z0 good
  intro index
  let pair := split.retainedAllowedPrimePair regular small boundary.clusters index
  change Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule pair.first.1) z0 →
    Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule pair.second.1) z0 →
    ∃ context : Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule pair.first.1)
      (boundary.clusters.molecule pair.second.1) z0,
      split.retainedAllowedPrimeNoninteractionFactorOfDynamics
          regular small boundary truncated index z0 =
        definition53EdgeNoninteractionIndicator
          context.toDefinition53InteractionContext
          pair.firstEdge pair.secondEdge
  intro firstEvent secondEvent
  obtain ⟨context⟩ := good ell
    (boundary.clusters.molecule pair.first.1)
    (boundary.clusters.molecule pair.second.1)
    (rawExactClusterParticleSets_disjoint boundary
      pair.first.1 pair.second.1 pair.clusters_ne)
    firstEvent secondEvent
  refine ⟨context, ?_⟩
  exact rawFixedContextFactor_eq_definition53
    context pair.firstEdge pair.secondEdge

section OldComparison

variable
  (associated : Definition57AssociatedTransportRealization d ell
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular) epsilon tau)
  (oldContext : ∀ (z0 : Definition51FullConfiguration d N)
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1),
    Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary.clusters index).first.1) z0 →
    Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary.clusters index).second.1) z0 →
    Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary.clusters index).first.1)
      (boundary.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary.clusters index).second.1) z0)

private theorem rawAllowedPrimeFactor_eq_old
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1)
    (z0 : Definition51FullConfiguration d N) :
    split.retainedAllowedPrimeNoninteractionFactorOfDynamics
        regular small boundary truncated index z0 =
      (split.retainedEquation529Boundary regular small boundary rule
        truncated associated oldContext).allowedPrimeNoninteractionFactor index z0 := by
  classical
  let pair := split.retainedAllowedPrimePair regular small boundary.clusters index
  change
    1 - penroseEventIndicator
      (∃ context : Definition57FixedInteractionContext truncated
        (boundary.clusters.molecule pair.first.1)
        (boundary.clusters.molecule pair.second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          pair.firstEdge pair.secondEdge) =
    if firstEvent : Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule pair.first.1) z0 then
      if secondEvent : Definition53TruncatedMoleculeEvent truncated
          (boundary.clusters.molecule pair.second.1) z0 then
        definition53EdgeNoninteractionIndicator
          (oldContext z0 index firstEvent secondEvent).toDefinition53InteractionContext
          pair.firstEdge pair.secondEdge
      else 1
    else 1
  by_cases firstEvent : Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule pair.first.1) z0
  · by_cases secondEvent : Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule pair.second.1) z0
    · rw [dite_eq_left firstEvent, dite_eq_left secondEvent]
      exact rawFixedContextFactor_eq_definition53
        (oldContext z0 index firstEvent secondEvent) pair.firstEdge pair.secondEdge
    · have absent : ¬ (∃ context : Definition57FixedInteractionContext truncated
          (boundary.clusters.molecule pair.first.1)
          (boundary.clusters.molecule pair.second.1) z0,
          Definition53EdgeInteraction context.toDefinition53InteractionContext
            pair.firstEdge pair.secondEdge) := by
        rintro ⟨context, _⟩
        exact secondEvent ⟨context.secondReduction⟩
      simp only [dite_eq_left firstEvent, dite_eq_right secondEvent,
        penroseEventIndicator, ite_eq_right absent, sub_zero]
  · have absent : ¬ (∃ context : Definition57FixedInteractionContext truncated
        (boundary.clusters.molecule pair.first.1)
        (boundary.clusters.molecule pair.second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          pair.firstEdge pair.secondEdge) := by
      rintro ⟨context, _⟩
      exact firstEvent ⟨context.firstReduction⟩
    simp only [dite_eq_right firstEvent, penroseEventIndicator, ite_eq_right absent, sub_zero]

private theorem rawAllowedPrimeMultiplier_eq_old
    (z0 : Definition51FullConfiguration d N) :
    split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
        regular small boundary truncated z0 =
      (split.retainedEquation529Boundary regular small boundary rule
        truncated associated oldContext).allowedPrimeNoninteractionMultiplier z0 := by
  rw [Definition510Equation529RetainedBoundary.allowedPrimeNoninteractionMultiplier_eq_product]
  unfold retainedAllowedPrimeNoninteractionMultiplierOfDynamics
  apply Finset.prod_congr rfl
  intro index _
  exact rawAllowedPrimeFactor_eq_old split regular small boundary truncated
    associated oldContext index z0

end OldComparison

/-- The signed equation-(5.29) composition using the produced AL-prime
multiplier, the original truncated indicator and the same associated transport. -/
def retainedEquation529OperatorOfDynamics
    (associated : Definition57AssociatedTransportRealization d ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular) epsilon tau) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  let chart := finiteLabelConfigurationEquiv
    (boundary.ambient.lineLabelEquiv.symm.trans Identity.equivFin)
  (-1 : ℝ) ^ split.source.2.1.1.card •
    (Definition510Equation529RetainedBoundary.liftPartialLinearOperator
      boundary.ambient.particleSet
      (definition57ConjugateLinearOperator chart.symm
        associated.transportOperator)).comp
      ((definition57MultiplicationOperator
        (definition57ExactTruncatedMoleculeIndicator truncated
          (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
            split regular) boundary)).comp
        (definition57MultiplicationOperator
          (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
            regular small boundary truncated)))

/-- Any original global context builder gives this same complete operator
pointwise. The independently defined producer does not require that builder. -/
theorem retainedEquation529OperatorOfDynamics_eq_retainedEquation529Boundary
    (associated : Definition57AssociatedTransportRealization d ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular) epsilon tau)
    (interactionContext : ∀ (z : Definition51FullConfiguration d N)
      (index : Definition510AllowedPrimeIndex
        (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
        parameters.Lambda split.two_le_Lambda split.source.2.1),
      Definition53TruncatedMoleculeEvent truncated
          (boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              boundary.clusters index).first.1) z →
      Definition53TruncatedMoleculeEvent truncated
          (boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              boundary.clusters index).second.1) z →
        Definition57FixedInteractionContext truncated
          (boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              boundary.clusters index).first.1)
          (boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              boundary.clusters index).second.1) z)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (z0 : Definition51FullConfiguration d N) :
    split.retainedEquation529OperatorOfDynamics
        regular small boundary truncated associated f z0 =
      (split.retainedEquation529Boundary
        regular small boundary rule truncated associated interactionContext).artificialPenroseOperator f z0 := by
  let old := split.retainedEquation529Boundary
    regular small boundary rule truncated associated interactionContext
  change split.retainedEquation529OperatorOfDynamics
      regular small boundary truncated associated f z0 =
    old.artificialPenroseOperator f z0
  rw [old.definition510Equation529AtRetainedBoundary]
  change (-1 : ℝ) ^ split.source.2.1.1.card *
      old.transportOnPhase
        (fun z => old.truncatedIndicator z *
          (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
            regular small boundary truncated z * f z)) z0 =
    (-1 : ℝ) ^ split.source.2.1.1.card *
      old.transportOnPhase
        (fun z => old.truncatedIndicator z *
          (old.allowedPrimeNoninteractionMultiplier z * f z)) z0
  have inputs :
      (fun z => old.truncatedIndicator z *
        (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
          regular small boundary truncated z * f z)) =
      (fun z => old.truncatedIndicator z *
        (old.allowedPrimeNoninteractionMultiplier z * f z)) := by
    funext z
    rw [rawAllowedPrimeMultiplier_eq_old split regular small boundary truncated
      associated interactionContext z]
  exact congrArg
    (fun input => (-1 : ℝ) ^ split.source.2.1.1.card *
      old.transportOnPhase input z0) inputs

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
