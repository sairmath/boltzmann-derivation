module

public import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
public import Boltzmann.HardSphere.InteractionIndicatorsSwapMolecule

/-!
# Local governing-value equivariance for equation (5.10)

The global rule-equivariance premise quantifies over arbitrary subset
carriers, arbitrary equivalences, arbitrary admissible histories, and every
distinct particle pair.  The canonical equation-(5.10) chain reads the rule
only through Definition 5.3(3b), at an edge pre-collision time, and through
four concrete coordinate changes: an induced ambient permutation and its
inverse transport, an identity-on-physical-label isomorphism cast, and slot
reversal.

The subset-indexed Definition 4.3 truncation contexts contain independently
selected reduction oracles.  Their semantic-soundness fields do not prove
naturality between different subset carriers.  The boundary below therefore
names precisely the unresolved oracle/gate naturality used by the equation-
(5.10) interaction transport: equality of the selected governing Boolean for
those four coordinate changes, only at the actual pre-collision times where
Definition 5.3(3b) reads it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Equality of the governing Boolean only at an actual pre-collision time is
enough to transport Definition 5.3(3b). -/
private theorem definition53TruncatedOverlap_iff_of_localGoverning
    {context context' : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule}
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (firstEdge' : context'.molecules.first.data.incidence.Edge)
    (secondEdge' : context'.molecules.second.data.incidence.Edge)
    (hprecollision : ∀ time : ℝ≥0,
      Definition53EdgePrecollisionAt context' firstEdge' secondEdge' time ↔
        Definition53EdgePrecollisionAt context firstEdge secondEdge time)
    (hgoverning : ∀ time : ℝ≥0,
      Definition53EdgePrecollisionAt context firstEdge secondEdge time →
        definition53ComposedGoverningValue context' firstEdge' secondEdge'
            time =
          definition53ComposedGoverningValue context firstEdge secondEdge
            time) :
    Definition53TruncatedOverlap context' firstEdge' secondEdge' ↔
      Definition53TruncatedOverlap context firstEdge secondEdge := by
  constructor
  · rintro ⟨time, hprecollision', hvalue⟩
    have hprecollisionOriginal := (hprecollision time).mp hprecollision'
    refine ⟨time, hprecollisionOriginal, ?_⟩
    rw [← hgoverning time hprecollisionOriginal]
    exact hvalue
  · rintro ⟨time, hprecollisionOriginal, hvalue⟩
    refine ⟨time, (hprecollision time).mpr hprecollisionOriginal, ?_⟩
    rw [hgoverning time hprecollisionOriginal]
    exact hvalue

/-- Local governing-value transport, together with the structural no-overlap
transport, is enough for the complete edge-interaction relation. -/
private theorem definition53EdgeInteraction_iff_of_localGoverning
    {context context' : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule}
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (firstEdge' : context'.molecules.first.data.incidence.Edge)
    (secondEdge' : context'.molecules.second.data.incidence.Edge)
    (hnoOverlap : Definition53NoOverlap context' firstEdge' secondEdge' ↔
      Definition53NoOverlap context firstEdge secondEdge)
    (htruncated : Definition53TruncatedOverlap context' firstEdge'
        secondEdge' ↔
      Definition53TruncatedOverlap context firstEdge secondEdge) :
    Definition53EdgeInteraction context' firstEdge' secondEdge' ↔
      Definition53EdgeInteraction context firstEdge secondEdge :=
  not_congr (or_congr hnoOverlap htruncated)

/-- The local governing-value equalities read by the canonical joined-pair
interaction transport.  Each equality is required only at a time when the
original context's selected edges are pre-collisional.  This is the exact
remaining oracle/gate naturality boundary for these four coordinate changes;
it does not assert equivariance for arbitrary subsets, histories, or pairs. -/
structure Definition57ExactEquation510LocalGoverningEquivariance
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics) : Prop where
  inducedRelabel : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient) first)
      (definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient) second)
      z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0),
    Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
      firstEdge secondEdge time →
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_relabel hcovariant
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceAmbient targetAmbient)
          first second z0 context).toDefinition53InteractionContext
        firstEdge secondEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time
  inducedRelabelInv : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first second
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0),
    Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
      firstEdge secondEdge time →
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_relabelInv hcovariant
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceAmbient targetAmbient)
          first second z0 context).toDefinition53InteractionContext
        firstEdge secondEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time
  isoMap : ∀
    {first second first' second' : Definition53OneLayerCMolecule N ell}
    (iso₁ : MoleculeDataIso first.data first'.data)
    (hset₁ : first'.particleSet = first.particleSet)
    (hlabel₁ : ∀ line : first.data.incidence.Line,
      (first'.lineLabelEquiv (iso₁.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (iso₂ : MoleculeDataIso second.data second'.data)
    (hset₂ : second'.particleSet = second.particleSet)
    (hlabel₂ : ∀ line : second.data.incidence.Line,
      (second'.lineLabelEquiv (iso₂.incidenceIso.lineEquiv line)).1 =
        (second.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0),
    Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
      firstEdge secondEdge time →
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time
  swap : ∀
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0),
    Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
      firstEdge secondEdge time →
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time

/-- The global rule-equivariance premise projects to the local governing-value
boundary.  The projection does not claim that the local boundary follows from
the independently selected Definition 4.3 reduction oracles alone. -/
theorem definition57ExactEquation510LocalGoverningEquivariance_ofRule
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule) :
    Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant where
  inducedRelabel relabeling sourceAmbient targetAmbient first second z0
      context firstEdge secondEdge time _ :=
    definition53ComposedGoverningValue_relabel hequivariant hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceAmbient targetAmbient)
      first second z0 context firstEdge secondEdge time
  inducedRelabelInv relabeling sourceAmbient targetAmbient first second z0
      context firstEdge secondEdge time _ :=
    definition53ComposedGoverningValue_relabelInv hequivariant hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceAmbient targetAmbient)
      first second z0 context firstEdge secondEdge time
  isoMap iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context firstEdge
      secondEdge time _ :=
    definition53ComposedGoverningValue_isoMap iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0 context hequivariant firstEdge secondEdge time
  swap context firstEdge secondEdge time _ :=
    definition53ComposedGoverningValue_swap hequivariant context firstEdge
      secondEdge time

/-- The induced forward relabel consumer needs only the corresponding local
governing-value field. -/
theorem definition53EdgeInteraction_inducedRelabel_iff_of_localGoverningEquivariance
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient) first)
      (definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient) second)
      z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_relabel hcovariant
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceAmbient targetAmbient)
          first second z0 context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge := by
  apply definition53EdgeInteraction_iff_of_localGoverning
  · exact definition53NoOverlap_relabel_iff hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceAmbient targetAmbient)
      first second z0 context firstEdge secondEdge
  · apply definition53TruncatedOverlap_iff_of_localGoverning
    · exact fun time => definition53EdgePrecollisionAt_relabel_iff
        hcovariant
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient)
        first second z0 context firstEdge secondEdge time
    · exact fun time hprecollision => boundary.inducedRelabel relabeling
        sourceAmbient targetAmbient first second z0 context firstEdge
        secondEdge time hprecollision

/-- The induced inverse relabel consumer needs only the corresponding local
governing-value field. -/
theorem definition53EdgeInteraction_inducedRelabelInv_iff_of_localGoverningEquivariance
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first second
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_relabelInv hcovariant
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceAmbient targetAmbient)
          first second z0 context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge := by
  apply definition53EdgeInteraction_iff_of_localGoverning
  · exact definition53NoOverlap_relabelInv_iff hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceAmbient targetAmbient)
      first second z0 context firstEdge secondEdge
  · apply definition53TruncatedOverlap_iff_of_localGoverning
    · exact fun time => definition53EdgePrecollisionAt_relabelInv_iff
        hcovariant
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient)
        first second z0 context firstEdge secondEdge time
    · exact fun time hprecollision => boundary.inducedRelabelInv relabeling
        sourceAmbient targetAmbient first second z0 context firstEdge
        secondEdge time hprecollision

/-- The identity-on-physical-label isomorphism consumer needs only the local
isomorphism field. -/
theorem definition53EdgeInteraction_isoMap_iff_of_localGoverningEquivariance
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    {first second first' second' : Definition53OneLayerCMolecule N ell}
    (iso₁ : MoleculeDataIso first.data first'.data)
    (hset₁ : first'.particleSet = first.particleSet)
    (hlabel₁ : ∀ line : first.data.incidence.Line,
      (first'.lineLabelEquiv (iso₁.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (iso₂ : MoleculeDataIso second.data second'.data)
    (hset₂ : second'.particleSet = second.particleSet)
    (hlabel₂ : ∀ line : second.data.incidence.Line,
      (second'.lineLabelEquiv (iso₂.incidenceIso.lineEquiv line)).1 =
        (second.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge := by
  apply definition53EdgeInteraction_iff_of_localGoverning
  · exact definition53NoOverlap_isoMap_iff iso₁ hset₁ hlabel₁ iso₂ hset₂
      hlabel₂ z0 context firstEdge secondEdge
  · apply definition53TruncatedOverlap_iff_of_localGoverning
    · exact fun time => definition53EdgePrecollisionAt_isoMap_iff iso₁
        hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context firstEdge secondEdge
        time
    · exact fun time hprecollision => boundary.isoMap iso₁ hset₁ hlabel₁ iso₂
        hset₂ hlabel₂ z0 context firstEdge secondEdge time hprecollision

/-- The slot-reversal consumer needs only the local swap field. -/
theorem definition53EdgeInteraction_swap_iff_of_localGoverningEquivariance
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge := by
  apply definition53EdgeInteraction_iff_of_localGoverning
  · exact definition53NoOverlap_swap_iff context firstEdge secondEdge
  · apply definition53TruncatedOverlap_iff_of_localGoverning
    · exact fun time => definition53EdgePrecollisionAt_swap_iff context
        firstEdge secondEdge time
    · exact fun time hprecollision => boundary.swap context firstEdge secondEdge
        time hprecollision

end

end Boltzmann.HardSphere
