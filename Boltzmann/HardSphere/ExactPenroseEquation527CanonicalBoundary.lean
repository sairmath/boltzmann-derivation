module

public import Boltzmann.HardSphere.ClusterExpansionCanonicalComponentBridge
public import Boltzmann.HardSphere.ExactPenroseEquation527

/-!
# The canonical equation-(5.27) interaction boundary

The equation-(5.27) interaction boundary is assembled at the canonical
indexed component family: the component family, the per-component
restriction realizations, and the label matchings are the canonical ones,
the two components meeting a possible overlap are distinct with disjoint
particle sets by the family's own laws, and the reduction witnesses of
each fixed interaction context are extracted from the very truncated
molecule events the interface supplies.  The only remaining named input
is admissibility of the composed union trajectory at every possible
overlap and initial configuration.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The two canonical component indices meeting a possible overlap are
distinct. -/
theorem definition55Canonical_componentIndicesOfOverlap_ne
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap ambient) :
    definition510Equation527ComponentIndexOfEdge
        (definition55CanonicalIndexedComponentFamily ambient)
        overlap.firstEdge ≠
      definition510Equation527ComponentIndexOfEdge
        (definition55CanonicalIndexedComponentFamily ambient)
        overlap.secondEdge := by
  intro heq
  apply overlap.endpoint_components_ne
  have hcomponents := congrArg
    (definition55CanonicalIndexedComponentFamily ambient).componentEquiv heq
  simpa [definition510Equation527ComponentIndexOfEdge] using hcomponents

/-- The canonical component molecules meeting a possible overlap have
disjoint particle sets. -/
theorem definition55Canonical_overlapParticleSets_disjoint
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap ambient) :
    Disjoint
      (definition510Equation527ComponentMoleculeOfEdge
        (definition55CanonicalIndexedComponentFamily ambient)
        overlap.firstEdge).particleSet
      (definition510Equation527ComponentMoleculeOfEdge
        (definition55CanonicalIndexedComponentFamily ambient)
        overlap.secondEdge).particleSet :=
  (definition55CanonicalIndexedComponentFamily
    ambient).particleSets_disjoint _ _
    (definition55Canonical_componentIndicesOfOverlap_ne ambient overlap)

/-- The canonical equation-(5.27) interaction boundary: everything is
canonical except admissibility of the composed union trajectory, which
remains the single named input.

The admissibility premise is genuinely stronger than the blockwise
admissibility carried by the partial-dynamics certificates: every
per-particle clause and the collision law transfer blockwise, but
discreteness of the union of the two blocks' velocity-discontinuity sets
does not follow from discreteness of each block — an accumulation point
of one block may lie in the other.  On regular dynamics with finitely
many collisions the premise follows; that derivation is staged work. -/
def definition510Equation527CanonicalInteractionBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (hadmissible : ∀
      (z0 : Definition51FullConfiguration d N)
      (overlap : Definition510PossibleOverlap ambient),
      AdmissibleTrajectory epsilon
        (definition53ComposedUnionTrajectory truncated
          (definition57DisjointMoleculePair
            (definition510Equation527ComponentMoleculeOfEdge
              (definition55CanonicalIndexedComponentFamily ambient)
              overlap.firstEdge)
            (definition510Equation527ComponentMoleculeOfEdge
              (definition55CanonicalIndexedComponentFamily ambient)
              overlap.secondEdge)
            (definition55Canonical_overlapParticleSets_disjoint
              ambient overlap)) z0)) :
    Definition510Equation527InteractionBoundary
      (k := definition55AmbientComponentCount ambient)
      truncated (Definition55ExactComponentRealization N ell) ambient where
  components := definition55CanonicalIndexedComponentFamily ambient
  componentRestriction := definition55Canonical_componentRestriction ambient
  componentLineLabel := definition55Canonical_componentLineLabel ambient
  interactionContext z0 overlap hfirst hsecond :=
    { particleSets_disjoint :=
        definition55Canonical_overlapParticleSets_disjoint ambient overlap
      firstReduction := Classical.choice hfirst
      secondReduction := Classical.choice hsecond
      composedAdmissible := hadmissible z0 overlap }

end

end Boltzmann.HardSphere
