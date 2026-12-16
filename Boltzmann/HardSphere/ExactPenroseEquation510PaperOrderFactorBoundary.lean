module

public import Boltzmann.HardSphere.ExactPenroseEquation510

/-!
# Audit boundary for the literal order factor in equation (5.10)

This module isolates the exact gap between the order factor printed
in Definition 5.7 and the current certified implementation.

The paper's `1_prec` compares the actual overlap times attached to individual
O-atoms.  By Definition 5.3(3) and Remark 5.4, a cross-cluster overlap time is
read on the composition of the two deleted-cluster partial trajectories and
must lie on the two selected edge pieces.  The interaction proposition gives
existence of such a time, but it neither chooses a canonical time nor proves
that every possible choice gives the same order predicate.

Proposition 5.10 additionally uses a bijection between selected edge pairs
and O-atoms.  The paper indexing below records this explicitly.  The literal
deleted-cluster multigraph forest condition proves both the absence of loops
and the absence of parallel O-atom identities, hence supplies the indexing.

In contrast, `Definition57ExactCertifiedOverlapOrderEvent` requires a full
`AssociatedTopologicalReduction` of the truncated partial trajectory on the
entire particle set of the O-molecule.  Its `ordered` projection proves the
abstract order predicate, but no current theorem identifies its event times
with the pair-composed Definition-5.3 pre-collision times below.  A converse
would additionally have to reconstruct all fields of that full reduction.

The definitions in this file make those facts explicit.  They do not assert
the missing identification claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

private theorem finiteMultigraphForest_exists_distinct_endpoints
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    {G : FiniteUndirectedMultigraph Vertex Edge}
    (hforest : G.IsForest) (edge : Edge) :
    ∃ first second : Vertex,
      first ≠ second ∧ G.endpoints edge = Sym2.mk first second := by
  rcases hforest.2 (Sum.inl edge) with ⟨vertex, hvertex⟩
  by_cases hrepresentative :
      vertex = G.vertexComponentRepresentative vertex
  · rw [G.rootedForestMap_of_representative vertex hrepresentative] at hvertex
    cases hvertex
  · have hmap :=
      G.rootedForestMap_of_nonrepresentative vertex hrepresentative
    rw [hmap] at hvertex
    have hedge : (G.edgeDescent vertex hrepresentative).edge = edge :=
      Sum.inl.inj hvertex
    refine ⟨vertex, (G.edgeDescent vertex hrepresentative).neighbor,
      (G.edgeDescent vertex hrepresentative).adjacent.ne, ?_⟩
    simpa only [FiniteUndirectedMultigraph.Connects, hedge] using
      (G.edgeDescent vertex hrepresentative).connects

private theorem finiteMultigraphForest_endpoints_injective
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    {G : FiniteUndirectedMultigraph Vertex Edge}
    (hforest : G.IsForest) : Function.Injective G.endpoints := by
  intro firstEdge secondEdge hendpoints
  rcases hforest.2 (Sum.inl firstEdge) with
    ⟨firstVertex, hfirstVertex⟩
  rcases hforest.2 (Sum.inl secondEdge) with
    ⟨secondVertex, hsecondVertex⟩
  have hfirstNonrepresentative :
      firstVertex ≠ G.vertexComponentRepresentative firstVertex := by
    intro hrepresentative
    rw [G.rootedForestMap_of_representative
      firstVertex hrepresentative] at hfirstVertex
    cases hfirstVertex
  have hsecondNonrepresentative :
      secondVertex ≠ G.vertexComponentRepresentative secondVertex := by
    intro hrepresentative
    rw [G.rootedForestMap_of_representative
      secondVertex hrepresentative] at hsecondVertex
    cases hsecondVertex
  have hfirstMap := G.rootedForestMap_of_nonrepresentative
    firstVertex hfirstNonrepresentative
  have hsecondMap := G.rootedForestMap_of_nonrepresentative
    secondVertex hsecondNonrepresentative
  have hfirstEdge :
      (G.edgeDescent firstVertex hfirstNonrepresentative).edge = firstEdge :=
    Sum.inl.inj (hfirstMap.symm.trans hfirstVertex)
  have hsecondEdge :
      (G.edgeDescent secondVertex hsecondNonrepresentative).edge = secondEdge :=
    Sum.inl.inj (hsecondMap.symm.trans hsecondVertex)
  let descentFirst := G.edgeDescent firstVertex hfirstNonrepresentative
  let descentSecond := G.edgeDescent secondVertex hsecondNonrepresentative
  have hconnectsFirst :
      G.endpoints firstEdge =
        Sym2.mk firstVertex descentFirst.neighbor := by
    simpa only [FiniteUndirectedMultigraph.Connects, descentFirst,
      hfirstEdge] using descentFirst.connects
  have hconnectsSecond :
      G.endpoints secondEdge =
        Sym2.mk secondVertex descentSecond.neighbor := by
    simpa only [FiniteUndirectedMultigraph.Connects, descentSecond,
      hsecondEdge] using descentSecond.connects
  have hpresentation :
      Sym2.mk firstVertex descentFirst.neighbor =
        Sym2.mk secondVertex descentSecond.neighbor :=
    hconnectsFirst.symm.trans (hendpoints.trans hconnectsSecond)
  rcases Sym2.eq_iff.mp hpresentation with hsame | hswap
  · have hmap : Sum.inl firstEdge = Sum.inl secondEdge :=
      hfirstVertex.symm.trans
        ((congrArg G.rootedForestMap hsame.1).trans hsecondVertex)
    exact Sum.inl.inj hmap
  · have hadj : G.simpleGraph.Adj firstVertex secondVertex := by
      simpa only [descentFirst, hswap.2] using descentFirst.adjacent
    have hsameComponent : G.SameComponent firstVertex secondVertex :=
      (G.simpleGraph_reachable_iff firstVertex secondVertex).mp
        hadj.reachable
    have hrepresentative :
        G.vertexComponentRepresentative firstVertex =
          G.vertexComponentRepresentative secondVertex :=
      G.vertexComponentRepresentative_eq_of_same hsameComponent
    have hcloserFirst :
        G.simpleGraph.dist secondVertex
            (G.vertexComponentRepresentative firstVertex) <
          G.simpleGraph.dist firstVertex
            (G.vertexComponentRepresentative firstVertex) := by
      simpa only [descentFirst, hswap.2] using descentFirst.closer
    have hcloserSecond :
        G.simpleGraph.dist firstVertex
            (G.vertexComponentRepresentative secondVertex) <
          G.simpleGraph.dist secondVertex
            (G.vertexComponentRepresentative secondVertex) := by
      simpa only [descentSecond, hswap.1.symm] using descentSecond.closer
    rw [← hrepresentative] at hcloserSecond
    omega

/-- Every O-atom has two distinct deleted-cluster owners, so it supplies an
index of the second product in equation (5.10).

This is automatic for the loop-free selected forests used in Proposition
5.10, but it is not a property of an arbitrary one-layer O-molecule. -/
def Definition57ExactEveryOAtomCrossesDeletedClusters {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) : Prop :=
  ∀ atom : Definition57LayerOAtom M,
    Definition57ExactClusterEdgePairIsDistinct M
      (definition57ExactOAtomClusterEdgePair M atom)

/-- Definition 5.7(3c)'s literal multigraph forest condition excludes every
loop O-atom, so all O-atoms index the second product in (5.10). -/
theorem definition57ExactEveryOAtomCrossesDeletedClusters_of_forest
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (hforest : Definition57ExactClusterGraphIsForest M.molecule) :
    Definition57ExactEveryOAtomCrossesDeletedClusters M := by
  intro atom
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  let first := definition57ExactClusterEdgeOfBottomPort M ports.first
  let second := definition57ExactClusterEdgeOfBottomPort M ports.second
  refine ⟨first, second, ?_,
    definition57ExactOAtomClusterEdgePair_eq_pair M atom ports⟩
  obtain ⟨left, right, hne, hendpoints⟩ :=
    finiteMultigraphForest_exists_distinct_endpoints hforest atom.1
  intro heq
  have hpair := congrArg
    (Sym2.map (fun endpoint : Definition57ExactClusterEdge M ↦ endpoint.1))
    (definition57ExactOAtomClusterEdgePair_eq_pair M atom ports)
  rw [definition57ExactOAtomClusterEdgePair_map_cluster] at hpair
  simp only [Sym2.map_mk] at hpair
  have hloop :
      (M.molecule.data.incidence.deletedClusterGraph
        M.molecule.wellFormed.atomsHaveTwoBottomPorts).endpoints atom.1 =
        Sym2.mk second.1 second.1 := by
    change definition57ExactOAtomClusterPair M atom = _
    rw [heq] at hpair
    exact hpair
  have hpairs : Sym2.mk left right = Sym2.mk second.1 second.1 :=
    hendpoints.symm.trans hloop
  rcases Sym2.eq_iff.mp hpairs with hdirect | hswap
  · exact hne (hdirect.1.trans hdirect.2.symm)
  · exact hne (hswap.1.trans hswap.2.symm)

/-- The multiplicity-free equation-(5.10) second-product index supplied by
one cross-cluster O-atom. -/
def definition57ExactJoinedPairOfOAtom
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (crosses : Definition57ExactEveryOAtomCrossesDeletedClusters M)
    (atom : Definition57LayerOAtom M) :
    Definition57ExactJoinedClusterEdgePair M :=
  definition57ExactJoinedClusterEdgePairOfOAtom M atom (crosses atom)

/-- The exact one-to-one O-atom/edge-pair indexing used in Proposition 5.10,
Part 1.  Crossing excludes loops; injectivity excludes parallel O-atoms that
would collapse in the multiplicity-free second-product carrier. -/
structure Definition57ExactPaperOAtomIndexing {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) where
  crosses : Definition57ExactEveryOAtomCrossesDeletedClusters M
  joinedPair_injective : Function.Injective
    (definition57ExactJoinedPairOfOAtom M crosses)

namespace Definition57ExactPaperOAtomIndexing

/-- The second-product index corresponding to one individual O-atom. -/
def joinedPair {ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (atom : Definition57LayerOAtom M) :
    Definition57ExactJoinedClusterEdgePair M :=
  definition57ExactJoinedPairOfOAtom M indexing.crosses atom

/-- Every second-product index contains an O-atom, so the paper indexing is
surjective as well as injective. -/
theorem joinedPair_surjective
    {ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    Function.Surjective indexing.joinedPair := by
  intro pair
  rcases pair.2.2 with ⟨atom, hatom⟩
  refine ⟨atom, definition57ExactJoinedClusterEdgePair_ext ?_⟩
  exact hatom

/-- Proposition 5.10's literal bijection between O-atoms and the selected
edge-pair factors. -/
noncomputable def joinedPairEquiv
    {ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    Definition57LayerOAtom M ≃ Definition57ExactJoinedClusterEdgePair M :=
  Equiv.ofBijective indexing.joinedPair
    ⟨indexing.joinedPair_injective, indexing.joinedPair_surjective⟩

end Definition57ExactPaperOAtomIndexing

/-- A literal deleted-cluster multigraph forest supplies the exact O-atom
indexing required by Proposition 5.10: it has neither loops nor parallel
edge identities. -/
theorem definition57ExactPaperOAtomIndexing_of_forest
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (hforest : Definition57ExactClusterGraphIsForest M.molecule) :
    Definition57ExactPaperOAtomIndexing M where
  crosses :=
    definition57ExactEveryOAtomCrossesDeletedClusters_of_forest M hforest
  joinedPair_injective := by
    intro first second hpair
    apply Subtype.ext
    apply finiteMultigraphForest_endpoints_injective hforest
    change definition57ExactOAtomClusterPair M first =
      definition57ExactOAtomClusterPair M second
    rw [← definition57ExactOAtomClusterEdgePair_map_cluster,
      ← definition57ExactOAtomClusterEdgePair_map_cluster]
    exact congrArg
      (Sym2.map
        (fun endpoint : Definition57ExactClusterEdge M ↦ endpoint.1))
      (congrArg Subtype.val hpair)

/-- Choose one genuine Definition-5.3 pre-collision time from a positive
cross-cluster interaction witness.

The choice is deliberately exposed: `Definition53EdgeInteraction` proves
only existence of a natural overlap, not uniqueness of its time. -/
noncomputable def definition57ExactInteractionOverlapTime
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (witness : Definition57ExactJoinedPairInteractionWitness
      truncated M boundary z0 pair) : ℝ≥0 :=
  Classical.choose witness.interaction.naturalOverlap

/-- The chosen time really is a pre-collision of the two selected edge
pieces on their composed Definition-5.3 trajectory. -/
theorem definition57ExactInteractionOverlapTime_spec
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (witness : Definition57ExactJoinedPairInteractionWitness
      truncated M boundary z0 pair) :
    Definition53EdgePrecollisionAt
      witness.context.toDefinition53InteractionContext
      (boundary.joinedPair pair).firstEdge
      (boundary.joinedPair pair).secondEdge
      (definition57ExactInteractionOverlapTime witness) :=
  Classical.choose_spec witness.interaction.naturalOverlap

/-- The physical overlap-time data to which the literal `1_prec` predicate
must be applied in the cross-cluster forest case.

Each time is certified in the exact pair-composed trajectory and on the exact
post-deletion edge pieces belonging to the O-atom.  Ordering is intentionally
not a field: it is the separate indicator defined below. -/
structure Definition57ExactPaperOverlapTimeRealization
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) where
  interaction : (atom : Definition57LayerOAtom M) →
    Definition57ExactJoinedPairInteractionWitness truncated M boundary z0
      (indexing.joinedPair atom)
  overlapTime : Definition57LayerOAtom M → ℝ≥0
  actualPrecollision : ∀ atom : Definition57LayerOAtom M,
    Definition53EdgePrecollisionAt
      (interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair
        (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair
        (indexing.joinedPair atom)).secondEdge
      (overlapTime atom)

/-- A witness for every second-product interaction supplies at least one
paper-side overlap-time realization.  This construction does not make the
choice canonical. -/
noncomputable def definition57ExactPaperOverlapTimeRealizationOfInteractions
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (interactions : (pair : Definition57ExactJoinedClusterEdgePair M) →
      Definition57ExactJoinedPairInteractionWitness
        truncated M boundary z0 pair) :
    Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing where
  interaction atom :=
    interactions (indexing.joinedPair atom)
  overlapTime atom :=
    definition57ExactInteractionOverlapTime
      (interactions (indexing.joinedPair atom))
  actualPrecollision atom :=
    definition57ExactInteractionOverlapTime_spec
      (interactions (indexing.joinedPair atom))

/-- Proposition-valued second-product factors suffice to construct some
paper-side overlap-time realization.  The nested choices are why this is not
yet a canonical interpretation of `1_prec`. -/
noncomputable def definition57ExactPaperOverlapTimeRealizationOfEvents
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (events : ∀ pair : Definition57ExactJoinedClusterEdgePair M,
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary z0 pair) :
    Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing :=
  definition57ExactPaperOverlapTimeRealizationOfInteractions indexing
    (fun pair ↦ Classical.choice (events pair))

namespace Definition57ExactPaperOverlapTimeRealization

/-- Every paper-side O-atom time lies in the elapsed one-layer window. -/
theorem overlapTime_mem_interval
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (atom : Definition57LayerOAtom M) :
    times.overlapTime atom ∈ Set.Icc 0 tau :=
  (times.actualPrecollision atom).1

/-- Remark 5.4's positive interaction excludes the truncated-overlap case,
so the governing property is true at every selected O-atom time. -/
theorem governingValue_eq_true
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (atom : Definition57LayerOAtom M) :
    definition53ComposedGoverningValue
      (times.interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair
          (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair
          (indexing.joinedPair atom)).secondEdge
        (times.overlapTime atom) = true := by
  cases hvalue : definition53ComposedGoverningValue
      (times.interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair
        (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair
        (indexing.joinedPair atom)).secondEdge
      (times.overlapTime atom) with
  | false =>
      exact False.elim ((times.interaction atom).interaction
        (Or.inr ⟨times.overlapTime atom,
          times.actualPrecollision atom, hvalue⟩))
  | true => rfl

end Definition57ExactPaperOverlapTimeRealization

/-- The literal predicate denoted by `1_prec`, relative to the actual
cross-cluster overlap times selected above. -/
def Definition57ExactPaperOverlapOrderEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) : Prop :=
  Definition57OverlapOrderEvent M times.overlapTime

/-- The additional well-definedness statement required if `1_prec` is to be
a function of `(M,z0)` rather than of an explicit selection of overlap times.
The present interaction API does not prove this choice-independence law. -/
def Definition57ExactPaperOverlapOrderChoiceIndependence
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M} : Prop :=
  ∀ first second : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing,
    Definition57ExactPaperOverlapOrderEvent first ↔
      Definition57ExactPaperOverlapOrderEvent second

/-- The two non-order factors on the right-hand side of equation (5.10).
The exact order-factor comparison is needed only on this support. -/
def Definition57ExactEquation510NonOrderSupport
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ cluster : Definition57ExactCluster M.molecule,
      Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule cluster) z0) ∧
    (∀ pair : Definition57ExactJoinedClusterEdgePair M,
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary z0 pair)

/-- The exact missing statement required to replace the current certified
order factor by the literal equation-(5.10) order factor.

No declaration in the current dependency proves this proposition.  Its
first conjunct makes the selected order predicate independent of the
noncanonical pre-collision times.  The forward implication in the second
conjunct requires compatibility of two different trajectory carriers and of
their selected event times.  Its reverse implication requires assembling a
complete associated topological reduction from the two local equation-(5.10)
factors and the order predicate. -/
def Definition57ExactEquation510OrderFactorIdentificationClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) : Prop :=
  Definition57ExactPaperOverlapOrderChoiceIndependence
      (truncated := truncated) (boundary := boundary) (z0 := z0)
      (indexing := indexing) ∧
    (Definition57ExactEquation510NonOrderSupport truncated M boundary z0 →
      (Definition57ExactCertifiedOverlapOrderEvent
          truncated M boundary.ambient z0 ↔
        Definition57ExactPaperOverlapOrderEvent times))

/-- What the existing full-reduction schedule actually proves without any
additional compatibility theorem: there exist abstract O-atom times obeying
the printed partial order.  It does not prove that these are the pair-composed
Definition-5.3 times in `Definition57ExactPaperOverlapTimeRealization`. -/
theorem definition57ExactCertifiedOverlapOrderEvent_implies_abstractOrder
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N} :
    Definition57ExactCertifiedOverlapOrderEvent truncated M ambient z0 →
      ∃ overlapTime : Definition57LayerOAtom M → ℝ≥0,
        Definition57OverlapOrderEvent M overlapTime := by
  rintro ⟨schedule⟩
  exact ⟨fun atom ↦ (schedule.overlapEmbedding atom).time,
    schedule.ordered⟩

end

end Boltzmann.HardSphere
