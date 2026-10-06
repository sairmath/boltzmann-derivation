module

public import Boltzmann.HardSphere.InteractionIndicators
public import Boltzmann.HardSphere.InteractionIndicatorsWitnessIndependence
public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.AssociatedReductionAdjacency
public import Boltzmann.Molecule.ODeletionCSkeleton

/-!
# Comparison of reduction witnesses along one particle line

Two topological reductions of one C-molecule over one trajectory assign
the same piece to every edge of a traversed line.  Matching particle
lines pins each assigned piece's particle to the line, so the two
per-line piece lists enumerate exactly the maximal pieces of that
particle; both lists are duplicate-free and sorted by the strict piece
order, hence equal, and the assignments agree edgewise.  This is the
per-line core of Remark 3.9's uniqueness of C-molecule reductions.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {M : Definition53OneLayerCMolecule N ell}
  {gamma : RawTrajectory d M.data.incidence.lineCount}

/-- Every maximal piece on a line's particle coordinate is assigned to
some edge of that line: the segment equivalence is onto and matching
particle lines identifies the owner. -/
theorem definition53Reduction_piece_coverage
    {reduction : AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (piece : MaximalTrajectoryLinearPiece gamma
      (associatedTransportTime M.data tau))
    {line : M.data.incidence.Line}
    (hparticle : piece.1.particle = Identity.equivFin line) :
    ∃ edge : M.data.incidence.Edge,
      M.data.incidence.lineOfEdge edge = line ∧
        reduction.segmentPieceEquiv
          (M.data.incidence.maximalOvSegmentOf edge) = piece := by
  obtain ⟨segment, hsegment⟩ := reduction.segmentPieceEquiv.surjective piece
  obtain ⟨edge, hedgemem⟩ := segment.nonempty
  have hsegeq : M.data.incidence.maximalOvSegmentOf edge = segment :=
    (M.data.incidence.eq_maximalOvSegmentOf_of_mem segment hedgemem).symm
  refine ⟨edge, ?_, by rw [hsegeq, hsegment]⟩
  have hvalue := hmatch edge
  rw [hsegeq, hsegment] at hvalue
  exact (Identity.equivFin.injective
    (hparticle.symm.trans hvalue)).symm

/-- Membership in the per-line piece list is exactly carrying the line's
particle coordinate. -/
theorem definition53Reduction_mem_walkPieces_iff
    {reduction : AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line)
    (piece : MaximalTrajectoryLinearPiece gamma
      (associatedTransportTime M.data tau)) :
    piece ∈ walk.edges.map (fun edge => reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) ↔
      piece.1.particle = Identity.equivFin line := by
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨edge, hedge, rfl⟩
    rw [hmatch edge]
    exact congrArg Identity.equivFin
      (walk.lineOfEdge_eq_of_mem_edges howner hedge)
  · intro hparticle
    obtain ⟨edge, hline, hpiece⟩ :=
      definition53Reduction_piece_coverage hmatch piece hparticle
    have hedge : edge ∈ walk.edges := by
      rw [← List.mem_toFinset, hcover, M.data.incidence.mem_edgesOfLine]
      exact hline
    exact List.mem_map.mpr ⟨edge, hedge, hpiece⟩

/-- Two matching reductions produce the same per-line piece list: both
lists are duplicate-free, sorted by the strict piece order, and enumerate
exactly the maximal pieces on the line's particle coordinate. -/
theorem definition53Reduction_walkPieces_eq
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line) :
    walk.edges.map (fun edge => reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) =
      walk.edges.map (fun edge => reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) := by
  classical
  haveI : Std.Antisymm (MaximalTrajectoryLinearPiece.Below
      (gamma := gamma)
      (horizon := associatedTransportTime M.data tau)) :=
    ⟨fun _ _ h h' => h.antisymm h'⟩
  have hperm := List.perm_of_nodup_nodup_toFinset_eq
    (reduction.walkPieces_nodup M.isCMolecule walk)
    (reduction'.walkPieces_nodup M.isCMolecule walk)
    (Finset.ext fun piece => by
      rw [List.mem_toFinset, List.mem_toFinset,
        definition53Reduction_mem_walkPieces_iff hmatch walk howner hcover,
        definition53Reduction_mem_walkPieces_iff hmatch' walk howner
          hcover])
  exact List.Perm.eq_of_pairwise'
    (reduction.walkPieces_pairwise M.isCMolecule walk)
    (reduction'.walkPieces_pairwise M.isCMolecule walk) hperm

/-- Two matching reductions assign the same piece to every edge of a
traversed line. -/
theorem definition53Reduction_piece_eq
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line)
    {edge : M.data.incidence.Edge} (hedge : edge ∈ walk.edges) :
    reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) =
      reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) :=
  List.map_eq_map_iff.mp
    (definition53Reduction_walkPieces_eq hmatch hmatch' walk howner hcover)
    edge hedge

/-- On a line whose edge fiber is a single edge, two matching reductions
assign that edge the same piece: the coverage lemma leaves no other
segment on the line's particle coordinate. -/
theorem definition53Reduction_piece_eq_of_singleton
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    {edge : M.data.incidence.Edge} {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge edge = line)
    (hsingleton : M.data.incidence.edgesOfLine line = {edge}) :
    reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) =
      reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) := by
  have hparticle' : (reduction'.segmentPieceEquiv
      (M.data.incidence.maximalOvSegmentOf edge)).1.particle =
        Identity.equivFin line := by
    rw [hmatch' edge]
    exact congrArg Identity.equivFin howner
  obtain ⟨edge₀, hline₀, hpiece₀⟩ :=
    definition53Reduction_piece_coverage hmatch _ hparticle'
  have hedge₀ : edge₀ = edge := by
    have hmem : edge₀ ∈ M.data.incidence.edgesOfLine line := by
      rw [M.data.incidence.mem_edgesOfLine]
      exact hline₀
    rw [hsingleton] at hmem
    exact Finset.mem_singleton.mp hmem
  exact hedge₀ ▸ hpiece₀

/-- Two matching reductions assign the same piece to every edge of a
well-formed C-molecule: over a traversed line by the sorted-list
comparison, and over a single-edge line by the coverage lemma. -/
theorem definition53Reduction_edgePiece_eq
    (hwf : M.data.WellFormed)
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    (edge : M.data.incidence.Edge) :
    reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) =
      reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) := by
  rcases hwf.formsOrientedLinePath
    (M.data.incidence.lineOfEdge edge) with
    ⟨-, hsingleton⟩ | ⟨-, -, startAtom, walk, -, -, hcover⟩
  · have hmem : edge ∈ M.data.incidence.edgesOfLine
        (M.data.incidence.lineOfEdge edge) := by
      rw [M.data.incidence.mem_edgesOfLine]
    rw [hsingleton] at hmem
    have hedge := Finset.mem_singleton.mp hmem
    refine definition53Reduction_piece_eq_of_singleton hmatch hmatch'
      rfl ?_
    exact hsingleton.trans
      (congrArg (fun current => ({current} : Finset _)) hedge.symm)
  · have howner : M.data.incidence.lineOfEdge
        (hwf.lineEndWellFormed.bottomEndOf
          (M.data.incidence.lineOfEdge edge)).1 =
        M.data.incidence.lineOfEdge edge :=
      hwf.lineEndWellFormed.lineOfEdge_bottomEndOf _
    have hedgemem : edge ∈ walk.edges := by
      rw [← List.mem_toFinset, hcover,
        M.data.incidence.mem_edgesOfLine]
    exact definition53Reduction_piece_eq hmatch hmatch' walk howner
      hcover hedgemem

/-- Remark 3.9's reduction-witness independence, proved: the
Definition-5.3(3) noninteraction event does not depend on which
admissible reduction witnesses the interaction context carries, because
matching reductions assign every edge the same linear piece and the
governing clause reads only the shared trajectory data. -/
theorem definition53ReductionWitnessIndependence_proved
    {d₀ N₀ ell₀ : ℕ} {epsilon₀ : ℝ} {tau₀ : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d₀ N₀ epsilon₀}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d₀ N₀ epsilon₀ tau₀ Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N₀ ell₀)
    (z0 : Definition51FullConfiguration d₀ N₀) :
    Definition53ReductionWitnessIndependence truncated molecules z0 := by
  intro firstWitness firstWitness' secondWitness secondWitness'
    admissible firstEdge secondEdge
  have hfirst : (⟨truncated, molecules, z0, firstWitness, secondWitness,
        admissible⟩ : Definition53InteractionContext
        d₀ N₀ ell₀ epsilon₀ tau₀ Lambda Gamma rule).firstEdgePiece
        firstEdge =
      (⟨truncated, molecules, z0, firstWitness', secondWitness',
        admissible⟩ : Definition53InteractionContext
        d₀ N₀ ell₀ epsilon₀ tau₀ Lambda Gamma rule).firstEdgePiece
        firstEdge :=
    congrArg Subtype.val
      (definition53Reduction_edgePiece_eq molecules.first.wellFormed
        firstWitness.particleLines firstWitness'.particleLines firstEdge)
  have hsecond : (⟨truncated, molecules, z0, firstWitness, secondWitness,
        admissible⟩ : Definition53InteractionContext
        d₀ N₀ ell₀ epsilon₀ tau₀ Lambda Gamma rule).secondEdgePiece
        secondEdge =
      (⟨truncated, molecules, z0, firstWitness', secondWitness',
        admissible⟩ : Definition53InteractionContext
        d₀ N₀ ell₀ epsilon₀ tau₀ Lambda Gamma rule).secondEdgePiece
        secondEdge :=
    congrArg Subtype.val
      (definition53Reduction_edgePiece_eq molecules.second.wellFormed
        secondWitness.particleLines secondWitness'.particleLines
        secondEdge)
  have hprec : ∀ time : ℝ≥0,
      Definition53EdgePrecollisionAt
          ⟨truncated, molecules, z0, firstWitness, secondWitness,
            admissible⟩ firstEdge secondEdge time ↔
        Definition53EdgePrecollisionAt
          ⟨truncated, molecules, z0, firstWitness', secondWitness',
            admissible⟩ firstEdge secondEdge time := by
    intro time
    constructor
    · rintro ⟨hicc, hf, hs, hp⟩
      exact ⟨hicc, hfirst ▸ hf, hsecond ▸ hs, hp⟩
    · rintro ⟨hicc, hf, hs, hp⟩
      exact ⟨hicc, hfirst ▸ hf, hsecond ▸ hs, hp⟩
  constructor
  · rintro (hno | hover)
    · exact Or.inl (fun time hcontact =>
        hno time ((hprec time).mpr hcontact))
    · rcases hover with ⟨time, hcontact, hgoverning⟩
      exact Or.inr ⟨time, (hprec time).mp hcontact, hgoverning⟩
  · rintro (hno | hover)
    · exact Or.inl (fun time hcontact =>
        hno time ((hprec time).mp hcontact))
    · rcases hover with ⟨time, hcontact, hgoverning⟩
      exact Or.inr ⟨time, (hprec time).mpr hcontact, hgoverning⟩

/-- The Definition-5.3(3) noninteraction indicator is a function of the
shared trajectory data alone, unconditionally. -/
theorem definition53EdgeNoninteractionIndicator_witnessIndependent_proved
    {d₀ N₀ ell₀ : ℕ} {epsilon₀ : ℝ} {tau₀ : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d₀ N₀ epsilon₀}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d₀ N₀ epsilon₀ tau₀ Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N₀ ell₀}
    {z0 : Definition51FullConfiguration d₀ N₀}
    (firstWitness firstWitness' : Definition53MoleculeReductionWitness
      truncated molecules.first z0)
    (secondWitness secondWitness' : Definition53MoleculeReductionWitness
      truncated molecules.second z0)
    (admissible : AdmissibleTrajectory epsilon₀
      (definition53ComposedUnionTrajectory truncated molecules z0))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    definition53EdgeNoninteractionIndicator
        ⟨truncated, molecules, z0, firstWitness, secondWitness, admissible⟩
        firstEdge secondEdge =
      definition53EdgeNoninteractionIndicator
        ⟨truncated, molecules, z0, firstWitness', secondWitness',
          admissible⟩ firstEdge secondEdge :=
  definition53EdgeNoninteractionIndicator_witnessIndependent
    (definition53ReductionWitnessIndependence_proved truncated molecules z0)
    firstWitness firstWitness' secondWitness secondWitness' admissible
    firstEdge secondEdge

/-- Any two fixed interaction contexts over the same molecules and
initial configuration generate the same Definition-5.3 edge-interaction
event: the witness fields do not matter. -/
theorem definition57FixedInteractionContext_edgeInteraction_iff
    {d₀ N₀ ell₀ : ℕ} {epsilon₀ : ℝ} {tau₀ : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d₀ N₀ epsilon₀}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d₀ N₀ epsilon₀ tau₀ Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N₀ ell₀}
    {z0 : Definition51FullConfiguration d₀ N₀}
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge ↔
      Definition53EdgeInteraction
        context'.toDefinition53InteractionContext firstEdge secondEdge :=
  definition53EdgeInteraction_witnessIndependent_iff
    (definition53ReductionWitnessIndependence_proved truncated
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint) z0)
    context.firstReduction context'.firstReduction
    context.secondReduction context'.secondReduction
    context.composedAdmissible firstEdge secondEdge

end

end Boltzmann.HardSphere
