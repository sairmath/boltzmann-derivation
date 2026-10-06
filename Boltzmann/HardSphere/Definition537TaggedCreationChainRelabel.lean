module

public import Boltzmann.HardSphere.Definition537CreationChainPostcomposeLabels
public import Boltzmann.HardSphere.Definition537PossibleOverlapRelabelEquiv

/-!
# Retagging a Penrose creation trace after an ambient relabeling

The final step of the creation-trace transport.  A tagged creation chain binds
each creation's first replacement edge to an overlap's first edge and its second
to the second.  Relabeling reorients some overlaps, exchanging their two edges,
so the bindings have to be rebuilt.

The rebuilding is exactly the exchange already available.  Where an overlap kept
its orientation, the relabeled creation serves unchanged.  Where it flipped, the
creation with its two roles exchanged serves instead: that exchange preserves
the edge map, hence the cumulative reverse map, and swaps the two replacements,
which is precisely the swap the reoriented overlap performs on its edges.

One point of formulation.  The chain itself is not preserved on the nose in the
flipped case, since the exchanged creation is a different term from the
relabeled one.  What is produced is therefore a chain together with its tagging,
rather than a tagging of a prescribed chain.  That is what the equation-(5.25)
created predicate consumes, since it asserts existence of a base, a forest and a
realization, not a particular chain.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}

/-! ## What the reorientation does to the two edges of an overlap -/

/-- In the order-preserving case the overlap keeps both edges. -/
theorem definition510PossibleOverlapRelabelEquiv_firstEdge_of_pos
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base)
    (increasing :
      sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            overlap.1.1.1)) <
        sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            overlap.1.1.2))) :
    ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).firstEdge = overlap.firstEdge) ∧
      ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).secondEdge = overlap.secondEdge) := by
  constructor
  · show (definition57CanonicalPairReorient
      (definition510BaseLabeledMolecule base) sigma overlap.1).1.1 = _
    rw [definition57CanonicalPairReorient_val_pos overlap.1 increasing]
    rfl
  · show (definition57CanonicalPairReorient
      (definition510BaseLabeledMolecule base) sigma overlap.1).1.2 = _
    rw [definition57CanonicalPairReorient_val_pos overlap.1 increasing]
    rfl

/-- In the order-reversing case the overlap exchanges its two edges. -/
theorem definition510PossibleOverlapRelabelEquiv_firstEdge_of_neg
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (overlap : Definition510PossibleOverlap base)
    (decreasing :
      ¬ sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            overlap.1.1.1)) <
        sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            overlap.1.1.2))) :
    ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).firstEdge = overlap.secondEdge) ∧
      ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).secondEdge = overlap.firstEdge) := by
  constructor
  · show (definition57CanonicalPairReorient
      (definition510BaseLabeledMolecule base) sigma overlap.1).1.1 = _
    rw [definition57CanonicalPairReorient_val_neg overlap.1 decreasing]
    rfl
  · show (definition57CanonicalPairReorient
      (definition510BaseLabeledMolecule base) sigma overlap.1).1.2 = _
    rw [definition57CanonicalPairReorient_val_neg overlap.1 decreasing]
    rfl

/-! ## The retagging itself -/

/-- The result of retagging: a chain over the relabeled base, its tagging
against the reoriented schedule, and the fact that its cumulative reverse map is
unchanged.

The third component is what the induction needs: the ancestry conditions of the
next step are stated through that map, so it has to be carried along. -/
structure Definition510TaggedCreationChainRelabelResult
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    {target : LabeledMolecule}
    (chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target)
    (orderedOverlaps : List (Definition510PossibleOverlap base)) : Type where
  relabeledChain : LabeledOCreationChain
    (definition510BaseLabeledMolecule
      (definition537RelabelFullOneLayerCMolecule admissible base))
    (LabeledMolecule.postcomposeLabels target sigma)
  tagged : Definition510TaggedCreationChain
    (definition537RelabelFullOneLayerCMolecule admissible base) relabeledChain
    (orderedOverlaps.map
      (definition510PossibleOverlapRelabelEquiv admissible base))
  edgeToStart_eq : ∀ edge, relabeledChain.edgeToStart edge = chain.edgeToStart edge

/-- Retag a Penrose creation trace after an ambient relabeling.

At each step the overlap either kept its orientation, in which case the
relabeled creation serves unchanged, or flipped, in which case the creation with
its two roles exchanged serves instead.  Both leave the edge map alone, so the
cumulative reverse map never moves and the ancestry conditions transfer. -/
def definition510TaggedCreationChainRelabel
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps) :
    Definition510TaggedCreationChainRelabelResult admissible base chain
      orderedOverlaps := by
  classical
  induction tagged with
  | nil =>
      exact
        { relabeledChain := .nil
          tagged := .nil
          edgeToStart_eq := fun _ ↦ rfl }
  | snoc prior overlap created firstAncestry secondAncestry ih =>
      by_cases increasing :
          sigma ((definition510BaseLabeledMolecule base).labels
              ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
                overlap.1.1.1)) <
            sigma ((definition510BaseLabeledMolecule base).labels
              ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
                overlap.1.1.2))
      · obtain ⟨edges_first, edges_second⟩ :=
          definition510PossibleOverlapRelabelEquiv_firstEdge_of_pos admissible
            base overlap increasing
        refine
          { relabeledChain :=
              ih.relabeledChain.snoc
                (LabeledOCreation.postcomposeLabels created sigma)
            tagged := ?_
            edgeToStart_eq := ?_ }
        · rw [List.map_append]
          exact ih.tagged.snoc
            (definition510PossibleOverlapRelabelEquiv admissible base overlap)
            (LabeledOCreation.postcomposeLabels created sigma)
            (by
              rw [edges_first]
              exact (ih.edgeToStart_eq _).trans firstAncestry)
            (by
              rw [edges_second]
              exact (ih.edgeToStart_eq _).trans secondAncestry)
        · intro edge
          exact ih.edgeToStart_eq _
      · obtain ⟨edges_first, edges_second⟩ :=
          definition510PossibleOverlapRelabelEquiv_firstEdge_of_neg admissible
            base overlap increasing
        refine
          { relabeledChain :=
              ih.relabeledChain.snoc
                (LabeledOCreation.swapSite
                  (LabeledOCreation.postcomposeLabels created sigma))
            tagged := ?_
            edgeToStart_eq := ?_ }
        · rw [List.map_append]
          exact ih.tagged.snoc
            (definition510PossibleOverlapRelabelEquiv admissible base overlap)
            (LabeledOCreation.swapSite
              (LabeledOCreation.postcomposeLabels created sigma))
            (by
              rw [edges_first]
              exact (ih.edgeToStart_eq _).trans secondAncestry)
            (by
              rw [edges_second]
              exact (ih.edgeToStart_eq _).trans firstAncestry)
        · intro edge
          exact ih.edgeToStart_eq _

end

end Boltzmann.HardSphere
