module

public import Boltzmann.HardSphere.Definition537BaseMoleculeRelabelBridge

/-!
# The Penrose possible-overlap carrier under an ambient relabeling

The last piece of the overlap stage.  The orientation-swap bijection moves
canonical joinable pairs of a molecule to those of its relabeling, and the
compatibility square identifies the base labeled molecule of a relabeled base
with the relabeling of the base labeled molecule.  A possible overlap is a
canonical joinable pair carrying one extra condition: its two edges lie in
different components of the base.

That condition survives, and this file proves it rather than leaving it as the
observation it has been.  The component map reads the incidence structure, which
relabeling leaves definitionally unchanged, and the condition is a disequality,
which is symmetric.  So in the order-preserving case it transfers verbatim and
in the order-reversing case it is the same disequality read backwards.

The resulting equivalence of overlap carriers is the object the schedule is a
list over, so with it the schedule can be transported.  What is still missing
after this file is the transport of the tagged creation chain along the same
orientation swap, which is the genuinely Penrose-specific part of the
obligation.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}

/-- The component-distinctness condition survives reorientation.

Both cases of the orientation dichotomy keep the same unordered pair of edges,
and the condition is a disequality between the components of the two edges, so
the reversing case is the original condition read backwards. -/
theorem definition510PossibleOverlap_component_ne_reorient
    (base : Definition55FullOneLayerCMolecule N ell)
    (pair : Definition57CanonicalJoinableEdgePair
      (definition510BaseLabeledMolecule base))
    (distinct :
      base.1.data.incidence.moleculeComponentOfEdge pair.1.1 ≠
        base.1.data.incidence.moleculeComponentOfEdge pair.1.2) :
    base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorient
          (definition510BaseLabeledMolecule base) sigma pair).1.1 ≠
      base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorient
          (definition510BaseLabeledMolecule base) sigma pair).1.2 := by
  classical
  by_cases increasing :
      sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            pair.1.1)) <
        sigma ((definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            pair.1.2))
  · rw [definition57CanonicalPairReorient_val_pos pair increasing]
    exact distinct
  · rw [definition57CanonicalPairReorient_val_neg pair increasing]
    exact distinct.symm

/-- The same statement for the inverse direction of the pair equivalence. -/
theorem definition510PossibleOverlap_component_ne_reorientBack
    (base : Definition55FullOneLayerCMolecule N ell)
    (pair : Definition57CanonicalJoinableEdgePair
      ((definition510BaseLabeledMolecule base).postcomposeLabels sigma))
    (distinct :
      base.1.data.incidence.moleculeComponentOfEdge pair.1.1 ≠
        base.1.data.incidence.moleculeComponentOfEdge pair.1.2) :
    base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorientBack
          (definition510BaseLabeledMolecule base) sigma pair).1.1 ≠
      base.1.data.incidence.moleculeComponentOfEdge
        (definition57CanonicalPairReorientBack
          (definition510BaseLabeledMolecule base) sigma pair).1.2 := by
  classical
  by_cases increasing :
      (definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            pair.1.1) <
        (definition510BaseLabeledMolecule base).labels
          ((definition510BaseLabeledMolecule base).data.incidence.lineOfEdge
            pair.1.2)
  · rw [definition57CanonicalPairReorientBack_val_pos pair increasing]
    exact distinct
  · rw [definition57CanonicalPairReorientBack_val_neg pair increasing]
    exact distinct.symm

/-- The Penrose possible-overlap carrier of a relabeled base is equivalent to
that of the base.

The underlying map is the orientation swap on canonical joinable pairs; the
component-distinctness condition rides along by the two lemmas above. -/
def definition510PossibleOverlapRelabelEquiv
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell) :
    Definition510PossibleOverlap base ≃
      Definition510PossibleOverlap
        (definition537RelabelFullOneLayerCMolecule admissible base) where
  toFun overlap :=
    ⟨definition57CanonicalPairReorient
        (definition510BaseLabeledMolecule base) sigma overlap.1,
      definition510PossibleOverlap_component_ne_reorient base overlap.1
        overlap.2⟩
  invFun overlap :=
    ⟨definition57CanonicalPairReorientBack
        (definition510BaseLabeledMolecule base) sigma overlap.1,
      definition510PossibleOverlap_component_ne_reorientBack base overlap.1
        overlap.2⟩
  left_inv overlap := by
    refine Subtype.ext ?_
    exact (definition57CanonicalPairPostcomposeLabelsEquiv
      (definition510BaseLabeledMolecule base) sigma).left_inv overlap.1
  right_inv overlap := by
    refine Subtype.ext ?_
    exact (definition57CanonicalPairPostcomposeLabelsEquiv
      (definition510BaseLabeledMolecule base) sigma).right_inv overlap.1

/-! ## Transport of the overlap schedule -/

/-- An overlap schedule transports along the carrier equivalence.

A schedule is a duplicate-free list of possible overlaps whose underlying finite
set is the prescribed one.  Mapping along an equivalence preserves duplicate
freeness, and the underlying set becomes the image of the prescribed set. -/
def definition510OverlapScheduleRelabel
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base))
    (schedule : Definition510OverlapSchedule base G) :
    Definition510OverlapSchedule
      (definition537RelabelFullOneLayerCMolecule admissible base)
      (G.image (definition510PossibleOverlapRelabelEquiv admissible base)) where
  orderedOverlaps :=
    schedule.orderedOverlaps.map
      (definition510PossibleOverlapRelabelEquiv admissible base)
  nodup :=
    schedule.nodup.map
      (definition510PossibleOverlapRelabelEquiv admissible base).injective
  toFinset_eq := by
    classical
    ext overlap
    constructor
    · intro member
      obtain ⟨source, source_mem, image_eq⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 member)
      refine Finset.mem_image.2 ⟨source, ?_, image_eq⟩
      rw [← schedule.toFinset_eq]
      exact List.mem_toFinset.2 source_mem
    · intro member
      obtain ⟨source, source_mem, image_eq⟩ := Finset.mem_image.1 member
      refine List.mem_toFinset.2 (List.mem_map.2 ⟨source, ?_, image_eq⟩)
      rw [← schedule.toFinset_eq] at source_mem
      exact List.mem_toFinset.1 source_mem

/-- Transport preserves the length of the schedule, so it enumerates the same
number of overlaps. -/
@[simp]
theorem definition510OverlapScheduleRelabel_length
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base))
    (schedule : Definition510OverlapSchedule base G) :
    (definition510OverlapScheduleRelabel admissible base G
      schedule).orderedOverlaps.length =
      schedule.orderedOverlaps.length :=
  List.length_map _

end

end Boltzmann.HardSphere
