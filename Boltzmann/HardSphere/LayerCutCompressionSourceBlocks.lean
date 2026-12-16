module

public import Boltzmann.HardSphere.LayerCutOccurrenceFibers
public import Boltzmann.HardSphere.LayerCutEmptyOccurrences
public import Boltzmann.Molecule.LayerTraversalGapBoundary

/-!
# Actual compression runs expose original consecutive layer subwalks

Every original atom on a recovered owner has its genuine physical-layer
occurrence. The complete owner-fiber inverse therefore turns an actual
compression run's empty interior into absence of original intermediate
atoms. A single certified original traversal then supplies both full
nonempty layer filters, and the exact gap-boundary theorem constructs
their common original parent edge and complete aligned edge slices.

Source: Definition 3.1(2),(5c), pages 25--27; Definition 3.18, pages
31--32; and the merge preceding (5.88), pages 57--58. No original bridge,
source subwalk, target endpoint name or complete reassembly is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (owner : Equation588PushoutLine
  (layerCutExactRegularSequence parameters ell M representative))
variable (run : Equation588MaximalEmptyRunCompression
  (layerCutExactRegularSequence parameters ell M representative) owner)

/-- Actual empty intermediate occurrences exclude every original atom
on that same recovered raw line at a strictly intermediate physical layer. -/
theorem layerCutCompression_noIntermediateAtom
    (atom : M.data.incidence.Atom)
    (onLine : M.data.incidence.AtomOnLine atom
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner)) :
    ¬ ((layerCutTaggedLineEquivOccurrence parameters ell M representative run.lower.1).1.1 <
          (M.data.layers.atomLayer atom).1 ∧
      (M.data.layers.atomLayer atom).1 <
        (layerCutTaggedLineEquivOccurrence parameters ell M representative run.upper.1).1.1) := by
  intro inside
  let original : {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative owner} :=
    ⟨⟨M.data.layers.atomLayer atom,
      M.data.exactLayerLineOfAtomOnLine M.wellFormed (M.data.layers.atomLayer atom)
        atom rfl (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner)
        onLine⟩, rfl⟩
  let middle := (layerCutOwnerOccurrenceEquiv parameters ell M representative owner).symm original
  have middleIndex : middle.1.1.1 = (M.data.layers.atomLayer atom).1 :=
    layerCutOwnerOccurrenceEquiv_symm_layer parameters ell M representative owner original
  have middleExact : layerCutTaggedLineEquivOccurrence parameters ell M representative middle.1 =
      original.1 :=
    congrArg Subtype.val
      ((layerCutOwnerOccurrenceEquiv parameters ell M representative owner).apply_symm_apply original)
  have lowerLt : run.lower.1.1.1 < middle.1.1.1 := by
    rw [middleIndex]
    exact inside.1
  have upperLt : middle.1.1.1 < run.upper.1.1.1 := by
    rw [middleIndex]
    exact inside.2
  have empty := (layerCutOccurrence_empty_iff parameters ell M representative middle).mp
    (run.interior_empty middle lowerLt upperLt)
  rw [middleExact] at empty
  exact empty ⟨atom, (M.data.layers.mem_atomsAt _ atom).mpr rfl, onLine⟩

/-- Both nonempty endpoints of an actual compression run have complete
original layer subwalks sharing one actual parent bond. The full original
line, exact filters, aligned slices, nodup and raw owners are all supplied. -/
theorem layerCutCompression_exists_sourceBlocks :
    let line := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
    let lowerLayer := (layerCutTaggedLineEquivOccurrence parameters ell M representative run.lower.1).1
    let upperLayer := (layerCutTaggedLineEquivOccurrence parameters ell M representative run.upper.1).1
    ∃ (wholeStart : M.data.incidence.Atom)
        (whole : M.data.incidence.LineTraversal
          (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 wholeStart
          (M.wellFormed.lineEndWellFormed.topEndOf line).1)
        (before after : List M.data.incidence.Atom)
        (lowerEdge bridge upperEdge : M.data.incidence.Edge)
        (lowerStart upperStart : M.data.incidence.Atom)
        (lowerWalk : M.data.incidence.LineTraversal lowerEdge lowerStart bridge)
        (upperWalk : M.data.incidence.LineTraversal bridge upperStart upperEdge),
      whole.edges.Nodup ∧ whole.atoms.Nodup ∧
      whole.edges.toFinset = M.data.incidence.edgesOfLine line ∧
      whole.atoms = before ++ lowerWalk.atoms ++ upperWalk.atoms ++ after ∧
      lowerWalk.atoms = whole.atoms.filter
        (fun atom => decide (M.data.layers.atomLayer atom = lowerLayer)) ∧
      upperWalk.atoms = whole.atoms.filter
        (fun atom => decide (M.data.layers.atomLayer atom = upperLayer)) ∧
      lowerWalk.edges = (whole.edges.drop before.length).take (lowerWalk.atoms.length + 1) ∧
      upperWalk.edges = (whole.edges.drop (before.length + lowerWalk.atoms.length)).take
        (upperWalk.atoms.length + 1) ∧
      lowerWalk.edges.Nodup ∧ lowerWalk.atoms.Nodup ∧
      upperWalk.edges.Nodup ∧ upperWalk.atoms.Nodup ∧
      M.data.incidence.lineOfEdge lowerEdge = line ∧
      M.data.incidence.lineOfEdge bridge = line ∧
      M.data.incidence.ParentVia bridge upperStart
        (RawIncidence.LineTraversal.terminalAtom lowerWalk) := by
  let line := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
  let lowerLayer := (layerCutTaggedLineEquivOccurrence parameters ell M representative run.lower.1).1
  let upperLayer := (layerCutTaggedLineEquivOccurrence parameters ell M representative run.upper.1).1
  have lowerIncident : M.data.incidence.LineIntersectsAtomSet
      (M.data.layers.atomsAt lowerLayer) line := by
    have incident := (layerCutOccurrence_not_empty_iff
      parameters ell M representative run.lower).mp run.lower_nonempty
    rw [layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner run.lower]
      at incident
    exact incident
  have upperIncident : M.data.incidence.LineIntersectsAtomSet
      (M.data.layers.atomsAt upperLayer) line := by
    have incident := (layerCutOccurrence_not_empty_iff
      parameters ell M representative run.upper).mp run.upper_nonempty
    rw [layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner run.upper]
      at incident
    exact incident
  obtain ⟨wholeStart, whole, wholeEdgeNodup, wholeAtomNodup, wholeEdges, lowerNonempty⟩ :=
    M.data.exists_traversal_of_layer_intersects M.wellFormed lowerLayer line lowerIncident
  have upperNonempty : whole.atoms.filter
      (fun atom => decide (M.data.layers.atomLayer atom = upperLayer)) ≠ [] := by
    obtain ⟨atom, member, onLine⟩ := upperIncident
    have wholeMember : atom ∈ whole.atoms := List.mem_toFinset.mp
      (M.data.incidence.atomsOnLine_subset_traversal_atoms M.wellFormed.linePathWellFormed
        line whole wholeEdges ((M.data.incidence.mem_atomsOnLine line atom).mpr onLine))
    have inFilter : atom ∈ whole.atoms.filter
        (fun current => decide (M.data.layers.atomLayer current = upperLayer)) := List.mem_filter.mpr
      ⟨wholeMember, decide_eq_true ((M.data.layers.mem_atomsAt upperLayer atom).mp member)⟩
    intro empty
    rw [empty] at inFilter
    exact List.not_mem_nil inFilter
  have gapEmpty : ∀ atom ∈ whole.atoms,
      ¬ (lowerLayer.1 < (M.data.layers.atomLayer atom).1 ∧
        (M.data.layers.atomLayer atom).1 < upperLayer.1) := by
    intro atom member
    exact layerCutCompression_noIntermediateAtom parameters ell M representative owner run atom
      (whole.atomOnLine_of_mem_atoms (M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line) member)
  obtain ⟨before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
      lowerWalk, upperWalk, split, lowerAtoms, upperAtoms, lowerEdges, upperEdges,
      parentVia, _, _⟩ :=
    whole.exists_layerGapSubtraversals M.data.layers M.wellFormed.parentLayersMonotone
      lowerLayer upperLayer run.lower_lt_upper lowerNonempty upperNonempty gapEmpty
  have lowerEdgeMember : lowerEdge ∈ whole.edges := by
    apply List.mem_of_mem_drop
    apply List.mem_of_mem_take
    rw [← lowerEdges]
    exact lowerWalk.incoming_mem_edges
  have lowerOwner : M.data.incidence.lineOfEdge lowerEdge = line :=
    whole.lineOfEdge_eq_of_mem_edges (M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line)
      lowerEdgeMember
  refine ⟨wholeStart, whole, before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
    lowerWalk, upperWalk, wholeEdgeNodup, wholeAtomNodup, wholeEdges, split,
    lowerAtoms, upperAtoms, lowerEdges, upperEdges, ?_, ?_, ?_, ?_, lowerOwner,
    lowerWalk.lineOfEdge_eq_of_mem_edges lowerOwner lowerWalk.top_mem_edges, parentVia⟩
  · rw [lowerEdges]
    exact wholeEdgeNodup.drop.take
  · rw [lowerAtoms]
    exact wholeAtomNodup.filter _
  · rw [upperEdges]
    exact wholeEdgeNodup.drop.take
  · rw [upperAtoms]
    exact wholeAtomNodup.filter _

end

end Boltzmann.HardSphere
