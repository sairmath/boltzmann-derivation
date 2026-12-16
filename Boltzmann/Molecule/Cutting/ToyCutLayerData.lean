module

public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Layer data from the actual ends of split serial lines

Definition 8.3 retains atom layers but does not prescribe a new numerical
lifespan for an end created by cutting a bond. The intended cut instance
retains the old end's layer and assigns a newly created end the layer of its
incident atom. This file supplies the endpoint-based construction used by
that instance. It uses the actual bottom and top ends of each new line,
including an empty line's single edge; it does not reuse the old line carrier.

Well-formedness follows from parent-layer monotonicity and the two local
endpoint inequalities. Complete original traversals propagate those local
inequalities to every atom of the new line. No whole-line lifespan conclusion
is an input, and no condition is imposed on the lifespan of an empty line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

/-- Assign line lifespans by their actual unique ends. The arguments permit
inherited old-end values and incident-atom values for new cut ends. -/
def toyCutEndpointLayers (M : RawIncidence) (ends : M.LineEndWellFormed)
    (bounds : LayerBounds) (atomLayer : M.Atom → AtomLayer bounds)
    (bottomLayer : M.BottomEnd → AtomLayer bounds)
    (topLayer : M.TopEnd → FinishLayer bounds) : LayerData M where
  bounds := bounds
  atomLayer := atomLayer
  startLayer line := bottomLayer (ends.bottomEndOf line)
  finishLayer line := topLayer (ends.topEndOf line)

/-- Reading the new start layer at an actual bottom end recovers precisely
the supplied endpoint value, including retained empty ends. -/
@[simp] theorem toyCutEndpointLayers_startLayerOfBottomEnd (M : RawIncidence)
    (ends : M.LineEndWellFormed) (bounds : LayerBounds)
    (atomLayer : M.Atom → AtomLayer bounds)
    (bottomLayer : M.BottomEnd → AtomLayer bounds)
    (topLayer : M.TopEnd → FinishLayer bounds) (edge : M.BottomEnd) :
    (M.toyCutEndpointLayers ends bounds atomLayer bottomLayer topLayer).startLayerOfBottomEnd
      edge = bottomLayer edge := by
  simp [toyCutEndpointLayers, LayerData.startLayerOfBottomEnd]

/-- Reading the new finish layer at an actual top end recovers its supplied
endpoint value; no new root status is inferred. -/
@[simp] theorem toyCutEndpointLayers_finishLayerOfTopEnd (M : RawIncidence)
    (ends : M.LineEndWellFormed) (bounds : LayerBounds)
    (atomLayer : M.Atom → AtomLayer bounds)
    (bottomLayer : M.BottomEnd → AtomLayer bounds)
    (topLayer : M.TopEnd → FinishLayer bounds) (edge : M.TopEnd) :
    (M.toyCutEndpointLayers ends bounds atomLayer bottomLayer topLayer).finishLayerOfTopEnd
      edge = topLayer edge := by
  simp [toyCutEndpointLayers, LayerData.finishLayerOfTopEnd]

private theorem atomLayer_le_of_ancestor (M : RawIncidence)
    (bounds : LayerBounds) (atomLayer : M.Atom → AtomLayer bounds)
    (hparent : ∀ {parent child : M.Atom}, M.Parent parent child →
      (atomLayer child).val ≤ (atomLayer parent).val)
    {ancestor descendant : M.Atom} (h : M.IsAncestor ancestor descendant) :
    (atomLayer descendant).val ≤ (atomLayer ancestor).val := by
  rcases (M.isAncestor_iff_eq_or_precedes ancestor descendant).mp h with eq | hprec
  · exact eq ▸ le_rfl
  · clear h
    induction hprec using Relation.TransGen.trans_induction_on with
    | single parent => exact hparent parent
    | trans _ _ first second => exact second.trans first

/-- Actual complete line paths promote local boundary layer inequalities to
the original `LayerData.WellFormed` certificate. Empty lines are retained and
need no incident-atom inequalities. -/
theorem toyCutEndpointLayers_wellFormed (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bounds : LayerBounds)
    (atomLayer : M.Atom → AtomLayer bounds)
    (bottomLayer : M.BottomEnd → AtomLayer bounds)
    (topLayer : M.TopEnd → FinishLayer bounds)
    (hparent : ∀ {parent child : M.Atom}, M.Parent parent child →
      (atomLayer child).val ≤ (atomLayer parent).val)
    (hbottom : ∀ (edge : M.BottomEnd) (atom : M.Atom),
      M.EdgeAtAtomOnSide atom .bottom edge.val →
        (bottomLayer edge).val ≤ (atomLayer atom).val)
    (htop : ∀ (edge : M.TopEnd) (atom : M.Atom),
      M.EdgeAtAtomOnSide atom .top edge.val →
        (topLayer edge).Contains (atomLayer atom)) :
    (M.toyCutEndpointLayers hpath.lineEnds bounds atomLayer bottomLayer topLayer).WellFormed := by
  classical
  refine ⟨fun {_ _} hp => hparent hp, ?_⟩
  intro atom line hatom
  change (bottomLayer (hpath.lineEnds.bottomEndOf line)).val ≤ (atomLayer atom).val ∧
    (topLayer (hpath.lineEnds.topEndOf line)).Contains (atomLayer atom)
  have hmember : atom ∈ M.atomsOnLine line := (M.mem_atomsOnLine line atom).mpr hatom
  rcases hpath.formsPath line with empty | nonempty
  · rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty.1] at hmember
    exact False.elim (Finset.notMem_empty atom hmember)
  · obtain ⟨_, _, start, walk, _, _, hcomplete⟩ := nonempty
    have hwalk : atom ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hcomplete hmember)
    refine ⟨(hbottom _ start walk.edgeAtAtomOnSide_incoming).trans ?_, ?_⟩
    · exact M.atomLayer_le_of_ancestor bounds atomLayer hparent
        (walk.isAncestor_start_of_mem_atoms hwalk)
    · rw [FinishLayer.contains_iff_le_endpointIndex]
      exact (M.atomLayer_le_of_ancestor bounds atomLayer hparent
        (walk.lastAtom_isAncestor_of_mem_atoms hwalk)).trans
          ((FinishLayer.contains_iff_le_endpointIndex _ _).mp
            (htop _ walk.lastAtom walk.edgeAtAtomOnSide_top_lastAtom))

end RawIncidence
end

end Boltzmann.Molecule
