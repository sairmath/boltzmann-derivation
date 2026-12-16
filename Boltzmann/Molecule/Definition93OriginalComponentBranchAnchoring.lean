module

public import Boltzmann.Molecule.Definition93OriginalComponentThirtyThreeBFixedGeometry
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation

/-!
# Genuine branch anchoring on the original complete {33B} component


The existing fixed-port anchoring provider is reused through its
visibility-only public export. Its proof is neither copied nor modified.

Locked arXiv:2408.07818v3, Definition7.3/8.11, printed64--65/71, and
Proposition9.3(2), printed78--82. The actual canonical complete-component
geometry chooses original parent-top and child-bottom fixed ports. Genuine
serial-branch presentations place these SAME ports in slots0 and1, with
the actual parent bond retained at existential bottom/top slots.

No fixed shape, unique bond, no-empty condition or branch presentation is
supplied. No side, fixed flag, incidence or serial pairing is changed; no
source equality, measure transport, reflection or physical trace is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentBranchAnchoring

open RawIncidence.Definition73AtomBranchPresentation

/-- The actual complete {33B} C-component admits genuine presentations
with its original parent-fixed top in slot0 and child-fixed bottom in slot1,
and the original unique bond at literal existential bottom/top slots. -/
theorem exists_anchored_original_parent_child_presentations
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData
      source wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : (componentRestrictionData
      source wellFormed {component}).IsCMolecule)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7) :
    let target := componentRestrictionData
      source wellFormed {component}
    ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∃ fixedF fixedG : target.incidence.Port, ∃ parentSlot childSlot : Fin 2,
        F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
        target.incidence.ParentVia bond F G ∧
        (∀ edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
        target.incidence.portAtom fixedF = F ∧ target.incidence.portAtom fixedG = G ∧
        target.incidence.portSide fixedF = .top ∧
        target.incidence.portSide fixedG = .bottom ∧
        target.incidence.edgeForm (target.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
        target.incidence.edgeForm (target.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
        (presentations F).topPortAtSlot 0 = fixedF ∧
        (presentations G).bottomPortAtSlot 1 = fixedG ∧
        (presentations F).bottomEdgeAtSlot parentSlot = bond ∧
        (presentations G).topEdgeAtSlot childSlot = bond ∧
        (presentations F).topEdgeAtSlot 0 ≠ (presentations G).bottomEdgeAtSlot 1 ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1) := by
  classical
  let target := componentRestrictionData
    source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨F, G, bond, fixedF, fixedG, different, exhaustive, parent, uniqueBond,
      fixedFAtom, fixedGAtom, fixedFForm, fixedGForm, fixedFSide, fixedGSide,
      fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentThirtyThreeBFixedGeometry.exists_original_parent_bond_and_fixed_carrier
      source wellFormed component shape allC seven
  obtain ⟨firstPresentation, firstAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts
      F fixedF .top fixedFAtom fixedFSide 0
  obtain ⟨secondPresentation, secondAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts
      G fixedG .bottom fixedGAtom fixedGSide 1
  let base : target.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts atom).some
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update base F firstPresentation) G secondPresentation
  have atFirst : presentations F = firstPresentation := by
    dsimp only [presentations]
    rw [Function.update_of_ne different, Function.update_self]
  have atSecond : presentations G = secondPresentation :=
    Function.update_self G secondPresentation (Function.update base F firstPresentation)
  have firstRead : (presentations F).topPortAtSlot 0 = fixedF := by
    rw [atFirst]
    exact firstAnchor
  have secondRead : (presentations G).bottomPortAtSlot 1 = fixedG := by
    rw [atSecond]
    exact secondAnchor
  have firstEdge : (presentations F).topEdgeAtSlot 0 = target.incidence.portEdge fixedF :=
    congrArg target.incidence.portEdge firstRead
  have secondEdge : (presentations G).bottomEdgeAtSlot 1 = target.incidence.portEdge fixedG :=
    congrArg target.incidence.portEdge secondRead
  obtain ⟨parentSlot, parentRead, _parentUnique⟩ :=
    target.incidence.existsUnique_definition73ParentBottomSlot_of_parentVia
      targetWellFormed.linePathWellFormed presentations parent
  obtain ⟨childSlot, childRead, _childUnique⟩ :=
    target.incidence.existsUnique_definition73ChildTopSlot_of_parentVia
      targetWellFormed.linePathWellFormed presentations parent
  refine ⟨F, G, bond, presentations, fixedF, fixedG, parentSlot, childSlot,
    different, exhaustive, parent, uniqueBond, fixedFAtom, fixedGAtom,
    fixedFSide, fixedGSide, fixedFForm, fixedGForm, firstRead, secondRead,
    parentRead, childRead, ?_, ?_⟩
  · rw [firstEdge, secondEdge]
    exact fixedDifferent
  · intro edge
    rw [firstEdge, secondEdge]
    exact fixedCarrier edge

end Boltzmann.Molecule.OriginalComponentBranchAnchoring
