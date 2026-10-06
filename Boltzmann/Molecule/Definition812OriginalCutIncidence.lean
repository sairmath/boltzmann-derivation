module

public import Boltzmann.Molecule.Definition812OriginalPortBridge
public import Boltzmann.Molecule.Definition812OriginalBondOutput

/-!
# Ordered cut incidence on literal original bond ports

The exact source-port equivalence transports the independently constructed
ordered cut incidence to the literal `OriginalBondPort segment` subtype of
`M.Port`. Surjectivity and the three end-edge one-port conclusions are
derived from the proved ordered fibers and the proved source equivalence.
Original atom and side identities are retained, not assumed.

This NEW incidence map is not the original bond-to-nonfixed-output phase
label map. In particular it can send an unselected atom's bottom port to a
fixed copy although the nearest-anchor label of that original bond names
the free copy. No commuting square between those two maps is asserted.
The original O factors and chain measure bridge are still needed to compare
their phase assignments. Inherited-end ports and global molecule assembly
also remain outside this bond-associated block.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutIncidence

open Definition812OrderedCut
open OriginalPortBridge

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (segment : M.OvSegment) (hmax : segment.IsMaximal)
variable (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
variable (selection : Finset M.Atom)
variable (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)

/-- The independent ordered edge block evaluated at the actual selected
original atom coordinates. Fixed copies remain distinct from nonfixed edges. -/
abbrev OriginalBondCutEdge :=
  Incidence.CutEdge
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)

/-- The new cut incidence on the SAME literal original source-port subtype.
This is not an assertion that the original edge identity survives the cut. -/
def originalBondCutPortEdge (port : OriginalBondPort segment) :
    OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected :=
  Incidence.portEdge
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
    ((orderedOriginalBondPortEquiv hpath segment).symm port)

/-- On an exactly identified original port, the new incidence is exactly
the independently defined ordered incidence, with no extra port premise. -/
theorem originalBondCutPortEdge_apply_ordered
    (port : Incidence.OrderedPort (bondEdgesHighToLow segment).length) :
    originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected
      (orderedOriginalBondPortEquiv hpath segment port) =
      Incidence.portEdge
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
        (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
        port := by
  simp only [originalBondCutPortEdge, Equiv.symm_apply_apply]

/-- Every independent cut-edge identity has a literal ORIGINAL source port. -/
theorem originalBondCutPortEdge_surjective :
    Function.Surjective
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected) := by
  intro edge
  obtain ⟨port, incident⟩ := Incidence.portEdge_surjective
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
    edge
  refine ⟨orderedOriginalBondPortEquiv hpath segment port, ?_⟩
  rw [originalBondCutPortEdge_apply_ordered]
  exact incident

/-- Transport changes incidence labels, not the original source atom or side. -/
theorem originalBondCutPort_original_coordinates (port : OriginalBondPort segment) :
    ((orderedOriginalBondPortEquiv hpath segment).symm port).val.2 = M.portSide port.val ∧
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
      ((orderedOriginalBondPortEquiv hpath segment).symm port).val.1).val =
        M.portAtom port.val :=
  ⟨orderedOriginalBondPortEquiv_symm_side hpath segment port,
    orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms port⟩

private theorem transported_fiber_iff {X Y Z : Type*} (coordinate : X ≃ Y)
    (incidence : X → Z) (edge : Z) (source : X)
    (fiber : ∀ port, incidence port = edge ↔ port = source) (port : Y) :
    incidence (coordinate.symm port) = edge ↔ port = coordinate source := by
  rw [fiber]
  constructor
  · intro same
    simpa only [Equiv.apply_symm_apply] using congrArg coordinate same
  · rintro rfl
    exact coordinate.symm_apply_apply source

/-- The fixed-copy fiber contains exactly its constructed ORIGINAL port. -/
theorem originalBondCutPortEdge_eq_fixed_iff
    (fixed : Incidence.FixedCopy
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection))
    (port : OriginalBondPort segment) :
    originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inr fixed ↔
      port = orderedOriginalBondPortEquiv hpath segment
        (Incidence.fixedCopyPort
          (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
          (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
          fixed) := by
  exact transported_fiber_iff (orderedOriginalBondPortEquiv hpath segment)
    _ _ _ (Incidence.portEdge_eq_fixed_iff _ _ fixed) port

/-- The top-boundary fiber contains exactly its actual minimum-selected
atom's ORIGINAL top port, when that boundary exists. -/
theorem originalBondCutPortEdge_eq_topBoundary_iff
    (boundary : TopBoundary
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected))
    (port : OriginalBondPort segment) :
    originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inl (Sum.inr (Sum.inl boundary)) ↔
      port = orderedOriginalBondPortEquiv hpath segment
        (Incidence.topPort
          (anchor
            (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
            (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected))
          boundary.property) := by
  exact transported_fiber_iff (orderedOriginalBondPortEquiv hpath segment)
    _ _ _ (Incidence.portEdge_eq_topBoundary_iff _ _ boundary) port

/-- The simple-pair free fiber contains exactly the unselected internal
atom's ORIGINAL top port. -/
theorem originalBondCutPortEdge_eq_internalFree_iff
    (internal : InternalUnselected
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection))
    (port : OriginalBondPort segment) :
    originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inl (Sum.inr (Sum.inr internal)) ↔
      port = orderedOriginalBondPortEquiv hpath segment
        (Incidence.topPort internal.val internal.property.1) := by
  exact transported_fiber_iff (orderedOriginalBondPortEquiv hpath segment)
    _ _ _ (Incidence.portEdge_eq_internal_iff _ _ internal) port

/-- A fixed-copy edge has exactly one literal original port, not merely
one ordered-coordinate preimage or an assumed arity certificate. -/
theorem originalBondCut_fixed_exactly_one_port
    (fixed : Incidence.FixedCopy
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    ∃! port : OriginalBondPort segment,
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inr fixed := by
  let source := orderedOriginalBondPortEquiv hpath segment
    (Incidence.fixedCopyPort
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
      fixed)
  refine ⟨source, ?_, ?_⟩
  · exact (originalBondCutPortEdge_eq_fixed_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected fixed source).mpr rfl
  · intro port incident
    exact (originalBondCutPortEdge_eq_fixed_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected fixed port).mp incident

/-- A top-boundary edge has exactly one literal original port. -/
theorem originalBondCut_topBoundary_exactly_one_port
    (boundary : TopBoundary
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)) :
    ∃! port : OriginalBondPort segment,
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inl (Sum.inr (Sum.inl boundary)) := by
  let source := orderedOriginalBondPortEquiv hpath segment
    (Incidence.topPort
      (anchor
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
        (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected))
      boundary.property)
  refine ⟨source, ?_, ?_⟩
  · exact (originalBondCutPortEdge_eq_topBoundary_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected boundary source).mpr rfl
  · intro port incident
    exact (originalBondCutPortEdge_eq_topBoundary_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected boundary port).mp incident

/-- An internal simple-pair free edge has exactly one literal original port. -/
theorem originalBondCut_internalFree_exactly_one_port
    (internal : InternalUnselected
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    ∃! port : OriginalBondPort segment,
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port =
        Sum.inl (Sum.inr (Sum.inr internal)) := by
  let source := orderedOriginalBondPortEquiv hpath segment
    (Incidence.topPort internal.val internal.property.1)
  refine ⟨source, ?_, ?_⟩
  · exact (originalBondCutPortEdge_eq_internalFree_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected internal source).mpr rfl
  · intro port incident
    exact (originalBondCutPortEdge_eq_internalFree_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected internal port).mp incident

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutIncidence
