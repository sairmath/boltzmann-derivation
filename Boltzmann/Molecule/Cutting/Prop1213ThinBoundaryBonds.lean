module

public import Boltzmann.Molecule.Cutting.Remark105

/-!
# A particle line crosses a thin boundary through at most one bond

Read the original certified bottom-to-top edge order. If one crossing bond
precedes another, the parent of the first lies at or below the child of the
second along the actual parent chain. Original thin order contradicts
their being on opposite sides of the same boundary. This proves bond
identity from line identity without a boundary-injectivity certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} (R : data.Refinement)

private theorem chain_order
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {P : M.Atom → Prop} {a b : M.Atom}
    (chain : Relation.ReflTransGen (fun a b => M.Parent a b ∧ P a ∧ P b) a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step.1) ih

private theorem parent_bottom_edge
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed) (e : M.BondEdge) :
    M.R105BottomEdge (hbond.parentAtom e) e.val := by
  obtain ⟨p, atom, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp (hbond.parentVia_endpoints e).2.1
  have bottom := (M.mem_bottomPortsAt _ p).mpr ⟨atom, side⟩
  obtain ⟨upper, serial⟩ := path.exists_serialAt_portEdge bottom
  exact ⟨upper, edge ▸ serial⟩

private theorem parent_le_child_of_precedes
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (e f : M.BondEdge) (before : M.EdgePrecedes e.val f.val) :
    (R.thinLayer (hbond.parentAtom e)).Le (R.thinLayer (hbond.childAtom f)) := by
  cases before with
  | single next =>
      obtain ⟨a, serial⟩ := next
      have parentEq : a = hbond.parentAtom e :=
        hbond.eq_parentAtom_of_parentVia ⟨e.property, serial.1, (hbond.parentVia_endpoints e).2.2⟩
      have childEq : a = hbond.childAtom f :=
        hbond.eq_childAtom_of_parentVia ⟨f.property, (hbond.parentVia_endpoints f).2.1, serial.2.1⟩
      rw [← parentEq, ← childEq]
      exact ThinLayer.le_refl _
  | @tail middle _ before next =>
      obtain ⟨a, serial⟩ := next
      have childEq : a = hbond.childAtom f :=
        hbond.eq_childAtom_of_parentVia ⟨f.property, (hbond.parentVia_endpoints f).2.1, serial.2.1⟩
      have order := chain_order R ordered
        (M.r105ParentChain_of_edgePrecedes path (parent_bottom_edge path hbond e) ⟨f.val, serial⟩ rfl before)
      rwa [childEq] at order

/-- Among original bonds crossing a fixed thin boundary in the parent
orientation, the original particle-line owner determines the bond. -/
theorem q1213_thin_boundary_bond_line_injective
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (boundary : ThinLayer data.bounds) (e f : M.BondEdge)
    (eHigh : boundary.Le (R.thinLayer (hbond.parentAtom e)))
    (eLow : (R.thinLayer (hbond.childAtom e)).Lt boundary)
    (fHigh : boundary.Le (R.thinLayer (hbond.parentAtom f)))
    (fLow : (R.thinLayer (hbond.childAtom f)).Lt boundary)
    (sameLine : M.lineOfEdge e.val = M.lineOfEdge f.val) : e = f := by
  by_contra different
  have distinct : e.val ≠ f.val := fun eq => different (Subtype.ext eq)
  rcases path.edgePrecedes_total_of_same_line sameLine distinct with before | before
  · have le := ThinLayer.le_trans eHigh (parent_le_child_of_precedes R path hbond ordered e f before)
    exact ThinLayer.lt_irrefl boundary (ThinLayer.lt_of_le_of_lt le fLow)
  · have le := ThinLayer.le_trans fHigh (parent_le_child_of_precedes R path hbond ordered f e before)
    exact ThinLayer.lt_irrefl boundary (ThinLayer.lt_of_le_of_lt le eLow)

end Boltzmann.Molecule.RawIncidence
