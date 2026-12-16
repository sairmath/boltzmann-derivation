module

public import Boltzmann.Molecule.Section14GraftBranchCarriers
public import Mathlib.Data.Fintype.Sigma

/-! # Proposition 14.4: literal root graft on two original tree branches

Add one C/O root and its four ports, retain both original branch carriers,
and add the two root top edges. The two incoming branch particles stay
distinct. No well-formedness or surjectivity certificate is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass)

/-- A new root followed by the two original atom carriers. -/
abbrev Atom := Unit ⊕ (Σ slot : Fin 2, Section14GraftBranch.Atom (branches slot))

/-- Two new top ends followed by the original incoming/internal edges. -/
abbrev Edge := Fin 2 ⊕ (Σ slot : Fin 2, Section14GraftBranch.Edge (branches slot))

/-- Four new root ports followed by the original branch ports.
False denotes the bottom side and true the top side. -/
abbrev Port := (Bool × Fin 2) ⊕ (Σ slot : Fin 2, Section14GraftBranch.Port (branches slot))

/-- All original branch particles remain distinct. -/
abbrev Line := Σ slot : Fin 2, Section14GraftBranch.Line (branches slot)

private def names (kind : CarrierKind) (α : Type) [Fintype α] :
    α ≃ Identity kind (Fintype.card α) := (Fintype.equivFin α).trans Identity.equivFin.symm

/-- Exact finite naming of the root and original atoms. -/
def atomEquiv := names .atom (Atom branches)

/-- Exact finite naming of the new top and original branch edges. -/
def edgeEquiv := names .edge (Edge branches)

/-- Exact finite naming of all new and original ports. -/
def portEquiv := names .port (Port branches)

/-- Exact finite naming of all original branch particles. -/
def lineEquiv := names .line (Line branches)

/-- Root and retained original C/O kinds. -/
def atomKind (kind : AtomKind) : Atom branches → AtomKind
  | .inl _ => kind
  | .inr ⟨slot, atom⟩ => Section14GraftBranch.atomKind (branches slot) atom

/-- The first root top is fixed, the second is free; each branch restores
its entering bond, or supplies its free input end in the absent case. -/
def edgeForm : Edge branches → EdgeForm
  | .inl slot => .nonemptyEnd (if slot = 0 then .fixed else .free)
  | .inr ⟨slot, edge⟩ => Section14GraftBranch.edgeForm (branches slot) edge

/-- Root ports are based at the new root; original port atoms are unchanged. -/
def portAtom : Port branches → Atom branches
  | .inl _ => .inl ()
  | .inr ⟨slot, port⟩ => .inr ⟨slot, Section14GraftBranch.portAtom (branches slot) port⟩

/-- Bottom root ports use the actual incoming branch edges. -/
def portEdge : Port branches → Edge branches
  | .inl (false, slot) => .inr ⟨slot, Section14GraftBranch.rootEdge (branches slot)⟩
  | .inl (true, slot) => .inl slot
  | .inr ⟨slot, port⟩ => .inr ⟨slot, Section14GraftBranch.portEdge (branches slot) port⟩

/-- Every port has its literal original side, including the four new root ports. -/
def portSide : Port branches → Side
  | .inl (false, _) => .bottom
  | .inl (true, _) => .top
  | .inr ⟨slot, port⟩ => Section14GraftBranch.portSide (branches slot) port

/-- Each new top continues the corresponding original incoming particle. -/
def lineOfEdge : Edge branches → Line branches
  | .inl slot => ⟨slot, Section14GraftBranch.rootLine (branches slot)⟩
  | .inr ⟨slot, edge⟩ => ⟨slot, Section14GraftBranch.lineOfEdge (branches slot) edge⟩

/-- The actual original finite raw incidence obtained by attaching a C/O
root to the two chosen original branches. Initial links are absent. -/
def incidence (kind : AtomKind) : RawIncidence where
  atomCount := Fintype.card (Atom branches)
  edgeCount := Fintype.card (Edge branches)
  portCount := Fintype.card (Port branches)
  lineCount := Fintype.card (Line branches)
  linkCount := 0
  atomKind atom := atomKind branches kind ((atomEquiv branches).symm atom)
  edgeForm edge := edgeForm branches ((edgeEquiv branches).symm edge)
  portAtom port := atomEquiv branches (portAtom branches ((portEquiv branches).symm port))
  portEdge port := edgeEquiv branches (portEdge branches ((portEquiv branches).symm port))
  portSide port := portSide branches ((portEquiv branches).symm port)
  lineOfEdge edge := lineEquiv branches (lineOfEdge branches ((edgeEquiv branches).symm edge))

/-- Actual atom count of the graft, with no realization/count premise. -/
theorem atomCount (kind : AtomKind) :
    (incidence branches kind).atomCount =
      1 + section14TreeBranchOrder (branches 0) + section14TreeBranchOrder (branches 1) := by
  change Fintype.card (Atom branches) = _
  simp only [Atom, Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit,
    Section14GraftBranch.atom_card, Fin.sum_univ_two]
  omega

/-- The graft has exactly one more particle than atom. -/
theorem lineCount (kind : AtomKind) :
    (incidence branches kind).lineCount = (incidence branches kind).atomCount + 1 := by
  rw [atomCount]
  change Fintype.card (Line branches) = _
  simp only [Line, Fintype.card_sigma, Section14GraftBranch.line_card, Fin.sum_univ_two]
  omega

/-- Primitive atom-kind reader through the exact original finite naming. -/
@[simp] theorem atomKind_read (kind : AtomKind) (atom : Atom branches) :
    (incidence branches kind).atomKind (atomEquiv branches atom) = atomKind branches kind atom := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- Primitive edge-form reader through the exact original finite naming. -/
@[simp] theorem edgeForm_read (kind : AtomKind) (edge : Edge branches) :
    (incidence branches kind).edgeForm (edgeEquiv branches edge) = edgeForm branches edge := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- Primitive port-atom reader through the exact original finite naming. -/
@[simp] theorem portAtom_read (kind : AtomKind) (port : Port branches) :
    (incidence branches kind).portAtom (portEquiv branches port) = atomEquiv branches (portAtom branches port) := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- Primitive port-edge reader through the exact original finite naming. -/
@[simp] theorem portEdge_read (kind : AtomKind) (port : Port branches) :
    (incidence branches kind).portEdge (portEquiv branches port) = edgeEquiv branches (portEdge branches port) := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- Primitive port-side reader through the exact original finite naming. -/
@[simp] theorem portSide_read (kind : AtomKind) (port : Port branches) :
    (incidence branches kind).portSide (portEquiv branches port) = portSide branches port := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- Primitive edge-owner reader through the exact original finite naming. -/
@[simp] theorem lineOfEdge_read (kind : AtomKind) (edge : Edge branches) :
    (incidence branches kind).lineOfEdge (edgeEquiv branches edge) = lineEquiv branches (lineOfEdge branches edge) := by
  simp only [incidence, Equiv.symm_apply_apply]

/-- The whole raw graft has exactly the paper's one fixed root top. -/
theorem fixedEnd_iff (kind : AtomKind) (edge : (incidence branches kind).Edge) :
    (incidence branches kind).edgeForm edge = .nonemptyEnd .fixed ↔ edge = edgeEquiv branches (.inl 0) := by
  obtain ⟨edge, rfl⟩ := (edgeEquiv branches).surjective edge
  rw [edgeForm_read]
  change edgeForm branches edge = .nonemptyEnd .fixed ↔
    edgeEquiv branches edge = edgeEquiv branches (.inl 0)
  rw [(edgeEquiv branches).injective.eq_iff]
  cases edge with
  | inl slot =>
      simp only [edgeForm, Sum.inl.injEq]
      split_ifs with first
      · exact ⟨fun _ => first, fun _ => rfl⟩
      · simp [first]
  | inr branch =>
      obtain ⟨slot, edge⟩ := branch
      exact iff_of_false (Section14GraftBranch.edgeForm_ne_fixed _ _) (by simp)

end
end Boltzmann.Molecule.Section14Graft
