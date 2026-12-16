module

public import Boltzmann.Molecule.Section14TreeClassRootSplit

/-! # Proposition 14.4: original branch carriers used in root grafting

An occupied branch retains every original identity of the chosen original
Definition 3.3 representative. An absent branch has one particle and one
free end, with no atoms or ports. The incoming fixed end of an occupied
branch is changed to a bond when the new root is attached.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GraftBranch
open Classical
noncomputable section

/-- Original atoms, or no atoms for an input leaf. -/
def Atom : Section14TreeBranchClass → Type
  | none => Empty
  | some ⟨_, treeClass⟩ => treeClass.out.1.data.incidence.Atom

/-- Original edges, or the single free input end. -/
def Edge : Section14TreeBranchClass → Type
  | none => Unit
  | some ⟨_, treeClass⟩ => treeClass.out.1.data.incidence.Edge

/-- Original ports, with no ports in an input leaf. -/
def Port : Section14TreeBranchClass → Type
  | none => Empty
  | some ⟨_, treeClass⟩ => treeClass.out.1.data.incidence.Port

/-- Original particles, including the one particle of an input leaf. -/
def Line : Section14TreeBranchClass → Type
  | none => Unit
  | some ⟨_, treeClass⟩ => treeClass.out.1.data.incidence.Line

instance instFintypeAtom (branch : Section14TreeBranchClass) : Fintype (Atom branch) := by
  cases branch with
  | none => exact inferInstanceAs (Fintype Empty)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact inferInstanceAs (Fintype treeClass.out.1.data.incidence.Atom)

instance instFintypeEdge (branch : Section14TreeBranchClass) : Fintype (Edge branch) := by
  cases branch with
  | none => exact inferInstanceAs (Fintype Unit)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact inferInstanceAs (Fintype treeClass.out.1.data.incidence.Edge)

instance instFintypePort (branch : Section14TreeBranchClass) : Fintype (Port branch) := by
  cases branch with
  | none => exact inferInstanceAs (Fintype Empty)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact inferInstanceAs (Fintype treeClass.out.1.data.incidence.Port)

instance instFintypeLine (branch : Section14TreeBranchClass) : Fintype (Line branch) := by
  cases branch with
  | none => exact inferInstanceAs (Fintype Unit)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact inferInstanceAs (Fintype treeClass.out.1.data.incidence.Line)

/-- The original C/O kind of each retained atom. -/
def atomKind : (branch : Section14TreeBranchClass) → Atom branch → AtomKind
  | none, atom => nomatch atom
  | some ⟨_, treeClass⟩, atom => treeClass.out.1.data.incidence.atomKind atom

/-- The original incoming root particle, or the input's unique particle. -/
def rootLine : (branch : Section14TreeBranchClass) → Line branch
  | none => ()
  | some ⟨_, treeClass⟩ => treeClass.out.1.section14RootLine treeClass.out.2.uniqueRoot

/-- The original incoming fixed root end, or the input's unique free end. -/
def rootEdge : (branch : Section14TreeBranchClass) → Edge branch
  | none => ()
  | some ⟨_, treeClass⟩ =>
      (treeClass.out.1.wellFormed.lineEndWellFormed.topEndOf
        (treeClass.out.1.section14RootLine treeClass.out.2.uniqueRoot)).val

/-- Attach the new root to the actual incoming edge. Only that fixed end
changes to a bond; all other original forms are retained. -/
def edgeForm : (branch : Section14TreeBranchClass) → Edge branch → EdgeForm
  | none, _ => .nonemptyEnd .free
  | some ⟨_, treeClass⟩, edge =>
      if edge = rootEdge (some ⟨_, treeClass⟩) then .bond
      else treeClass.out.1.data.incidence.edgeForm edge

/-- Original port-to-atom incidence. -/
def portAtom : (branch : Section14TreeBranchClass) → Port branch → Atom branch
  | none, port => nomatch port
  | some ⟨_, treeClass⟩, port => treeClass.out.1.data.incidence.portAtom port

/-- Original port-to-edge incidence. -/
def portEdge : (branch : Section14TreeBranchClass) → Port branch → Edge branch
  | none, port => nomatch port
  | some ⟨_, treeClass⟩, port => treeClass.out.1.data.incidence.portEdge port

/-- Original port side. -/
def portSide : (branch : Section14TreeBranchClass) → Port branch → Side
  | none, port => nomatch port
  | some ⟨_, treeClass⟩, port => treeClass.out.1.data.incidence.portSide port

/-- Original particle ownership, including the input's single end. -/
def lineOfEdge : (branch : Section14TreeBranchClass) → Edge branch → Line branch
  | none, _ => ()
  | some ⟨_, treeClass⟩, edge => treeClass.out.1.data.incidence.lineOfEdge edge

/-- The incoming edge retains its actual incoming particle. -/
theorem rootEdge_owner (branch : Section14TreeBranchClass) :
    lineOfEdge branch (rootEdge branch) = rootLine branch := by
  cases branch with
  | none => rfl
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact treeClass.out.1.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _

/-- No original fixed end survives inside a grafted branch. The new
whole-tree root top will be the only fixed end. -/
theorem edgeForm_ne_fixed (branch : Section14TreeBranchClass) (edge : Edge branch) :
    edgeForm branch edge ≠ .nonemptyEnd .fixed := by
  cases branch with
  | none => simp [edgeForm]
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      simp only [edgeForm]
      split_ifs with atRoot
      · simp
      · exact fun fixed => atRoot ((treeClass.out.2.fixedRootEnd edge).mp fixed)

/-- The retained atom count is exactly the original branch order. -/
theorem atom_card (branch : Section14TreeBranchClass) :
    Fintype.card (Atom branch) = section14TreeBranchOrder branch := by
  cases branch with
  | none => exact Fintype.card_empty
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact Identity.card.trans treeClass.out.2.atomCount

/-- Each branch retains its original order plus one particle, including
an absent child's explicit input particle. -/
theorem line_card (branch : Section14TreeBranchClass) :
    Fintype.card (Line branch) = section14TreeBranchOrder branch + 1 := by
  cases branch with
  | none => exact Fintype.card_unit
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact Identity.card.trans treeClass.out.2.particleCount

end
end Boltzmann.Molecule.Section14GraftBranch
