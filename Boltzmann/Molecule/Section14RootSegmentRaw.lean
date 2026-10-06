module

public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Molecule.Cutting.ToyCutLinePath

/-!
# The literal bond split in Section 14.3, Point 4

Only bonds in the maximal ov-segment of the supplied original fixed top
end are split. Each original bottom port gets a free end and each original
top port gets a fixed end. Every other original edge, including the root
end and empty ends, is retained. Atoms, ports, sides and links are unchanged.

This is the raw incidence for the paper's special regularization, before
actual serial-component relining. No molecule well-formedness or operator
identity is asserted by this constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

/-- Exactly the original bonds on the fixed root's maximal ov-segment. -/
def SplitAt (edge : M.Edge) : Prop :=
  M.edgeForm edge = .bond ∧ M.SameMaximalOvSegment root.1.1 edge

abbrev SplitBond := {edge : M.Edge // SplitAt root edge}
abbrev UnchangedEdge := {edge : M.Edge // ¬ SplitAt root edge}

/-- Distinct original bonds retain distinct copies on both original sides. -/
abbrev EdgeCarrier := UnchangedEdge root ⊕ (SplitBond root × Side)

def edgeNaming : EdgeCarrier root ≃ EdgeId (Nat.card (EdgeCarrier root)) := by
  letI : Fintype Side := ⟨{.bottom, .top}, by intro side; cases side <;> simp⟩
  exact (Finite.equivFin (EdgeCarrier root)).trans Identity.equivFin.symm

/-- Every target edge remembers the literal original edge it copies. -/
def originalEdge : EdgeCarrier root → M.Edge
  | .inl edge => edge.val
  | .inr copy => copy.1.val

def portTarget (port : M.Port) : EdgeCarrier root :=
  if split : SplitAt root (M.portEdge port) then
    .inr (⟨M.portEdge port, split⟩, M.portSide port)
  else .inl ⟨M.portEdge port, split⟩

/-- The original lower-side port is free; the upper-side port is fixed,
as in Figure 64. Untouched original edge forms remain literal. -/
def edgeForm : EdgeCarrier root → EdgeForm
  | .inl edge => M.edgeForm edge.val
  | .inr (_, .bottom) => .nonemptyEnd .free
  | .inr (_, .top) => .nonemptyEnd .fixed

/-- The paper's specific root-segment split, with preliminary old-line
ownership only. Complete connected lines are supplied by relining later. -/
def raw : RawIncidence where
  atomCount := M.atomCount
  edgeCount := Nat.card (EdgeCarrier root)
  portCount := M.portCount
  lineCount := M.lineCount
  linkCount := M.linkCount
  atomKind := M.atomKind
  edgeForm edge := edgeForm root ((edgeNaming root).symm edge)
  portEdge port := edgeNaming root (portTarget root port)
  portAtom := M.portAtom
  portSide := M.portSide
  lineOfEdge edge := M.lineOfEdge (originalEdge root ((edgeNaming root).symm edge))

theorem originalEdge_portTarget (port : M.Port) :
    originalEdge root (portTarget root port) = M.portEdge port := by
  unfold portTarget
  split_ifs <;> rfl

/-- The old line owner at each unchanged literal port is preserved before
relining, so original serial pairing can be reused. -/
theorem raw_lineOfPort (port : M.Port) :
    (raw root).lineOfEdge ((raw root).portEdge port) = M.lineOfEdge (M.portEdge port) := by
  change M.lineOfEdge (originalEdge root ((edgeNaming root).symm
    (edgeNaming root (portTarget root port)))) = _
  rw [Equiv.symm_apply_apply, originalEdge_portTarget]

/-- The fiber of an unchanged edge consists of its actual original ports. -/
theorem portTarget_unchanged_iff (port : M.Port) (edge : UnchangedEdge root) :
    portTarget root port = .inl edge ↔ M.portEdge port = edge.val := by
  unfold portTarget
  split_ifs with split
  · constructor
    · intro equal
      cases equal
    · intro equal
      exact False.elim (edge.property (equal ▸ split))
  · simp only [Sum.inl.injEq, Subtype.ext_iff]

/-- A split-copy fiber is the original bond's ports on that same side. -/
theorem portTarget_split_iff (port : M.Port) (edge : SplitBond root) (side : Side) :
    portTarget root port = .inr (edge, side) ↔
      M.portEdge port = edge.val ∧ M.portSide port = side := by
  unfold portTarget
  split_ifs with split
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
  · constructor
    · intro equal
      cases equal
    · rintro ⟨equal, _⟩
      exact False.elim (split (equal.symm ▸ edge.property))

end
end Boltzmann.Molecule.Section14RootSegment
