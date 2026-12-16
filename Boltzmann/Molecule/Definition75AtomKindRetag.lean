module

public import Boltzmann.Molecule.Definition75SmallestOAtomRemovalBoundary

/-!
# Proposition 7.5: structural atom-kind retagging

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module isolates one exact representation bridge needed by the
collision-atom branch.  It changes only the kind of the current source atom
to `O`; all finite carriers, incidence maps, layers, and initial links remain
literal. The subsequent kind-neutral removal wrapper retains the original
kind separately on its input.

This is not an incidence isomorphism: `RawIncidenceIso` intentionally includes
preservation of `atomKind`, so an identity-carrier isomorphism would be false
when the current atom was a collision atom.  Nor does this file identify an
O-deletion from the retagged source with an O-deletion from the original
source.  In particular, no collision/overlap analytic kernel is transported.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence

/-- Change the kind of one literal atom to `O`, retaining every structural
carrier and incidence map exactly. -/
def definition75RetagAtomToO (M : RawIncidence) (current : M.Atom) :
    RawIncidence where
  atomCount := M.atomCount
  edgeCount := M.edgeCount
  portCount := M.portCount
  lineCount := M.lineCount
  linkCount := M.linkCount
  atomKind := Function.update M.atomKind current .O
  edgeForm := M.edgeForm
  portEdge := M.portEdge
  portAtom := M.portAtom
  portSide := M.portSide
  lineOfEdge := M.lineOfEdge

@[simp] theorem definition75RetagAtomToO_atomCount
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).atomCount = M.atomCount :=
  rfl

@[simp] theorem definition75RetagAtomToO_edgeCount
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).edgeCount = M.edgeCount :=
  rfl

@[simp] theorem definition75RetagAtomToO_portCount
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).portCount = M.portCount :=
  rfl

@[simp] theorem definition75RetagAtomToO_lineCount
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).lineCount = M.lineCount :=
  rfl

@[simp] theorem definition75RetagAtomToO_linkCount
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).linkCount = M.linkCount :=
  rfl

@[simp] theorem definition75RetagAtomToO_atomKind
    (M : RawIncidence) (current atom : M.Atom) :
    (M.definition75RetagAtomToO current).atomKind atom =
      Function.update M.atomKind current .O atom :=
  rfl

@[simp] theorem definition75RetagAtomToO_atomKind_current
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).atomKind current = .O := by
  simp [definition75RetagAtomToO]

@[simp] theorem definition75RetagAtomToO_atomKind_of_ne
    (M : RawIncidence) (current atom : M.Atom) (hne : atom ≠ current) :
    (M.definition75RetagAtomToO current).atomKind atom = M.atomKind atom := by
  simp [definition75RetagAtomToO, hne]

@[simp] theorem definition75RetagAtomToO_edgeForm
    (M : RawIncidence) (current : M.Atom) (edge : M.Edge) :
    (M.definition75RetagAtomToO current).edgeForm edge = M.edgeForm edge :=
  rfl

@[simp] theorem definition75RetagAtomToO_portEdge
    (M : RawIncidence) (current : M.Atom) (port : M.Port) :
    (M.definition75RetagAtomToO current).portEdge port = M.portEdge port :=
  rfl

@[simp] theorem definition75RetagAtomToO_portAtom
    (M : RawIncidence) (current : M.Atom) (port : M.Port) :
    (M.definition75RetagAtomToO current).portAtom port = M.portAtom port :=
  rfl

@[simp] theorem definition75RetagAtomToO_portSide
    (M : RawIncidence) (current : M.Atom) (port : M.Port) :
    (M.definition75RetagAtomToO current).portSide port = M.portSide port :=
  rfl

@[simp] theorem definition75RetagAtomToO_lineOfEdge
    (M : RawIncidence) (current : M.Atom) (edge : M.Edge) :
    (M.definition75RetagAtomToO current).lineOfEdge edge = M.lineOfEdge edge :=
  rfl

@[simp] theorem definition75RetagAtomToO_portsOfEdge
    (M : RawIncidence) (current : M.Atom) (edge : M.Edge) :
    (M.definition75RetagAtomToO current).portsOfEdge edge =
      M.portsOfEdge edge :=
  rfl

@[simp] theorem definition75RetagAtomToO_portsOfEdgeOnSide
    (M : RawIncidence) (current : M.Atom) (edge : M.Edge) (side : Side) :
    (M.definition75RetagAtomToO current).portsOfEdgeOnSide edge side =
      M.portsOfEdgeOnSide edge side :=
  rfl

@[simp] theorem definition75RetagAtomToO_portsAtAtomOnSide
    (M : RawIncidence) (current atom : M.Atom) (side : Side) :
    (M.definition75RetagAtomToO current).portsAtAtomOnSide atom side =
      M.portsAtAtomOnSide atom side :=
  rfl

@[simp] theorem definition75RetagAtomToO_edgesOfLine
    (M : RawIncidence) (current : M.Atom) (line : M.Line) :
    (M.definition75RetagAtomToO current).edgesOfLine line =
      M.edgesOfLine line :=
  rfl

@[simp] theorem definition75RetagAtomToO_bottomEndEdges
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).bottomEndEdges =
      M.bottomEndEdges :=
  rfl

@[simp] theorem definition75RetagAtomToO_topEndEdges
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).topEndEdges = M.topEndEdges :=
  rfl

@[simp] theorem definition75RetagAtomToO_bottomEndsOfLine
    (M : RawIncidence) (current : M.Atom) (line : M.Line) :
    (M.definition75RetagAtomToO current).bottomEndsOfLine line =
      M.bottomEndsOfLine line :=
  rfl

@[simp] theorem definition75RetagAtomToO_topEndsOfLine
    (M : RawIncidence) (current : M.Atom) (line : M.Line) :
    (M.definition75RetagAtomToO current).topEndsOfLine line =
      M.topEndsOfLine line :=
  rfl

@[simp] theorem definition75RetagAtomToO_edgeAtAtomOnSide_iff
    (M : RawIncidence) (current atom : M.Atom) (side : Side)
    (edge : M.Edge) :
    (M.definition75RetagAtomToO current).EdgeAtAtomOnSide atom side edge ↔
      M.EdgeAtAtomOnSide atom side edge :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_serialAt_iff
    (M : RawIncidence) (current atom : M.Atom)
    (bottom top : M.Edge) :
    (M.definition75RetagAtomToO current).SerialAt atom bottom top ↔
      M.SerialAt atom bottom top :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_parentVia_iff
    (M : RawIncidence) (current : M.Atom) (edge : M.Edge)
    (parent child : M.Atom) :
    (M.definition75RetagAtomToO current).ParentVia edge parent child ↔
      M.ParentVia edge parent child :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_parent_iff
    (M : RawIncidence) (current parent child : M.Atom) :
    (M.definition75RetagAtomToO current).Parent parent child ↔
      M.Parent parent child :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_precedes_iff
    (M : RawIncidence) (current lower upper : M.Atom) :
    (M.definition75RetagAtomToO current).Precedes lower upper ↔
      M.Precedes lower upper :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_atomOnLine_iff
    (M : RawIncidence) (current atom : M.Atom) (line : M.Line) :
    (M.definition75RetagAtomToO current).AtomOnLine atom line ↔
      M.AtomOnLine atom line :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_atomsHaveTwoTopPorts_iff
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).AtomsHaveTwoTopPorts ↔
      M.AtomsHaveTwoTopPorts :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_atomsHaveTwoBottomPorts_iff
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).AtomsHaveTwoBottomPorts ↔
      M.AtomsHaveTwoBottomPorts :=
  Iff.rfl

@[simp] theorem definition75RetagAtomToO_parentAcyclic_iff
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).ParentAcyclic ↔
      M.ParentAcyclic :=
  Iff.rfl

/-- Transport the bond-orientation certificate through the kind-only retag. -/
theorem BondOrientationWellFormed.definition75RetagAtomToO
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (current : M.Atom) :
    (M.definition75RetagAtomToO current).BondOrientationWellFormed where
  bottomPort_card := by
    intro edge hedge
    rw [M.definition75RetagAtomToO_portsOfEdgeOnSide]
    exact h.bottomPort_card edge hedge
  topPort_card := by
    intro edge hedge
    rw [M.definition75RetagAtomToO_portsOfEdgeOnSide]
    exact h.topPort_card edge hedge

/-- Recover the original bond-orientation certificate from a kind-only
retagged incidence. -/
theorem BondOrientationWellFormed.definition75ForgetAtomKindRetag
    {M : RawIncidence} (current : M.Atom)
    (h : (M.definition75RetagAtomToO current).BondOrientationWellFormed) :
    M.BondOrientationWellFormed where
  bottomPort_card := by
    intro edge hedge
    rw [← M.definition75RetagAtomToO_portsOfEdgeOnSide current]
    exact h.bottomPort_card edge hedge
  topPort_card := by
    intro edge hedge
    rw [← M.definition75RetagAtomToO_portsOfEdgeOnSide current]
    exact h.topPort_card edge hedge

/-- Transport unique line ends through the kind-only retag. -/
theorem LineEndWellFormed.definition75RetagAtomToO
    {M : RawIncidence} (h : M.LineEndWellFormed) (current : M.Atom) :
    (M.definition75RetagAtomToO current).LineEndWellFormed where
  bottomEnd_card := by
    intro line
    rw [M.definition75RetagAtomToO_bottomEndsOfLine]
    exact h.bottomEnd_card line
  topEnd_card := by
    intro line
    rw [M.definition75RetagAtomToO_topEndsOfLine]
    exact h.topEnd_card line

/-- Recover unique original line ends from a kind-only retagged incidence. -/
theorem LineEndWellFormed.definition75ForgetAtomKindRetag
    {M : RawIncidence} (current : M.Atom)
    (h : (M.definition75RetagAtomToO current).LineEndWellFormed) :
    M.LineEndWellFormed where
  bottomEnd_card := by
    intro line
    rw [← M.definition75RetagAtomToO_bottomEndsOfLine current]
    exact h.bottomEnd_card line
  topEnd_card := by
    intro line
    rw [← M.definition75RetagAtomToO_topEndsOfLine current]
    exact h.topEnd_card line

@[simp] theorem LineEndWellFormed.definition75RetagAtomToO_bottomEndOf_val
    {M : RawIncidence} (h : M.LineEndWellFormed) (current : M.Atom)
    (line : M.Line) :
    ((h.definition75RetagAtomToO current).bottomEndOf line).1 =
      (h.bottomEndOf line).1 := by
  rfl

@[simp] theorem LineEndWellFormed.definition75RetagAtomToO_topEndOf_val
    {M : RawIncidence} (h : M.LineEndWellFormed) (current : M.Atom)
    (line : M.Line) :
    ((h.definition75RetagAtomToO current).topEndOf line).1 =
      (h.topEndOf line).1 := by
  rfl

@[simp] theorem LineEndWellFormed.definition75ForgetAtomKindRetag_bottomEndOf_val
    {M : RawIncidence} (current : M.Atom)
    (h : (M.definition75RetagAtomToO current).LineEndWellFormed)
    (line : M.Line) :
    (((h.definition75ForgetAtomKindRetag current)).bottomEndOf line).1 =
      (h.bottomEndOf line).1 := by
  rfl

@[simp] theorem LineEndWellFormed.definition75ForgetAtomKindRetag_topEndOf_val
    {M : RawIncidence} (current : M.Atom)
    (h : (M.definition75RetagAtomToO current).LineEndWellFormed)
    (line : M.Line) :
    (((h.definition75ForgetAtomKindRetag current)).topEndOf line).1 =
      (h.topEndOf line).1 := by
  rfl

/-- Retagging transports the recursive oriented traversal without changing
any displayed edge or atom. -/
def LineTraversal.definition75RetagAtomToO {M : RawIncidence}
    (current : M.Atom) {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    (M.definition75RetagAtomToO current).LineTraversal incoming atom top :=
  match walk with
  | .finish serial =>
      .finish ((M.definition75RetagAtomToO_serialAt_iff current _ _ _).2 serial)
  | .step serial parentVia rest =>
      .step
        ((M.definition75RetagAtomToO_serialAt_iff current _ _ _).2 serial)
        ((M.definition75RetagAtomToO_parentVia_iff current _ _ _).2
          parentVia)
        (rest.definition75RetagAtomToO current)

/-- Recover an original-source traversal from a retagged traversal together
with the literal edge-list and atom-list laws. -/
def LineTraversal.definition75ForgetAtomKindRetagWithLaws
    {M : RawIncidence}
    (current : M.Atom) {incoming top : M.Edge} {atom : M.Atom}
    (walk : (M.definition75RetagAtomToO current).LineTraversal
      incoming atom top) :
    { restored : M.LineTraversal incoming atom top //
      restored.edges = walk.edges ∧ restored.atoms = walk.atoms } :=
  match walk with
  | .finish serial =>
      ⟨.finish
          ((M.definition75RetagAtomToO_serialAt_iff current _ _ _).1 serial),
        rfl, rfl⟩
  | .step serial parentVia rest =>
      let recovered :=
        rest.definition75ForgetAtomKindRetagWithLaws current
      ⟨.step
          ((M.definition75RetagAtomToO_serialAt_iff current _ _ _).1 serial)
          ((M.definition75RetagAtomToO_parentVia_iff current _ _ _).1
            parentVia)
          recovered.1,
        congrArg (List.cons _) recovered.2.1,
        congrArg (List.cons _) recovered.2.2⟩

/-- Forget the kind retag on a recursive traversal, retaining every literal
edge and atom. -/
def LineTraversal.definition75ForgetAtomKindRetag {M : RawIncidence}
    (current : M.Atom) {incoming top : M.Edge} {atom : M.Atom}
    (walk : (M.definition75RetagAtomToO current).LineTraversal
      incoming atom top) :
    M.LineTraversal incoming atom top :=
  (walk.definition75ForgetAtomKindRetagWithLaws current).1

@[simp] theorem LineTraversal.definition75RetagAtomToO_edges
    {M : RawIncidence} (current : M.Atom)
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    (walk.definition75RetagAtomToO current).edges = walk.edges := by
  induction walk with
  | finish => rfl
  | step _ _ rest ih =>
      change _ :: (rest.definition75RetagAtomToO current).edges =
        _ :: rest.edges
      exact congrArg (List.cons _) ih

@[simp] theorem LineTraversal.definition75RetagAtomToO_atoms
    {M : RawIncidence} (current : M.Atom)
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    (walk.definition75RetagAtomToO current).atoms = walk.atoms := by
  induction walk with
  | finish => rfl
  | step _ _ rest ih =>
      change _ :: (rest.definition75RetagAtomToO current).atoms =
        _ :: rest.atoms
      exact congrArg (List.cons _) ih

@[simp] theorem LineTraversal.definition75ForgetAtomKindRetag_edges
    {M : RawIncidence} (current : M.Atom)
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : (M.definition75RetagAtomToO current).LineTraversal
      incoming atom top) :
    (walk.definition75ForgetAtomKindRetag current).edges = walk.edges := by
  exact (walk.definition75ForgetAtomKindRetagWithLaws current).2.1

@[simp] theorem LineTraversal.definition75ForgetAtomKindRetag_atoms
    {M : RawIncidence} (current : M.Atom)
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : (M.definition75RetagAtomToO current).LineTraversal
      incoming atom top) :
    (walk.definition75ForgetAtomKindRetag current).atoms = walk.atoms := by
  exact (walk.definition75ForgetAtomKindRetagWithLaws current).2.2

/-- Transport the complete oriented particle-line certificate through the
kind-only retag.  Recursive path witnesses are rebuilt constructor by
constructor and retain their literal edge and atom lists. -/
theorem LinePathWellFormed.definition75RetagAtomToO
    {M : RawIncidence} (h : M.LinePathWellFormed) (current : M.Atom) :
    (M.definition75RetagAtomToO current).LinePathWellFormed := by
  let targetEnds := h.lineEnds.definition75RetagAtomToO current
  refine
    { bondOrientation := h.bondOrientation.definition75RetagAtomToO current
      nonemptyEndArity := ?_
      emptyEndArity := ?_
      lineEnds := targetEnds
      formsPath := ?_ }
  · intro edge status hedge
    rw [M.definition75RetagAtomToO_portsOfEdge]
    exact h.nonemptyEndArity edge status hedge
  · intro edge hedge
    rw [M.definition75RetagAtomToO_portsOfEdge]
    exact h.emptyEndArity edge hedge
  · intro line
    have hpath := h.formsPath line
    have hBottomEnd :
        (targetEnds.bottomEndOf line).1 =
          (h.lineEnds.bottomEndOf line).1 :=
      h.lineEnds.definition75RetagAtomToO_bottomEndOf_val current line
    have hTopEnd :
        (targetEnds.topEndOf line).1 =
          (h.lineEnds.topEndOf line).1 :=
      h.lineEnds.definition75RetagAtomToO_topEndOf_val current line
    unfold FormsOrientedLinePath at hpath ⊢
    rcases hpath with hEmpty | hNonempty
    · left
      constructor
      · rw [hBottomEnd]
        exact hEmpty.1
      · rw [hBottomEnd, M.definition75RetagAtomToO_edgesOfLine]
        exact hEmpty.2
    · right
      rw [hBottomEnd, hTopEnd]
      rcases hNonempty with
        ⟨hBottom, hTop, startAtom, walk, hEdges, hAtoms, hFiber⟩
      refine ⟨?_, ?_, startAtom,
        walk.definition75RetagAtomToO current, ?_, ?_, ?_⟩
      · exact hBottom
      · exact hTop
      · rw [walk.definition75RetagAtomToO_edges]
        exact hEdges
      · rw [walk.definition75RetagAtomToO_atoms]
        exact hAtoms
      · rw [walk.definition75RetagAtomToO_edges,
          M.definition75RetagAtomToO_edgesOfLine]
        exact hFiber

/-- Recover the complete original oriented particle-line certificate from the
kind-only retagged source. -/
theorem LinePathWellFormed.definition75ForgetAtomKindRetag
    {M : RawIncidence} (current : M.Atom)
    (h : (M.definition75RetagAtomToO current).LinePathWellFormed) :
    M.LinePathWellFormed := by
  let sourceEnds :=
    h.lineEnds.definition75ForgetAtomKindRetag current
  refine
    { bondOrientation :=
        h.bondOrientation.definition75ForgetAtomKindRetag current
      nonemptyEndArity := ?_
      emptyEndArity := ?_
      lineEnds := sourceEnds
      formsPath := ?_ }
  · intro edge status hedge
    rw [← M.definition75RetagAtomToO_portsOfEdge current]
    exact h.nonemptyEndArity edge status hedge
  · intro edge hedge
    rw [← M.definition75RetagAtomToO_portsOfEdge current]
    exact h.emptyEndArity edge hedge
  · intro line
    have hpath := h.formsPath line
    have hBottomEnd :
        (sourceEnds.bottomEndOf line).1 =
          (h.lineEnds.bottomEndOf line).1 :=
      h.lineEnds.definition75ForgetAtomKindRetag_bottomEndOf_val current line
    have hTopEnd :
        (sourceEnds.topEndOf line).1 =
          (h.lineEnds.topEndOf line).1 :=
      h.lineEnds.definition75ForgetAtomKindRetag_topEndOf_val current line
    unfold FormsOrientedLinePath at hpath ⊢
    rcases hpath with hEmpty | hNonempty
    · left
      constructor
      · rw [hBottomEnd]
        exact hEmpty.1
      · rw [hBottomEnd]
        exact hEmpty.2
    · right
      rw [hBottomEnd, hTopEnd]
      rcases hNonempty with
        ⟨hBottom, hTop, startAtom, walk, hEdges, hAtoms, hFiber⟩
      refine ⟨?_, ?_, startAtom,
        walk.definition75ForgetAtomKindRetag current, ?_, ?_, ?_⟩
      · exact hBottom
      · exact hTop
      · rw [walk.definition75ForgetAtomKindRetag_edges]
        exact hEdges
      · rw [walk.definition75ForgetAtomKindRetag_atoms]
        exact hAtoms
      · rw [walk.definition75ForgetAtomKindRetag_edges]
        exact hFiber

@[simp] theorem definition75RetagAtomToO_linePathWellFormed_iff
    (M : RawIncidence) (current : M.Atom) :
    (M.definition75RetagAtomToO current).LinePathWellFormed ↔
      M.LinePathWellFormed :=
  ⟨fun h => h.definition75ForgetAtomKindRetag current,
    fun h => h.definition75RetagAtomToO current⟩

/-- The Definition-7.3 atom linearization on the retagged incidence uses the
literal same atom equivalence.  Its order law is transported through the
exact kind-neutral `Precedes` equivalence. -/
def Definition73AtomLinearization.definition75RetagAtomToO
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (current : M.Atom) :
    (M.definition75RetagAtomToO current).Definition73AtomLinearization where
  atomAt := schedule.atomAt
  index_lt_of_precedes := by
    intro child parent hprecedes
    exact schedule.index_lt_of_precedes
      ((M.definition75RetagAtomToO_precedes_iff current child parent).1
        hprecedes)

@[simp] theorem Definition73AtomLinearization.definition75RetagAtomToO_atomAt
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (current : M.Atom) :
    (schedule.definition75RetagAtomToO current).atomAt = schedule.atomAt :=
  rfl

@[simp] theorem Definition73AtomLinearization.definition75RetagAtomToO_atomAt_apply
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (current : M.Atom) (index : Fin M.atomCount) :
    (schedule.definition75RetagAtomToO current).atomAt index =
      schedule.atomAt index :=
  rfl

@[simp] theorem Definition73AtomLinearization.definition75RetagAtomToO_indexOf
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (current atom : M.Atom) :
    (schedule.definition75RetagAtomToO current).indexOf atom =
      schedule.indexOf atom :=
  rfl

end RawIncidence

namespace LayerData

/-- Rebuild layer data over the kind-retagged incidence with every layer
field literally unchanged. -/
def definition75RetagAtomToO {M : RawIncidence} (layers : LayerData M)
    (current : M.Atom) : LayerData (M.definition75RetagAtomToO current) where
  bounds := layers.bounds
  atomLayer := layers.atomLayer
  startLayer := layers.startLayer
  finishLayer := layers.finishLayer

@[simp] theorem definition75RetagAtomToO_bounds
    {M : RawIncidence} (layers : LayerData M) (current : M.Atom) :
    (layers.definition75RetagAtomToO current).bounds = layers.bounds :=
  rfl

@[simp] theorem definition75RetagAtomToO_atomLayer
    {M : RawIncidence} (layers : LayerData M) (current : M.Atom) :
    (layers.definition75RetagAtomToO current).atomLayer = layers.atomLayer :=
  rfl

@[simp] theorem definition75RetagAtomToO_startLayer
    {M : RawIncidence} (layers : LayerData M) (current : M.Atom) :
    (layers.definition75RetagAtomToO current).startLayer = layers.startLayer :=
  rfl

@[simp] theorem definition75RetagAtomToO_finishLayer
    {M : RawIncidence} (layers : LayerData M) (current : M.Atom) :
    (layers.definition75RetagAtomToO current).finishLayer = layers.finishLayer :=
  rfl

/-- Layer well-formedness is preserved by kind-only retagging. -/
theorem WellFormed.definition75RetagAtomToO
    {M : RawIncidence} {layers : LayerData M} (h : layers.WellFormed)
    (current : M.Atom) :
    (layers.definition75RetagAtomToO current).WellFormed where
  parentLayersMonotone := by
    intro parent child hparent
    exact h.parentLayersMonotone
      ((M.definition75RetagAtomToO_parent_iff current parent child).1 hparent)
  atomsWithinLifespans := by
    intro atom line hatom
    exact h.atomsWithinLifespans
      ((M.definition75RetagAtomToO_atomOnLine_iff current atom line).1 hatom)

/-- Recover the original layer certificate from the kind-only retag. -/
theorem WellFormed.definition75ForgetAtomKindRetag
    {M : RawIncidence} {layers : LayerData M} (current : M.Atom)
    (h : (layers.definition75RetagAtomToO current).WellFormed) :
    layers.WellFormed where
  parentLayersMonotone := by
    intro parent child hparent
    exact h.parentLayersMonotone
      ((M.definition75RetagAtomToO_parent_iff current parent child).2 hparent)
  atomsWithinLifespans := by
    intro atom line hatom
    exact h.atomsWithinLifespans
      ((M.definition75RetagAtomToO_atomOnLine_iff current atom line).2 hatom)

@[simp] theorem definition75RetagAtomToO_wellFormed_iff
    {M : RawIncidence} (layers : LayerData M) (current : M.Atom) :
    (layers.definition75RetagAtomToO current).WellFormed ↔
      layers.WellFormed :=
  ⟨fun h => h.definition75ForgetAtomKindRetag current,
    fun h => h.definition75RetagAtomToO current⟩

end LayerData

namespace InitialLinkData

/-- Rebuild initial-link data over the kind-retagged incidence with the
literal same unordered endpoint map. -/
def definition75RetagAtomToO {M : RawIncidence}
    (links : InitialLinkData M) (current : M.Atom) :
    InitialLinkData (M.definition75RetagAtomToO current) where
  linkEnds := links.linkEnds

@[simp] theorem definition75RetagAtomToO_linkEnds
    {M : RawIncidence} (links : InitialLinkData M) (current : M.Atom) :
    (links.definition75RetagAtomToO current).linkEnds = links.linkEnds :=
  rfl

/-- Initial-link well-formedness is preserved by the simultaneous kind-only
retag of incidence and literal layer/link data. -/
theorem WellFormed.definition75RetagAtomToO
    {M : RawIncidence} {layers : LayerData M} {links : InitialLinkData M}
    (h : links.WellFormed layers) (current : M.Atom) :
    (links.definition75RetagAtomToO current).WellFormed
      (layers.definition75RetagAtomToO current) where
  linkEnds_injective := h.linkEnds_injective
  ellLo_eq_one := h.ellLo_eq_one
  endpoints_start_at_one := h.endpoints_start_at_one

/-- Recover the original initial-link certificate from the simultaneous
kind-only retag. -/
theorem WellFormed.definition75ForgetAtomKindRetag
    {M : RawIncidence} {layers : LayerData M} {links : InitialLinkData M}
    (current : M.Atom)
    (h : (links.definition75RetagAtomToO current).WellFormed
      (layers.definition75RetagAtomToO current)) :
    links.WellFormed layers where
  linkEnds_injective := h.linkEnds_injective
  ellLo_eq_one := h.ellLo_eq_one
  endpoints_start_at_one := h.endpoints_start_at_one

@[simp] theorem definition75RetagAtomToO_wellFormed_iff
    {M : RawIncidence} (links : InitialLinkData M) (layers : LayerData M)
    (current : M.Atom) :
    (links.definition75RetagAtomToO current).WellFormed
        (layers.definition75RetagAtomToO current) ↔
      links.WellFormed layers :=
  ⟨fun h => h.definition75ForgetAtomKindRetag current,
    fun h => h.definition75RetagAtomToO current⟩

end InitialLinkData

namespace MoleculeData

/-- Retag one atom while rebuilding the dependent layer and link records over
the unchanged structural incidence carriers. -/
def definition75RetagAtomToO (source : MoleculeData)
    (current : source.incidence.Atom) : MoleculeData where
  incidence := source.incidence.definition75RetagAtomToO current
  layers := source.layers.definition75RetagAtomToO current
  links := source.links.definition75RetagAtomToO current

@[simp] theorem definition75RetagAtomToO_incidence
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).incidence =
      source.incidence.definition75RetagAtomToO current :=
  rfl

@[simp] theorem definition75RetagAtomToO_layers_bounds
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).layers.bounds =
      source.layers.bounds :=
  rfl

@[simp] theorem definition75RetagAtomToO_layers_atomLayer
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).layers.atomLayer =
      source.layers.atomLayer :=
  rfl

@[simp] theorem definition75RetagAtomToO_layers_startLayer
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).layers.startLayer =
      source.layers.startLayer :=
  rfl

@[simp] theorem definition75RetagAtomToO_layers_finishLayer
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).layers.finishLayer =
      source.layers.finishLayer :=
  rfl

@[simp] theorem definition75RetagAtomToO_links_linkEnds
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).links.linkEnds =
      source.links.linkEnds :=
  rfl

@[simp] theorem definition75RetagAtomToO_atomKind
    (source : MoleculeData) (current atom : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).incidence.atomKind atom =
      Function.update source.incidence.atomKind current .O atom :=
  rfl

@[simp] theorem definition75RetagAtomToO_atomKind_current
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).incidence.atomKind current =
      .O := by
  simp [definition75RetagAtomToO]

@[simp] theorem definition75RetagAtomToO_atomKind_of_ne
    (source : MoleculeData) (current atom : source.incidence.Atom)
    (hne : atom ≠ current) :
    (source.definition75RetagAtomToO current).incidence.atomKind atom =
      source.incidence.atomKind atom := by
  simp [definition75RetagAtomToO, hne]

theorem definition75RetagAtomToO_isFull_iff
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).IsFull ↔ source.IsFull := by
  rfl

theorem IsFull.definition75RetagAtomToO {source : MoleculeData}
    (hfull : source.IsFull) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).IsFull :=
  (source.definition75RetagAtomToO_isFull_iff current).2 hfull

/-- Molecule well-formedness is exactly invariant under this kind-only
retagging.  Every dependent certificate is rebuilt over the retagged
incidence; no source atom-kind hypothesis is used in either direction. -/
theorem definition75RetagAtomToO_wellFormed_iff
    (source : MoleculeData) (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).WellFormed ↔
      source.WellFormed := by
  constructor
  · intro h
    exact
      { linePathWellFormed :=
          h.linePathWellFormed.definition75ForgetAtomKindRetag current
        atomsHaveTwoTopPorts :=
          (source.incidence.definition75RetagAtomToO_atomsHaveTwoTopPorts_iff
            current).1 h.atomsHaveTwoTopPorts
        atomsHaveTwoBottomPorts :=
          (source.incidence.definition75RetagAtomToO_atomsHaveTwoBottomPorts_iff
            current).1
              h.atomsHaveTwoBottomPorts
        parentAcyclic :=
          (source.incidence.definition75RetagAtomToO_parentAcyclic_iff
            current).1 h.parentAcyclic
        layerWellFormed :=
          h.layerWellFormed.definition75ForgetAtomKindRetag current
        initialLinkWellFormed :=
          h.initialLinkWellFormed.definition75ForgetAtomKindRetag current }
  · intro h
    exact
      { linePathWellFormed :=
          h.linePathWellFormed.definition75RetagAtomToO current
        atomsHaveTwoTopPorts :=
          (source.incidence.definition75RetagAtomToO_atomsHaveTwoTopPorts_iff
            current).2 h.atomsHaveTwoTopPorts
        atomsHaveTwoBottomPorts :=
          (source.incidence.definition75RetagAtomToO_atomsHaveTwoBottomPorts_iff
            current).2
              h.atomsHaveTwoBottomPorts
        parentAcyclic :=
          (source.incidence.definition75RetagAtomToO_parentAcyclic_iff
            current).2 h.parentAcyclic
        layerWellFormed :=
          h.layerWellFormed.definition75RetagAtomToO current
        initialLinkWellFormed :=
          h.initialLinkWellFormed.definition75RetagAtomToO current }

/-- Forward molecule well-formedness preservation for the structural retag. -/
theorem WellFormed.definition75RetagAtomToO {source : MoleculeData}
    (hwellFormed : source.WellFormed)
    (current : source.incidence.Atom) :
    (source.definition75RetagAtomToO current).WellFormed :=
  (source.definition75RetagAtomToO_wellFormed_iff current).2 hwellFormed

end MoleculeData

end

end Boltzmann.Molecule
