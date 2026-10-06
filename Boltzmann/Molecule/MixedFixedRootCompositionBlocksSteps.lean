module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksRemainder
public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Molecule.ActualNormalCNativeFactory
public import Boltzmann.Molecule.ODeletionAutomaticNormalization
public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction
public import Boltzmann.Estimates.Prop1217ActualFixedSingletonShapes

/-!
# Refined co-spine blocks, III: one co-spine node per block

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.11 (printed pp. 68–71),
Definition 3.10 (O-deletion) and Proposition 9.3 (p. 78).

`peelNode R B rest …` cuts the block `B` off the current full remainder `R`
AS FIXED (all earlier blocks `rest` stay free) and returns the co-spine node
whose leaf is that fixed output. The leaf's native shape is computed from
the SAME actual output: the chronological degree of `B` in the target is
transported to the remainder (`FreeRemainder`), then to the actual fixed
output by the existing theorem `q1217_actual_fixed_singleton_shapes`.

* `{2}` block, C atom: `KeptStep.twoC`, on the actual side of its two fixed
  ends (both on one side by Definition 8.11(1)).
* `{2}` block, O atom: `KeptStep.sameSideTwo` when the actual fixed ends are
  exactly the bottom (or top) ends, `KeptStep.mixedTwo` otherwise, at the
  canonical O-deletion of that atom.
* `{3}` block: `KeptStep.normalThree` (O) or `KeptStep.normalC` (C), or the
  selected nodes `CoSpine.normalSelect` / `CoSpine.collisionSelect` when the
  block is marked selected.
* degree-4 block (`{4}`, `{44}`): `KeptStep.isolated`; no maximal ov-segment
  is affected (`FreeRemainder.isEmpty_affected_of_four`).

`peelNode_selection` reads back the actual selection: exactly the atoms of
the remainder outside the block, so the fixed leaf has exactly the block's
atoms.

Nonclaims: no `{33B}` node; no analytic statement in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.OvSegment.AffectedSegmentPorts

attribute [local instance] Classical.propDecidable

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The actual fixed leaf of one atom -/

/-- **Shapes of the actual fixed leaf.** Legacy singleton shapes of a
regular molecule at one atom produce the native shapes of the actual fixed
output of that atom (`q1217_actual_fixed_singleton_shapes` with no later
deletion). -/
theorem fixedLeaf_shapes (R : MoleculeData) (wf : R.WellFormed)
    (regular : R.incidence.IsRegular) (s : R.incidence.Atom) :
    (R.incidence.PieceIsTwo {s} {s} →
        (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ Finset.univ) ∧
      (R.incidence.PieceIsThree {s} {s} →
        (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
          Finset.univ) := by
  rw [← Finset.compl_singleton]
  have key := HardSphere.q1217_actual_fixed_singleton_shapes R wf regular {s} ∅
    Finset.univ (fun a _ => by simp)
  have hI : Finset.univ.image (fun a : (generalCutOutputData R wf
      (({s} : Finset R.incidence.Atom)ᶜ) false).incidence.Atom =>
      (generalCutOutputAtomEquiv R wf (({s} : Finset R.incidence.Atom)ᶜ) false a).val) =
        {s} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      have h := (generalCutOutputAtomEquiv R wf (({s} : Finset R.incidence.Atom)ᶜ) false
        a).property
      simpa using h
    · intro hx
      obtain ⟨a, ha⟩ := (outputAtomEmbedding_mem_iff R wf (({s} : Finset R.incidence.Atom)ᶜ)
        false x).mpr (by rw [hx]; simp)
      exact ⟨a, ha⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key.1 (by rw [Finset.sdiff_empty, hI]; exact h)
    simpa using this
  · have := key.2.1 (by rw [Finset.sdiff_empty, hI]; exact h)
    simpa using this

/-- The single atom of a native singleton shape. -/
theorem onlyAtom_of_univ {M : RawIncidence} {n : M.Atom}
    (h : (Finset.univ : Finset M.Atom) = {n}) (other : M.Atom) : other = n := by
  have member := Finset.mem_univ other
  rw [h] at member
  exact Finset.mem_singleton.mp member

/-- Copy of the exhaustion argument: on a one-atom molecule without empty
edges, a degree-2 atom whose fixed ports lie on one side has exactly that
side's ends as fixed ends. -/
theorem fixedEnd_iff_endOnSide (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (degree : M.pieceDegree Finset.univ Finset.univ atom = 2)
    (side : Side)
    (sameSide : ∀ port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom,
      M.portSide port = side)
    (edge : M.Edge) :
    edge ∈ M.fixedEndEdges ↔ M.IsEndOnSide side edge := by
  classical
  have whole (port : M.Port) :
      port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
    Finset.univ Finset.univ atom
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    omega
  have sideCard : (M.portsAtAtomOnSide atom side).card = 2 := by
    cases side with
    | top => exact M.card_topPortsAt top atom
    | bottom => exact M.card_bottomPortsAt bottom atom
  have exactPorts : M.fixedPiecePortsAt Finset.univ Finset.univ atom =
      M.portsAtAtomOnSide atom side := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      exact (M.mem_portsAtAtomOnSide atom side port).mpr
        ⟨((whole port).mp member).1, sameSide port member⟩
    · omega
  constructor
  · intro fixed
    have form := (M.mem_fixedEndEdges edge).mp fixed
    have arity := hpath.nonemptyEndArity edge .fixed form
    obtain ⟨port, member⟩ := Finset.card_pos.mp
      (by omega : 0 < (M.portsOfEdge edge).card)
    have edgeRead := (M.mem_portsOfEdge edge port).mp member
    have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom :=
      (whole port).mpr ⟨onlyAtom _, by rw [edgeRead]; exact form⟩
    exact (M.isEndOnSide_iff side edge).mpr
      ⟨(M.mem_endEdges edge).mpr (Or.inr (Or.inl form)),
        Or.inr ⟨port, member, sameSide port portFixed⟩⟩
  · intro onSide
    rcases (M.isEndOnSide_iff side edge).mp onSide with
      ⟨_, empty | ⟨port, member, portSide⟩⟩
    · exact False.elim (noEmpty edge empty)
    · have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
        rw [exactPorts]
        exact (M.mem_portsAtAtomOnSide atom side port).mpr ⟨onlyAtom _, portSide⟩
      have form := ((whole port).mp portFixed).2
      have edgeRead := (M.mem_portsOfEdge edge port).mp member
      rw [edgeRead] at form
      exact (M.mem_fixedEndEdges edge).mpr form

/-- A fixed port of the whole one-atom output, read on edge forms. -/
theorem mem_fixedPiecePortsAt_univ (M : RawIncidence) (atom : M.Atom) (port : M.Port) :
    port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
      M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
  rw [M.mem_fixedPiecePortsAt,
    M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]

/-- **Exhaustive sides of the actual `{2}` leaf.** -/
theorem fixedLeaf_two_sides (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    let F := (Out R wf (Finset.univ.erase s) false).incidence
    (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsBottomEnd edge) ∨
      (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsTopEnd edge) ∨
      ∃ upper lower : F.Port, F.portSide upper = .top ∧ F.portSide lower = .bottom ∧
        F.edgeForm (F.portEdge upper) = .nonemptyEnd .fixed ∧
        F.edgeForm (F.portEdge lower) = .nonemptyEnd .fixed := by
  intro F
  have Fwf := generalCutOutputData_wellFormed R wf (Finset.univ.erase s) false
  obtain ⟨n, huniv, htwo⟩ := shape
  have only := onlyAtom_of_univ huniv
  have noEmpty := ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty R wf
    (Finset.univ.erase s)
  by_cases allBottom : ∀ port ∈ F.fixedPiecePortsAt Finset.univ Finset.univ n,
      F.portSide port = .bottom
  · exact Or.inl fun edge => fixedEnd_iff_endOnSide F Fwf.linePathWellFormed
      Fwf.atomsHaveTwoTopPorts Fwf.atomsHaveTwoBottomPorts n only noEmpty
      htwo.1 .bottom allBottom edge
  by_cases allTop : ∀ port ∈ F.fixedPiecePortsAt Finset.univ Finset.univ n,
      F.portSide port = .top
  · exact Or.inr (Or.inl fun edge => fixedEnd_iff_endOnSide F Fwf.linePathWellFormed
      Fwf.atomsHaveTwoTopPorts Fwf.atomsHaveTwoBottomPorts n only noEmpty
      htwo.1 .top allTop edge)
  push Not at allBottom allTop
  obtain ⟨upper, upperMem, upperNotBottom⟩ := allBottom
  obtain ⟨lower, lowerMem, lowerNotTop⟩ := allTop
  have upperSide : F.portSide upper = .top := by
    cases h : F.portSide upper with
    | top => rfl
    | bottom => exact absurd h upperNotBottom
  have lowerSide : F.portSide lower = .bottom := by
    cases h : F.portSide lower with
    | bottom => rfl
    | top => exact absurd h lowerNotTop
  exact Or.inr (Or.inr ⟨upper, lower, upperSide, lowerSide,
    ((mem_fixedPiecePortsAt_univ F n upper).mp upperMem).2,
    ((mem_fixedPiecePortsAt_univ F n lower).mp lowerMem).2⟩)

/-! ## Native data at one atom -/

/-- The canonical O-deletion at an O atom of a full molecule. -/
def siteDeletion (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O) :
    ODeletionAtSiteResult R (oDeletionSiteOfOAtom R wf ⟨s, hO⟩) :=
  canonicalODeletionAtSiteResult R (oDeletionSiteOfOAtom R wf ⟨s, hO⟩) wf
    (oDeletionSiteOfOAtom_spliceAdmissible_of_full R wf full ⟨s, hO⟩)

theorem siteDeletion_atom (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O) :
    (siteDeletion R wf full s hO).deletion.site.atom = s := by
  rw [(siteDeletion R wf full s hO).deletion_site]
  rfl

/-- A top-first or bottom-last schedule of a normal C `{3}` atom exists. -/
theorem exists_collisionGeometry
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (Out source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    Nonempty (ActualMixedNormalAngularPrefix.CGeometry source site) := by
  obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source source wf site full kind shape
      (canonicalFamily wf)
  rcases oriented with top | bottom
  · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
  · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩

/-! ## Peel nodes -/

/-- A co-spine node peeling one block: its actual selection (the atoms that
stay free) and the node constructor over every continuation. -/
structure PeelNode (R : MoleculeData) (wf : R.WellFormed) where
  selection : Finset R.incidence.Atom
  node : (free : CutTree (Out R wf selection true)
      (generalCutOutputData_wellFormed R wf selection true)) → CoSpine free →
    CoSpine (CutTree.cut (data := R) (wellFormed := wf) selection free
      (.leaf _ (generalCutOutputData_wellFormed R wf selection false)))

/-- A kept node. -/
def PeelNode.ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) : PeelNode R wf :=
  ⟨selection, fun free next => .kept selection step free next⟩

/-- The actual side of the two fixed ends of a C `{2}` leaf. -/
def twoCSide (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom) : Side :=
  if ∀ port : (Out R wf (Finset.univ.erase s) false).incidence.Port,
      (Out R wf (Finset.univ.erase s) false).incidence.edgeForm
          ((Out R wf (Finset.univ.erase s) false).incidence.portEdge port) =
        .nonemptyEnd .fixed →
      (Out R wf (Finset.univ.erase s) false).incidence.portSide port = .top
  then .top else .bottom

theorem twoC_sideShape (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    ∀ edge : (Out R wf (Finset.univ.erase s) false).incidence.Edge,
      edge ∈ (Out R wf (Finset.univ.erase s) false).incidence.fixedEndEdges ↔
        (Out R wf (Finset.univ.erase s) false).incidence.IsEndOnSide (twoCSide R wf s) edge := by
  set F := (Out R wf (Finset.univ.erase s) false).incidence
  intro edge
  have Fwf := generalCutOutputData_wellFormed R wf (Finset.univ.erase s) false
  obtain ⟨n, huniv, htwo⟩ := shape
  have only := onlyAtom_of_univ huniv
  have noEmpty := ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty R wf
    (Finset.univ.erase s)
  have hkind : F.atomKind n = .C := by
    obtain ⟨kinds, _, _, _, _⟩ := p1218_actual_output_literal_decoders R wf
      (Finset.univ.erase s) false
    rw [kinds n]
    have hmem := (generalCutOutputAtomEquiv R wf (Finset.univ.erase s) false n).property
    have hs : (generalCutOutputAtomEquiv R wf (Finset.univ.erase s) false n).val = s := by
      simpa using hmem
    rw [hs]
    exact kind
  have sides := htwo.2.1 hkind
  unfold twoCSide
  split_ifs with hTop
  · exact fixedEnd_iff_endOnSide F Fwf.linePathWellFormed Fwf.atomsHaveTwoTopPorts
      Fwf.atomsHaveTwoBottomPorts n only noEmpty htwo.1 .top
      (fun port member => hTop port ((mem_fixedPiecePortsAt_univ F n port).mp member).2) edge
  · have allBottom : ∀ port ∈ F.fixedPiecePortsAt Finset.univ Finset.univ n,
        F.portSide port = .bottom := by
      rcases sides with top | bottom
      · exfalso
        apply hTop
        intro port fixed
        exact top port ((mem_fixedPiecePortsAt_univ F n port).mpr ⟨only _, fixed⟩)
      · exact bottom
    exact fixedEnd_iff_endOnSide F Fwf.linePathWellFormed Fwf.atomsHaveTwoTopPorts
      Fwf.atomsHaveTwoBottomPorts n only noEmpty htwo.1 .bottom allBottom edge

/-- **C `{2}` node.** -/
def twoCNode (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) : PeelNode R wf :=
  PeelNode.ofKept (Finset.univ.erase s)
    (.twoC s kind shape (twoCSide R wf s) (by
      intro edge
      have h := twoC_sideShape R wf s kind shape edge
      revert h
      cases twoCSide R wf s <;> exact id))

/-- **O `{2}` node** at the canonical O-deletion: same-side or mixed, read
from the actual fixed leaf. -/
def twoONode (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) : PeelNode R wf :=
  let deletion := (siteDeletion R wf full s hO).deletion
  let leafShape := shape deletion.site.atom (siteDeletion_atom R wf full s hO)
  let F := (Out R wf (Finset.univ.erase deletion.site.atom) false).incidence
  if same : (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsBottomEnd edge) ∨
      (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsTopEnd edge) then
    PeelNode.ofKept _ (.sameSideTwo deletion leafShape same)
  else
    have mixed : ∃ upper lower : F.Port, F.portSide upper = .top ∧
        F.portSide lower = .bottom ∧
        F.edgeForm (F.portEdge upper) = .nonemptyEnd .fixed ∧
        F.edgeForm (F.portEdge lower) = .nonemptyEnd .fixed := by
      rcases fixedLeaf_two_sides R wf deletion.site.atom leafShape with h | h | h
      · exact absurd (Or.inl h) same
      · exact absurd (Or.inr h) same
      · exact h
    let upper := Classical.choose mixed
    let lower := Classical.choose (Classical.choose_spec mixed)
    have spec := Classical.choose_spec (Classical.choose_spec mixed)
    PeelNode.ofKept _ (.mixedTwo deletion leafShape upper lower spec.1 spec.2.1 spec.2.2.1
      spec.2.2.2)

/-- **C `{3}` node**, kept with a top-first/bottom-last geometry or selected. -/
def threeCNode (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) : PeelNode R wf :=
  if select then
    ⟨Finset.univ.erase s, fun free next => .collisionSelect wf s kind shape free next⟩
  else
    PeelNode.ofKept _ (.normalC s kind shape
      (Classical.choice (exists_collisionGeometry R wf s full kind shape)))

/-- **O `{3}` node** at the canonical O-deletion, kept or selected. -/
def threeONode (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) : PeelNode R wf :=
  let deletion := (siteDeletion R wf full s hO).deletion
  let leafShape := shape deletion.site.atom (siteDeletion_atom R wf full s hO)
  if select then
    ⟨Finset.univ.erase deletion.site.atom,
      fun free next => .normalSelect deletion leafShape free next⟩
  else
    PeelNode.ofKept _ (.normalThree deletion leafShape)

theorem twoCNode_selection (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    (twoCNode R wf s kind shape).selection = Finset.univ.erase s := rfl

theorem twoONode_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) :
    (twoONode R wf full s hO shape).selection = Finset.univ.erase s := by
  unfold twoONode
  dsimp only
  split_ifs
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)

theorem threeCNode_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) :
    (threeCNode R wf full s kind shape select).selection = Finset.univ.erase s := by
  unfold threeCNode
  split_ifs <;> rfl

theorem threeONode_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) :
    (threeONode R wf full s hO shape select).selection = Finset.univ.erase s := by
  unfold threeONode
  dsimp only
  split_ifs
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)

/-! ## Peeling a block off a remainder -/

variable {T : MoleculeData}

/-- The singleton context of a block atom inside the remainder. -/
theorem singleton_context (R : FreeRemainder T) {B rest : Finset T.incidence.Atom}
    {x : T.incidence.Atom} (hB : B = {x}) (disjoint : Disjoint B rest)
    (image : ∀ y, y ∈ B ∪ rest ↔ y ∈ Set.range R.atom)
    {s : R.data.incidence.Atom} (hs : R.atom s = x) :
    R.atom s ∉ rest ∧ ∀ y, y ∈ {R.atom s} ∪ rest ↔ y ∈ Set.range R.atom := by
  subst hs
  subst hB
  exact ⟨fun h => Finset.disjoint_left.mp disjoint (Finset.mem_singleton_self _) h, image⟩

/-- The remainder's legacy `{2}` shape at a block atom. -/
theorem remainder_pieceIsTwo (twf : T.WellFormed) (R : FreeRemainder T)
    (rest : Finset T.incidence.Atom) (s : R.data.incidence.Atom)
    (hs : R.atom s ∉ rest)
    (image : ∀ y, y ∈ {R.atom s} ∪ rest ↔ y ∈ Set.range R.atom)
    (deg : T.incidence.degreeIn (Finset.univ \ rest) (R.atom s) = 2)
    (sides : T.incidence.atomKind (R.atom s) = .C → ∃ side : Side,
      ∀ p ∈ T.incidence.fixedPortsIn (Finset.univ \ rest) (R.atom s),
        T.incidence.portSide p = side) :
    R.data.incidence.PieceIsTwo {s} {s} := by
  have _ := twf
  have regular := R.data.incidence.isRegular_of_isFull R.full
  refine ⟨s, rfl, R.data.incidence.pieceIsTwoAt_of_degreeIn_two R.wf.linePathWellFormed
    R.wf.parentAcyclic regular (Finset.mem_singleton_self s) ?_ ?_⟩
  · rw [R.degree_singleton s rest hs image]
    exact deg
  · intro hC
    obtain ⟨side, hside⟩ := sides (by rw [← R.atomKind]; exact hC)
    refine ⟨side, fun p owner fixed => ?_⟩
    have member : R.port p ∈ T.incidence.fixedPortsIn (Finset.univ \ rest) (R.atom s) :=
      (T.incidence.mem_fixedPortsIn _ _ _).mpr
        ⟨by rw [← R.portAtom, owner], (R.fixed_singleton s rest hs image p).mp fixed⟩
    rw [R.portSide]
    exact hside _ member

/-- The remainder's legacy `{3}` shape at a block atom. -/
theorem remainder_pieceIsThree (R : FreeRemainder T)
    (rest : Finset T.incidence.Atom) (s : R.data.incidence.Atom)
    (hs : R.atom s ∉ rest)
    (image : ∀ y, y ∈ {R.atom s} ∪ rest ↔ y ∈ Set.range R.atom)
    (deg : T.incidence.degreeIn (Finset.univ \ rest) (R.atom s) = 3) :
    R.data.incidence.PieceIsThree {s} {s} := by
  have regular := R.data.incidence.isRegular_of_isFull R.full
  refine ⟨s, rfl, ?_⟩
  rw [R.data.incidence.pieceDegree_eq_degreeIn R.wf.linePathWellFormed regular
    (Finset.mem_singleton_self s), R.degree_singleton s rest hs image]
  exact deg

/-- The chosen block atom of a singleton block. -/
def blockAtom (R : FreeRemainder T) {B : Block T.incidence} {rest : Finset T.incidence.Atom}
    {x : T.incidence.Atom} (hB : B.atoms = {x})
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : R.data.incidence.Atom :=
  Classical.choose ((image x).mp (by rw [hB]; simp))

theorem blockAtom_spec (R : FreeRemainder T) {B : Block T.incidence}
    {rest : Finset T.incidence.Atom} {x : T.incidence.Atom} (hB : B.atoms = {x})
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    R.atom (blockAtom R hB image) = x :=
  Classical.choose_spec ((image x).mp (by rw [hB]; simp))

/-- The two-block validity, unfolded. -/
def TwoValid (B : Block T.incidence) (rest : Finset T.incidence.Atom) : Prop :=
  ∃ x, B.atoms = {x} ∧ T.incidence.degreeIn (Finset.univ \ rest) x = 2 ∧
    (T.incidence.atomKind x = .C → ∃ s : Side,
      ∀ p ∈ T.incidence.fixedPortsIn (Finset.univ \ rest) x, T.incidence.portSide p = s)

/-- The three-block validity, unfolded. -/
def ThreeValid (B : Block T.incidence) (rest : Finset T.incidence.Atom) : Prop :=
  ∃ x, B.atoms = {x} ∧ T.incidence.degreeIn (Finset.univ \ rest) x = 3

/-- **Peel a `{2}` block.** -/
def twoNode (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (v : TwoValid B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNode R.data R.wf :=
  let x := Classical.choose v
  have hx := Classical.choose_spec v
  let s := blockAtom R hx.1 image
  have hs : R.atom s = x := blockAtom_spec R hx.1 image
  have shapeAt : ∀ s' : R.data.incidence.Atom, s' = s →
      (Out R.data R.wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ := by
    intro s' hs'
    rw [hs']
    obtain ⟨notRest, image'⟩ := singleton_context R hx.1 disjoint image hs
    exact (fixedLeaf_shapes R.data R.wf (R.data.incidence.isRegular_of_isFull R.full) s).1
      (remainder_pieceIsTwo twf R rest s notRest image' (by rw [hs]; exact hx.2.1)
        (by rw [hs]; exact hx.2.2))
  if hC : R.data.incidence.atomKind s = .C then
    twoCNode R.data R.wf s hC (shapeAt s rfl)
  else
    twoONode R.data R.wf R.full s (by
      cases h : R.data.incidence.atomKind s with
      | O => rfl
      | C => exact absurd h hC) shapeAt

/-- **Peel a `{3}` block.** -/
def threeNode (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValid B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNode R.data R.wf :=
  let x := Classical.choose v
  have hx := Classical.choose_spec v
  let s := blockAtom R hx.1 image
  have hs : R.atom s = x := blockAtom_spec R hx.1 image
  have shapeAt : ∀ s' : R.data.incidence.Atom, s' = s →
      (Out R.data R.wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ := by
    intro s' hs'
    rw [hs']
    obtain ⟨notRest, image'⟩ := singleton_context R hx.1 disjoint image hs
    exact (fixedLeaf_shapes R.data R.wf (R.data.incidence.isRegular_of_isFull R.full) s).2
      (remainder_pieceIsThree R rest s notRest image' (by rw [hs]; exact hx.2))
  if hC : R.data.incidence.atomKind s = .C then
    threeCNode R.data R.wf R.full s hC (shapeAt s rfl) B.select
  else
    threeONode R.data R.wf R.full s (by
      cases h : R.data.incidence.atomKind s with
      | O => rfl
      | C => exact absurd h hC) shapeAt B.select

/-- **Peel a degree-4 block** without affected segments. -/
def isolatedNode (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom)
    (four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNode R.data R.wf :=
  PeelNode.ofKept _ (.isolated (Finset.univ.filter (fun a => R.atom a ∉ B.atoms))
    (R.isEmpty_affected_of_four B.atoms rest twf four disjoint image))

/-- **The co-spine node of one block**, by its tag. -/
def peelNodeOfTag (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) :
    (tag : Tag) → B.tag = tag → B.Valid (Finset.univ \ rest) → Disjoint B.atoms rest →
      (∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) → PeelNode R.data R.wf
  | .two, htag, valid, disjoint, image =>
      twoNode twf R B rest (by unfold Block.Valid at valid; rw [htag] at valid; exact valid)
        disjoint image
  | .three, htag, valid, disjoint, image =>
      threeNode R B rest (by unfold Block.Valid at valid; rw [htag] at valid; exact valid)
        disjoint image
  | .isolated, htag, valid, disjoint, image =>
      isolatedNode twf R B rest
        (by unfold Block.Valid at valid; rw [htag] at valid; exact valid.2) disjoint image

/-- The co-spine node of one block. -/
def peelNode (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNode R.data R.wf :=
  peelNodeOfTag twf R B rest B.tag rfl valid disjoint image

/-! ## Readback of the selection -/

theorem erase_eq_filter (R : FreeRemainder T) {B : Finset T.incidence.Atom}
    {x : T.incidence.Atom} (hB : B = {x}) {s : R.data.incidence.Atom} (hs : R.atom s = x) :
    Finset.univ.erase s = Finset.univ.filter (fun a => R.atom a ∉ B) := by
  subst hB
  ext a
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
    Finset.mem_singleton]
  constructor
  · intro hne heq
    exact hne (R.atom.injective (heq.trans hs.symm))
  · intro hne heq
    exact hne (heq ▸ hs)

theorem twoNode_selection (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (v : TwoValid B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (twoNode twf R B rest v disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  unfold twoNode
  dsimp only
  split_ifs
  · rw [twoCNode_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtom_spec R (Classical.choose_spec v).1 image)
  · rw [twoONode_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtom_spec R (Classical.choose_spec v).1 image)

theorem threeNode_selection (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValid B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (threeNode R B rest v disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  unfold threeNode
  dsimp only
  split_ifs
  · rw [threeCNode_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtom_spec R (Classical.choose_spec v).1 image)
  · rw [threeONode_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtom_spec R (Classical.choose_spec v).1 image)

/-- **Selection readback.** The node keeps free exactly the remainder atoms
outside the block, so its fixed leaf has exactly the block's atoms. -/
theorem peelNode_selection (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (peelNode twf R B rest valid disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  have key : ∀ (tag : Tag) (htag : B.tag = tag),
      (peelNodeOfTag twf R B rest tag htag valid disjoint image).selection =
        Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
    intro tag htag
    cases tag with
    | two => exact twoNode_selection twf R B rest _ disjoint image
    | three => exact threeNode_selection R B rest _ disjoint image
    | isolated => rfl
  exact key B.tag rfl

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
