module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixEdges
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixSerialPairing
public import Boltzmann.Molecule.Cutting.ToyLineTraversalIndices

/-!
# The literal original-prefix port-to-edge square

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(2), (5),
Definitions 3.7--3.8 and Definition 3.17 with its complete Footnote 6
and final all-O-deletion paragraph, printed pages 25--30.

The independently proved actual word-edge decoder and actual word-port
decoder commute with the ORIGINAL port-to-edge map. At one event and
participant slot, the literal touch-rank inverse identifies that event
in the same chosen original prefix used by the edge decoder. Its actual
indexed traversal supplies both adjacent edges. The already proved
port-serial-pair transport and original same-atom/same-line uniqueness
then identify BOTH of these edges with the decoded original port edges.

One genuine prefix is used for both gaps; no port-edge agreement, source
word bijection, orientation matching or additional prefix choice is
assumed. The retained-edge witness comes from the decoded port's actual
strict-past atom. A port always lies on a touched line, so no synthetic
empty edge is substituted for an original incident edge.

This is one exact raw-incidence square, not an edge-status, layer-lifespan,
initial-link or RawIncidenceIso theorem. Original fixed/free distinctions
and initial links have not been erased. No full-molecule premise, oracle
acceptance, terminal-germ identification or uncapped layer claim is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem serialAt_of_portPair {raw : RawIncidence} {atom : raw.Atom}
    {bottom top : raw.Port} (pair : raw.Definition73SerialPairAt atom bottom top) :
    raw.SerialAt atom (raw.portEdge bottom) (raw.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge pair.1, ?_, pair.2.2⟩
  rw [raw.edgeAtAtomOnSide_iff]
  exact ⟨top, ((raw.mem_topPortsAt atom top).mp pair.2.1).1,
    ((raw.mem_topPortsAt atom top).mp pair.2.1).2, rfl⟩

private theorem word_ports_at_touchRank {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (event : Fin word.length) (slot : Bool) :
    let particle := physicalCollisionWordParticipant word event slot
    let index : Fin (physicalCollisionWordTouchCount word particle) :=
      ⟨physicalCollisionWordRank word event slot,
        physicalCollisionWordRank_lt_touchCount word event slot⟩
    physicalCollisionWordTouchEvent word particle index = event ∧
      (physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, slot, .bottom)) =
        physicalCollisionWordGapEdge word particle index.castSucc ∧
      (physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, slot, .top)) =
        physicalCollisionWordGapEdge word particle index.succ := by
  let particle := physicalCollisionWordParticipant word event slot
  let index : Fin (physicalCollisionWordTouchCount word particle) :=
    ⟨physicalCollisionWordRank word event slot,
      physicalCollisionWordRank_lt_touchCount word event slot⟩
  change physicalCollisionWordTouchEvent word particle index = event ∧
    (physicalCollisionWordRawIncidence word).portEdge
        (physicalCollisionWordPortEquivIdentity word (event, slot, .bottom)) =
      physicalCollisionWordGapEdge word particle index.castSucc ∧
    (physicalCollisionWordRawIncidence word).portEdge
        (physicalCollisionWordPortEquivIdentity word (event, slot, .top)) =
      physicalCollisionWordGapEdge word particle index.succ
  have member : event ∈ physicalCollisionWordTouches word particle := by
    cases slot <;> simp [particle, physicalCollisionWordTouches]
  refine ⟨orderEmbOfFin_finiteTouchRank
    (physicalCollisionWordTouches word particle) event member, ?_, ?_⟩
  · rw [physicalCollisionWordRawIncidence_portEdge_naming]
    apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
    exact (physicalCollisionWordPortEdge_eq_iff word event slot .bottom
      ⟨particle, index.castSucc⟩).mpr ⟨rfl, rfl⟩
  · rw [physicalCollisionWordRawIncidence_portEdge_naming]
    apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
    exact (physicalCollisionWordPortEdge_eq_iff word event slot .top
      ⟨particle, index.succ⟩).mpr ⟨rfl, rfl⟩

private theorem traversal_serialAt_of_atomList {raw : RawIncidence}
    {incoming top : raw.Edge} {start : raw.Atom}
    (initial : raw.LineTraversal incoming start top) {count : ℕ}
    (atoms : Fin count → raw.Atom) (atomList : initial.atoms = List.ofFn atoms)
    (lengthEq : initial.edges.length = count + 1) (index : Fin count) :
    raw.SerialAt (atoms index)
      (initial.edges.get (Fin.cast lengthEq.symm index.castSucc))
      (initial.edges.get (Fin.cast lengthEq.symm index.succ)) := by
  have atomLength : initial.atoms.length = count := by
    rw [atomList, List.length_ofFn]
  have bound : index.val < initial.atoms.length := by
    rw [atomLength]
    exact index.isLt
  let actualIndex : Fin initial.atoms.length := ⟨index.val, bound⟩
  have atomReader : initial.atoms.get actualIndex = atoms index := by
    change initial.atoms[index.val] = atoms index
    simp only [atomList, List.getElem_ofFn]
  have serial := initial.toy_serialAt_get actualIndex
  change raw.SerialAt (initial.atoms.get actualIndex)
    (initial.edges.get (Fin.cast lengthEq.symm index.castSucc))
    (initial.edges.get (Fin.cast lengthEq.symm index.succ)) at serial
  rw [atomReader] at serial
  exact serial

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "PortEquiv" => definition73OriginalTargetPrefixPortEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "EdgeEquiv" => definition73OriginalTargetPrefixEdgeEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))

/-- The SAME actual edge decoder sends each actual word port edge to the
literal original edge of its SAME decoded port. Its original retained-edge
membership is derived from that port's strict-past atom, not supplied. -/
theorem definition73OriginalTargetPrefixEdgeEquiv_portEdge
    (port : (WordRaw).Port) :
    (EdgeEquiv) ((WordRaw).portEdge port) =
      Sum.inl ⟨target.incidence.portEdge ((PortEquiv) port).1, by
        refine ⟨((PortEquiv) port).1, rfl, ?_⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          ((PortEquiv) port).2⟩ := by
  obtain ⟨⟨event, slot, side⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity Word).surjective port
  let particle := physicalCollisionWordParticipant Word event slot
  let index : Fin (physicalCollisionWordTouchCount Word particle) :=
    ⟨physicalCollisionWordRank Word event slot,
      physicalCollisionWordRank_lt_touchCount Word event slot⟩
  have rankReaders := word_ports_at_touchRank Word event slot
  change physicalCollisionWordTouchEvent Word particle index = event ∧
    (WordRaw).portEdge
        (physicalCollisionWordPortEquivIdentity Word (event, slot, .bottom)) =
      physicalCollisionWordGapEdge Word particle index.castSucc ∧
    (WordRaw).portEdge
        (physicalCollisionWordPortEquivIdentity Word (event, slot, .top)) =
      physicalCollisionWordGapEdge Word particle index.succ at rankReaders
  let wordBottom := physicalCollisionWordPortEquivIdentity Word (event, slot, .bottom)
  let wordTop := physicalCollisionWordPortEquivIdentity Word (event, slot, .top)
  let sourceBottom := ((PortEquiv) wordBottom).1
  let sourceTop := ((PortEquiv) wordTop).1
  have sourcePair : target.incidence.Definition73SerialPairAt
      ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1
      sourceBottom sourceTop :=
    (definition73OriginalTargetPrefixPortEquiv_serialPair_iff hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query
        (physicalCollisionWordAtomEquivIdentity Word event) wordBottom wordTop).mpr
          (physicalCollisionWordRawIncidence_serialPair Word event slot)
  have sourceSerial := serialAt_of_portPair sourcePair
  have sourceOwner : target.incidence.lineOfEdge (target.incidence.portEdge sourceBottom) =
      labels.symm particle := by
    apply labels.injective
    have reader := definition73OriginalTargetPrefixPortEquiv_physicalOwner hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query wordBottom
    simpa only [sourceBottom, wordBottom, particle,
      physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using reader
  have intersects : target.incidence.LineIntersectsAtomSet Selected (labels.symm particle) := by
    refine ⟨target.incidence.portAtom sourceBottom, ?_, sourceBottom, rfl, sourceOwner⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ((PortEquiv) wordBottom).2
  obtain ⟨start, upper, initial, _, edgeFiber, atomList, lengthEq, gapReader⟩ :=
    definition73OriginalTargetPrefixEdgeEquiv_chronologicalGaps hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query particle intersects
  have indexedSerial := traversal_serialAt_of_atomList initial
    (fun touch : Fin (physicalCollisionWordTouchCount Word particle) =>
      ((AtomEquiv) (physicalCollisionWordTouchAtom Word particle touch)).1)
    atomList lengthEq index
  have sameEventSerial : target.incidence.SerialAt
      ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity Word event)).1
      (initial.edges.get (Fin.cast lengthEq.symm index.castSucc))
      (initial.edges.get (Fin.cast lengthEq.symm index.succ)) := by
    simpa only [physicalCollisionWordTouchAtom, rankReaders.1] using indexedSerial
  have indexedOwner : target.incidence.lineOfEdge
      (initial.edges.get (Fin.cast lengthEq.symm index.castSucc)) = labels.symm particle :=
    ((edgeFiber _).mp (List.get_mem initial.edges _)).1
  have sameEdges := target.incidence.serialAt_edges_eq_of_same_atom_line
    hWF.linePathWellFormed sourceOwner indexedOwner sourceSerial sameEventSerial
  obtain ⟨bottomRetained, bottomReader⟩ := gapReader index.castSucc
  obtain ⟨topRetained, topReader⟩ := gapReader index.succ
  cases side with
  | bottom =>
      calc
        _ = (EdgeEquiv) (physicalCollisionWordGapEdge Word particle index.castSucc) :=
          congrArg (EdgeEquiv) rankReaders.2.1
        _ = Sum.inl ⟨initial.edges.get (Fin.cast lengthEq.symm index.castSucc),
            bottomRetained⟩ := bottomReader
        _ = _ := by
          apply congrArg Sum.inl
          apply Subtype.ext
          exact sameEdges.1.symm
  | top =>
      calc
        _ = (EdgeEquiv) (physicalCollisionWordGapEdge Word particle index.succ) :=
          congrArg (EdgeEquiv) rankReaders.2.2
        _ = Sum.inl ⟨initial.edges.get (Fin.cast lengthEq.symm index.succ),
            topRetained⟩ := topReader
        _ = _ := by
          apply congrArg Sum.inl
          apply Subtype.ext
          exact sameEdges.2.symm

end

end Boltzmann.Molecule.MoleculeData.WellFormed
