module

public import Boltzmann.Molecule.Cutting.ToyGoodnessCarriers
public import Boltzmann.Molecule.Cutting.ToyFreePiecePath
public import Boltzmann.Molecule.Cutting.ToyLayerChainRoots

/-!
# An existing free piece supplying one isolated lower collision

This file extracts the original isolated atom 4 from `ToyLayerChainFixture.raw 2`.
The raw piece is the existing `toyFreePiece` construction, with its actual
source-subset identity equivalences. Its retained original ports are 16--19,
edges 11--14, and lines 3 and 4. No new raw incidence model is introduced.

The inherited layer data has one lower atom and two root lines. This is an
ordinary finite molecule with zero initial links, not a trajectory or an
unconditional F-membership certificate. It can be supplied to the native
disjoint-union construction after choosing labels disjoint from another source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathIsolated

open ToyLayerChainFixture

noncomputable section

/-- The actual singleton subset of the existing chain's original atom carrier. -/
def atoms : Finset (raw 2).Atom := {⟨4⟩}

/-- A specialization of the existing free-piece construction. -/
abbrev piece : RawIncidence := (raw 2).toyFreePiece atoms

/-- The retained ports are these four original identities. -/
theorem source_ports :
    (raw 2).toyFreePiecePorts atoms = {⟨16⟩, ⟨17⟩, ⟨18⟩, ⟨19⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  simp only [RawIncidence.mem_toyFreePiecePorts, atoms, Finset.mem_singleton,
    Finset.mem_insert, raw, Identity.mk.injEq, Fin.ext_iff]
  change p < 20 at hp
  change (p / 4 = 4 ↔ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19)
  omega

/-- The retained edges are these four original identities. -/
theorem source_edges :
    (raw 2).toyFreePieceEdges atoms = {⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨14⟩} := by
  rw [RawIncidence.toyFreePieceEdges, source_ports]
  simp [raw]

/-- The retained particle lines are the original lines 3 and 4. -/
theorem source_lines :
    (raw 2).toyFreePieceLines atoms = {⟨3⟩, ⟨4⟩} := by
  rw [RawIncidence.toyFreePieceLines, source_edges]
  ext l
  simp [raw]

/-- Every piece atom maps to the same literal original atom. -/
theorem atom_source (a : piece.Atom) :
    ((raw 2).toyFreeAtomEquiv atoms a).1 = ⟨4⟩ :=
  Finset.mem_singleton.mp ((raw 2).toyFreeAtomEquiv atoms a).2

/-- Every retained edge maps to one of the displayed original edges. -/
theorem edge_source (e : piece.Edge) :
    ((raw 2).toyFreeEdgeEquiv atoms e).1 ∈
      ({⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨14⟩} : Finset (raw 2).Edge) := by
  rw [← source_edges]
  exact ((raw 2).toyFreeEdgeEquiv atoms e).2

/-- Every retained line maps to one of the displayed original lines. -/
theorem line_source (l : piece.Line) :
    ((raw 2).toyFreeLineEquiv atoms l).1 ∈
      ({⟨3⟩, ⟨4⟩} : Finset (raw 2).Line) := by
  rw [← source_lines]
  exact ((raw 2).toyFreeLineEquiv atoms l).2

/-- The counts are computed from the actual retained subsets. -/
theorem carrier_counts :
    piece.atomCount = 1 ∧ piece.portCount = 4 ∧ piece.edgeCount = 4 ∧
      piece.lineCount = 2 ∧ piece.linkCount = 0 := by
  change atoms.card = 1 ∧ ((raw 2).toyFreePiecePorts atoms).card = 4 ∧
    ((raw 2).toyFreePieceEdges atoms).card = 4 ∧
    ((raw 2).toyFreePieceLines atoms).card = 2 ∧ _ = 0
  rw [source_ports, source_edges, source_lines]
  norm_num [atoms, raw, Identity.mk.injEq, Fin.ext_iff]
  rfl

/-- The chosen source atom has no child, so its singleton is lower closed. -/
theorem source_noBottom : (raw 2).ToyNoBottom atoms := by
  intro a ha child hparent
  have ha' : a = (⟨4⟩ : (raw 2).Atom) := Finset.mem_singleton.mp ha
  have hbound := (parent_increases 2 hparent).2
  rw [ha'] at hbound
  norm_num at hbound

theorem isFull : piece.IsFull :=
  (raw 2).toyFreePiece_isFull (full 2) atoms

theorem isCMolecule : piece.IsCMolecule :=
  (raw 2).toyFreePiece_isCMolecule (cmolecule 2) atoms

theorem linePath : piece.LinePathWellFormed :=
  (raw 2).toyFreePiece_linePath (linePathWellFormed 2 (by omega))
    (cmolecule 2) source_noBottom

theorem twoTopPorts : piece.AtomsHaveTwoTopPorts :=
  (raw 2).toyFreePiece_twoTopPorts (twoTop 2) atoms

theorem twoBottomPorts : piece.AtomsHaveTwoBottomPorts :=
  (raw 2).toyFreePiece_twoBottomPorts (twoBottom 2) atoms

theorem acyclic : piece.ParentAcyclic :=
  (raw 2).toyFreePiece_parentAcyclic (linePathWellFormed 2 (by omega))
    (cmolecule 2) (parentAcyclic 2) atoms

/-- The source no-parallel-segment theorem is applied only to the already
proved fixed fixture, then transported through the actual free-piece maps. -/
theorem noTwoOvSegments : piece.NoTwoOvSegments :=
  (raw 2).toyFreePiece_noTwoOvSegments (cmolecule 2) (noTwo 2 (by omega)) atoms

/-- Every retained edge keeps its original free nonempty-end form. -/
theorem edge_form (e : piece.Edge) : piece.edgeForm e = .nonemptyEnd .free := by
  rw [RawIncidence.toyFreePiece_edgeForm]
  split_ifs
  · have he := edge_source e
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he <;> rw [he] <;> norm_num [raw]
  · rfl

/-- The exact free piece has no bond, including no self-bond. -/
theorem no_bond (e : piece.BondEdge) : False := by
  have h := e.2
  rw [edge_form] at h
  contradiction

/-- Existing layer-reader transport, with the physical interval unchanged. -/
abbrev layers : LayerData piece :=
  (raw 2).toyFreeLayerReaders (ToyLayerChainFixture.layers 2) atoms

theorem atom_layer (a : piece.Atom) : layers.atomLayer a = bounds.bottom := by
  change (ToyLayerChainFixture.layers 2).atomLayer
    ((raw 2).toyFreeAtomEquiv atoms a).1 = _
  rw [atom_source]
  rfl

theorem start_layer (l : piece.Line) : layers.startLayer l = bounds.bottom := rfl

theorem finish_layer (l : piece.Line) : layers.finishLayer l = .rootSentinel := by
  change (ToyLayerChainFixture.layers 2).finishLayer
    ((raw 2).toyFreeLineEquiv atoms l).1 = _
  have hl := line_source l
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with hl | hl <;> rw [hl] <;> rfl

theorem layerWellFormed : layers.WellFormed := by
  constructor
  · intro parent child _
    rw [atom_layer, atom_layer]
  · intro a l _
    rw [start_layer, atom_layer, finish_layer]
    exact ⟨le_rfl, trivial⟩

/-- Both retained original lines are genuine roots. -/
theorem all_roots (l : piece.Line) : layers.IsRootLine l := finish_layer l

/-- Ordinary data on the existing piece, whose original link carrier is empty. -/
abbrev data : MoleculeData where
  incidence := piece
  layers := layers
  links := ⟨fun link => Fin.elim0 link.val⟩

theorem wellFormed : data.WellFormed :=
  ⟨linePath, twoTopPorts, twoBottomPorts, acyclic, layerWellFormed,
    ⟨fun first => Fin.elim0 first.val, fun link => Fin.elim0 link.val,
      fun link => Fin.elim0 link.val⟩⟩

end

end Boltzmann.Molecule.ToyPathIsolated
