module

public import Boltzmann.Molecule.ExactDefinition320
public import Boltzmann.Molecule.DeletedClusterGraphComponents
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph

/-!
# Exact cluster paths avoiding one original O-atom

Source: Proposition 10.4(3), printed page 97, with Definitions 3.11 and
3.20(1c). A punctured original bond path lifts to the exact auxiliary
multigraph with that literal O-atom edge erased. The forest condition
therefore forbids switching its two serial branches. Every edge identity,
including a parallel O-atom or a loop, remains present in the argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable
variable (data : MoleculeData) (hdata : data.WellFormed)

private theorem lineAtAtom_branch (atom : data.incidence.Atom)
    (line : data.incidence.Line) (touch : data.incidence.AtomOnLine atom line) :
    let pair := data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts atom
    line = data.incidence.lineOfEdge (data.incidence.portEdge pair.first) ∨
    line = data.incidence.lineOfEdge (data.incidence.portEdge pair.second) := by
  obtain ⟨port, hp, hl⟩ := touch
  have hi : data.incidence.EdgeAtAtomOnSide atom (data.incidence.portSide port)
      (data.incidence.portEdge port) := by
    exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hp, rfl, rfl⟩
  obtain ⟨lower, upper, hs, he⟩ := hdata.linePathWellFormed.exists_serialAt_of_incidence hi
  have owner : data.incidence.lineOfEdge lower = line := by
    rcases he with he | he
    · exact he ▸ hl
    · exact hs.2.2.trans (he ▸ hl)
  exact owner ▸ (data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts atom).serialBranch_line_eq_first_or_second hs

private theorem layerLine_cluster_eq_of_val_eq
    (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) (same : first.1 = second.1) :
    data.exactLayerClusterOfLine layer first = data.exactLayerClusterOfLine layer second :=
  congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same)

private theorem exact_without_atom_local
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (atom : data.incidence.Atom) (inLayer : data.layers.atomLayer atom = layer)
    (different : atom ≠ omitted.1.1)
    (first second : data.ExactLayerLine layer)
    (firstOn : data.incidence.AtomOnLine atom first.1)
    (secondOn : data.incidence.AtomOnLine atom second.1) :
    ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
      (Finset.univ.erase omitted)).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
  cases kind : data.incidence.atomKind atom with
  | C =>
      have heq : data.exactLayerClusterOfLine layer first =
          data.exactLayerClusterOfLine layer second := by
        rw [data.exactLayerClusterOfLine_eq_iff]
        exact Relation.EqvGen.rel _ _ ⟨atom, inLayer, kind, firstOn, secondOn⟩
      rw [heq]
      exact Relation.EqvGen.refl _
  | O =>
      let actual : data.LayerOAtom layer := ⟨⟨atom, kind⟩, inLayer⟩
      have hne : actual ≠ omitted := by
        intro eq
        exact different (congrArg (fun a : data.LayerOAtom layer => a.1.1) eq)
      let pair := data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts atom
      let f := data.exactLayerClusterOfOBottomPort hdata layer actual ⟨pair.first, pair.first_mem⟩
      let s := data.exactLayerClusterOfOBottomPort hdata layer actual ⟨pair.second, pair.second_mem⟩
      have joined : ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
          (Finset.univ.erase omitted)).SameComponent f s := by
        apply Relation.EqvGen.rel _ _
        exact ⟨⟨actual, by simp [hne]⟩,
          data.exactLayerAuxiliaryClusterEndpoints_eq_pair hdata layer actual pair⟩
      have fstCases := data.lineAtAtom_branch hdata atom first.1 firstOn
      have sndCases := data.lineAtAtom_branch hdata atom second.1 secondOn
      have fstEq : data.exactLayerClusterOfLine layer first = f ∨
          data.exactLayerClusterOfLine layer first = s := by
        rcases fstCases with hh | hh
        · exact Or.inl (data.layerLine_cluster_eq_of_val_eq layer _ _ hh)
        · exact Or.inr (data.layerLine_cluster_eq_of_val_eq layer _ _ hh)
      have sndEq : data.exactLayerClusterOfLine layer second = f ∨
          data.exactLayerClusterOfLine layer second = s := by
        rcases sndCases with hh | hh
        · exact Or.inl (data.layerLine_cluster_eq_of_val_eq layer _ _ hh)
        · exact Or.inr (data.layerLine_cluster_eq_of_val_eq layer _ _ hh)
      rcases fstEq with hf | hf <;> rcases sndEq with hs | hs
      · rw [hf, hs]; exact Relation.EqvGen.refl _
      · rw [hf, hs]; exact joined
      · rw [hf, hs]; exact Relation.EqvGen.symm _ _ joined
      · rw [hf, hs]; exact Relation.EqvGen.refl _


private theorem exact_without_atom_path
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    {a b : data.incidence.AtomIn ((data.layers.atomsAt layer).erase omitted.1.1)}
    (path : data.incidence.SameBondComponentWithin
      ((data.layers.atomsAt layer).erase omitted.1.1) a b) :
    ∀ first second : data.ExactLayerLine layer,
      data.incidence.AtomOnLine a.1 first.1 → data.incidence.AtomOnLine b.1 second.1 →
      ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
        (Finset.univ.erase omitted)).SameComponent
        (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
  have inLayer (v : data.incidence.AtomIn ((data.layers.atomsAt layer).erase omitted.1.1)) :
      data.layers.atomLayer v.1 = layer :=
    (data.layers.mem_atomsAt _ _).mp (Finset.mem_erase.mp v.2).2
  have different (v : data.incidence.AtomIn ((data.layers.atomsAt layer).erase omitted.1.1)) :
      v.1 ≠ omitted.1.1 := (Finset.mem_erase.mp v.2).1
  induction path with
  | rel u v adjacent =>
      intro first second hf hs
      obtain ⟨edge, hu, hv⟩ : ∃ edge : data.incidence.Edge,
          data.incidence.AtomOnLine u.1 (data.incidence.lineOfEdge edge) ∧
          data.incidence.AtomOnLine v.1 (data.incidence.lineOfEdge edge) := by
        rcases adjacent with ⟨edge, hp⟩ | ⟨edge, hp⟩
        · exact ⟨edge, data.incidence.parentVia_atomsOnLine hp⟩
        · exact ⟨edge, (data.incidence.parentVia_atomsOnLine hp).symm⟩
      let middle := data.exactLayerLineOfAtomOnLine hdata layer u.1 (inLayer u)
        (data.incidence.lineOfEdge edge) hu
      exact Relation.EqvGen.trans _ _ _
        (data.exact_without_atom_local hdata layer omitted u.1 (inLayer u) (different u)
          first middle hf hu)
        (data.exact_without_atom_local hdata layer omitted v.1 (inLayer v) (different v)
          middle second hv hs)
  | refl u =>
      intro first second hf hs
      exact data.exact_without_atom_local hdata layer omitted u.1 (inLayer u) (different u)
        first second hf hs
  | symm u v _ ih =>
      intro first second hf hs
      exact Relation.EqvGen.symm _ _ (ih second first hs hf)
  | trans u v w _ _ ih₁ ih₂ =>
      intro first second hf hs
      let pair := data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts v.1
      have hm := data.atomOnLine_lineOfEdge_portEdge pair.first_mem
      let middle := data.exactLayerLineOfAtomOnLine hdata layer v.1 (inLayer v)
        (data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) hm
      exact Relation.EqvGen.trans _ _ _ (ih₁ first middle hf hm) (ih₂ middle second hm hs)


private theorem exact_without_atom_same_line
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (first second : data.ExactLayerLine layer)
    (hf : data.incidence.AtomOnLine omitted.1.1 first.1)
    (hs : data.incidence.AtomOnLine omitted.1.1 second.1)
    (path : ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
      (Finset.univ.erase omitted)).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second)) :
    first.1 = second.1 := by
  let G := data.exactLayerAuxiliaryClusterMultigraph hdata layer
  let pair := data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts omitted.1.1
  let f := data.exactLayerClusterOfOBottomPort hdata layer omitted ⟨pair.first, pair.first_mem⟩
  let s := data.exactLayerClusterOfOBottomPort hdata layer omitted ⟨pair.second, pair.second_mem⟩
  have connects : G.Connects omitted f s :=
    data.exactLayerAuxiliaryClusterEndpoints_eq_pair hdata layer omitted pair
  have impossible (p : (G.edgeSubgraph (Finset.univ.erase omitted)).SameComponent f s) : False := by
    have pos := G.toy_circuitRank_pos_of_erase_connected omitted f s connects p
    have zero := G.circuitRank_eq_zero_iff_isForest.mpr forest
    omega
  rcases data.lineAtAtom_branch hdata omitted.1.1 first.1 hf with hf | hf <;>
    rcases data.lineAtAtom_branch hdata omitted.1.1 second.1 hs with hs | hs
  · exact hf.trans hs.symm
  · have hf' : data.exactLayerClusterOfLine layer first = f :=
      data.layerLine_cluster_eq_of_val_eq layer _ _ hf
    have hs' : data.exactLayerClusterOfLine layer second = s :=
      data.layerLine_cluster_eq_of_val_eq layer _ _ hs
    exact False.elim (impossible (hf' ▸ hs' ▸ path))
  · have hf' : data.exactLayerClusterOfLine layer first = s :=
      data.layerLine_cluster_eq_of_val_eq layer _ _ hf
    have hs' : data.exactLayerClusterOfLine layer second = f :=
      data.layerLine_cluster_eq_of_val_eq layer _ _ hs
    exact False.elim (impossible (Relation.EqvGen.symm _ _ (hf' ▸ hs' ▸ path)))
  · exact hf.trans hs.symm

/-- A connection avoiding one genuine layer O-atom cannot switch its serial
branches when the exact auxiliary multigraph is a forest. -/
theorem exactLayer_line_eq_of_connection_avoiding_O
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (first second : data.incidence.Line)
    (hf : data.incidence.AtomOnLine omitted.1.1 first)
    (hs : data.incidence.AtomOnLine omitted.1.1 second)
    (connection : data.incidence.LinesConnectedVia
      ((data.layers.atomsAt layer).erase omitted.1.1) first second) :
    first = second := by
  let fl := data.exactLayerLineOfAtomOnLine hdata layer omitted.1.1 omitted.2 first hf
  let sl := data.exactLayerLineOfAtomOnLine hdata layer omitted.1.1 omitted.2 second hs
  obtain ⟨a, b, ha, hb, hal, hbl, path⟩ := connection
  exact data.exact_without_atom_same_line hdata layer omitted forest fl sl hf hs
    (data.exact_without_atom_path hdata layer omitted path fl sl hal hbl)

include hdata in
private theorem serial_of_same_line
    (atom : data.incidence.Atom) (first second : data.incidence.Edge)
    (different : first ≠ second)
    (hf : ∃ side, data.incidence.EdgeAtAtomOnSide atom side first)
    (hs : ∃ side, data.incidence.EdgeAtAtomOnSide atom side second)
    (same : data.incidence.lineOfEdge first = data.incidence.lineOfEdge second) :
    data.incidence.SerialAt atom first second ∨ data.incidence.SerialAt atom second first := by
  obtain ⟨fs, hf⟩ := hf
  obtain ⟨ss, hs⟩ := hs
  obtain ⟨fl, fu, fserial, fwhere⟩ := hdata.linePathWellFormed.exists_serialAt_of_incidence hf
  obtain ⟨sl, su, sserial, swhere⟩ := hdata.linePathWellFormed.exists_serialAt_of_incidence hs
  have fo : data.incidence.lineOfEdge fl = data.incidence.lineOfEdge first := by
    rcases fwhere with hh | hh
    · exact congrArg data.incidence.lineOfEdge hh.symm
    · exact fserial.2.2.trans (congrArg data.incidence.lineOfEdge hh.symm)
  have so : data.incidence.lineOfEdge sl = data.incidence.lineOfEdge first := by
    rcases swhere with hh | hh
    · exact (congrArg data.incidence.lineOfEdge hh.symm).trans same.symm
    · exact sserial.2.2.trans ((congrArg data.incidence.lineOfEdge hh.symm).trans same.symm)
  have eq := RawIncidence.serialAt_edges_eq_of_same_atom_line hdata.linePathWellFormed
    fo so fserial sserial
  rcases fwhere with fh | fh <;> rcases swhere with sh | sh
  · exact False.elim (different (fh.trans (eq.1.trans sh.symm)))
  · exact Or.inl (fh.symm ▸ sh.symm ▸ eq.2 ▸ fserial)
  · exact Or.inr (fh.symm ▸ sh.symm ▸ eq.1 ▸ fserial)
  · exact False.elim (different (fh.trans (eq.2.trans sh.symm)))

/-- Local cycle seriality retains the two distinct original incident edges
and the actual alternative atom path avoiding this O-atom. -/
theorem exactLayer_serial_at_O_of_avoiding_connection
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (first second : data.incidence.Edge) (different : first ≠ second)
    (hf : ∃ side, data.incidence.EdgeAtAtomOnSide omitted.1.1 side first)
    (hs : ∃ side, data.incidence.EdgeAtAtomOnSide omitted.1.1 side second)
    (connection : data.incidence.LinesConnectedVia
      ((data.layers.atomsAt layer).erase omitted.1.1)
      (data.incidence.lineOfEdge first) (data.incidence.lineOfEdge second)) :
    data.incidence.SerialAt omitted.1.1 first second ∨
      data.incidence.SerialAt omitted.1.1 second first := by
  have fline := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hf.choose_spec
  have sline := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hs.choose_spec
  exact data.serial_of_same_line hdata omitted.1.1 first second different hf hs
    (data.exactLayer_line_eq_of_connection_avoiding_O hdata layer omitted forest _ _
      fline sline connection)


/-- The original punctured bond path as a path of the exact O-edge-deleted
cluster multigraph. This interface allows composing at a retained line
without requiring the punctured atom set to be convex along that line. -/
theorem exactLayer_deletedO_sameComponent_of_bond_path
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    {a b : data.incidence.AtomIn ((data.layers.atomsAt layer).erase omitted.1.1)}
    (path : data.incidence.SameBondComponentWithin
      ((data.layers.atomsAt layer).erase omitted.1.1) a b)
    (first second : data.ExactLayerLine layer)
    (hf : data.incidence.AtomOnLine a.1 first.1)
    (hs : data.incidence.AtomOnLine b.1 second.1) :
    ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
      (Finset.univ.erase omitted)).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) :=
  data.exact_without_atom_path hdata layer omitted path first second hf hs

/-- The exact forest forces seriality from a path in the graph with the
literal O-edge erased, including returns overlapping an original ov-segment. -/
theorem exactLayer_serial_at_O_of_deleted_graph_connection
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (first second : data.incidence.Edge) (different : first ≠ second)
    (hf : ∃ side, data.incidence.EdgeAtAtomOnSide omitted.1.1 side first)
    (hs : ∃ side, data.incidence.EdgeAtAtomOnSide omitted.1.1 side second)
    (fl sl : data.ExactLayerLine layer)
    (flval : fl.1 = data.incidence.lineOfEdge first)
    (slval : sl.1 = data.incidence.lineOfEdge second)
    (connection : ((data.exactLayerAuxiliaryClusterMultigraph hdata layer).edgeSubgraph
      (Finset.univ.erase omitted)).SameComponent
      (data.exactLayerClusterOfLine layer fl) (data.exactLayerClusterOfLine layer sl)) :
    data.incidence.SerialAt omitted.1.1 first second ∨
      data.incidence.SerialAt omitted.1.1 second first := by
  have fline := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hf.choose_spec
  have sline := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide hs.choose_spec
  have same := data.exact_without_atom_same_line hdata layer omitted forest fl sl
    (flval.symm ▸ fline) (slval.symm ▸ sline) connection
  exact data.serial_of_same_line hdata omitted.1.1 first second different hf hs
    (flval.symm.trans (same.trans slval))

end
end Boltzmann.Molecule.MoleculeData
