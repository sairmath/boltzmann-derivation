module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentClosure
public import Boltzmann.Molecule.Cutting.ToyFreePieceForms

/-!
# Original port forms of the actual native lower component free piece

Every port is projected through the existing free-piece port equivalence
and the native layer-cut port equivalence. Component closure and the
original induced-edge specification identify its form with the existing
free-cut form on precisely the original component atom set. Inherited
fixed ends are preserved; only new boundary ends are free.

This is an initial piece identity, not transport of a post-cleanup state
or of an entire recorded DOWN trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem same_edge_ports (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (p q : M.Port) (he : M.portEdge q = M.portEdge p) :
    p = q ∨ (M.edgeForm (M.portEdge p) = .bond ∧
      M.BondAdjacent (M.portAtom p) (M.portAtom q)) := by
  cases hf : M.edgeForm (M.portEdge p) with
  | emptyEnd =>
      have hp := (M.mem_portsOfEdge (M.portEdge p) p).mpr rfl
      rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hf] at hp
      exact False.elim (Finset.notMem_empty p hp)
  | nonemptyEnd status =>
      exact Or.inl (M.nonemptyEnd_unique_port hpath hf rfl he)
  | bond =>
      by_cases hs : M.portSide p = M.portSide q
      · exact Or.inl (M.port_eq_of_portEdge_of_portSide hpath rfl hs he rfl)
      · right
        refine ⟨rfl, ?_⟩
        cases hp : M.portSide p <;> cases hq : M.portSide q
        · exact False.elim (hs (hp.trans hq.symm))
        · exact Or.inl ⟨M.portEdge p, hf,
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩,
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩⟩
        · exact Or.inr ⟨M.portEdge p, hf,
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩,
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩⟩
        · exact False.elim (hs (hp.trans hq.symm))

private theorem layer_cut_port_form (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    (p : (data.layerCutMoleculeData hdata layer).incidence.Port) :
    (data.layerCutMoleculeData hdata layer).incidence.edgeForm
        ((data.layerCutMoleculeData hdata layer).incidence.portEdge p) =
      data.incidence.piecePortForm Finset.univ (data.layers.atomsAt layer)
        ((data.layerCutPortEquivIdentity layer).symm p).1 := by
  classical
  let M := data.incidence
  let q := (data.layerCutPortEquivIdentity layer).symm p
  have hq : M.portAtom q.1 ∈ data.layers.atomsAt layer :=
    (data.layers.mem_atomsAt layer _).mpr q.2
  let edge : data.LayerIncidentEdge layer := ⟨M.portEdge q.1, q.1, rfl, hq⟩
  change data.layerCutEdgeForm layer
      ((data.layerCutEdgeEquivIdentity layer).symm
        (data.layerCutEdgeEquivIdentity layer (data.layerPortCutEdge layer q))) = _
  rw [Equiv.symm_apply_apply]
  change data.layerIncidentEdgeForm layer edge =
    M.piecePortForm Finset.univ (data.layers.atomsAt layer) q.1
  rw [M.toy_piecePortForm_univ hdata.linePathWellFormed hC hq]
  have spec : ∀ form,
      AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1 form →
      form = if M.SegmentIntact (data.layers.atomsAt layer) edge.1
        then M.edgeForm edge.1 else .nonemptyEnd .free := by
    intro form hform
    cases hform with
    | internalBond hi =>
        have hintact := (M.toy_segmentIntact_iff_ports hC (data.layers.atomsAt layer) edge.1).mpr
          (fun r hr => hi.2 r ((M.mem_portsOfEdge _ _).mpr hr))
        rw [ite_eq_left hintact, hi.1]
    | crossingBond hc =>
        have hbroken : ¬ M.SegmentIntact (data.layers.atomsAt layer) edge.1 := by
          intro hi
          obtain ⟨r, hr, hrout⟩ := hc.2.2
          exact hrout ((M.toy_segmentIntact_iff_ports hC _ _).mp hi r
            ((M.mem_portsOfEdge _ _).mp hr))
        rw [ite_eq_right hbroken]
    | inheritedEnd hnot _ =>
        have hintact : M.SegmentIntact (data.layers.atomsAt layer) edge.1 := by
          apply (M.toy_segmentIntact_iff_ports hC _ _).mpr
          intro r hr
          rcases same_edge_ports M hdata.linePathWellFormed q.1 r hr with heq | hb
          · exact heq ▸ hq
          · exact False.elim (hnot hb.1)
        rw [ite_eq_left hintact]
  exact spec _ (data.layerIncidentEdgeForm_spec layer edge)

/-- The actual component piece retains precisely the existing original
free-cut form at every original port. No full, NoTwo or forest premise is
required, and original inherited end statuses are not reset. -/
theorem toy_layerComponent_freePiece_port_form (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let P := F.toyFreePiece A
    ∀ p : P.Port,
      let q := ((data.layerCutPortEquivIdentity layer).symm
        (F.toyFreePortEquiv A p).1).1
      M.portAtom q ∈ C ∧ P.edgeForm (P.portEdge p) = M.piecePortForm Finset.univ C q := by
  classical
  let M := data.incidence
  let D := data.layers.atomsAt layer
  let C := M.toyBondComponentAtoms D component
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
  let P := F.toyFreePiece A
  change ∀ p : P.Port, _
  intro p
  let fp := (F.toyFreePortEquiv A p).1
  let q := ((data.layerCutPortEquivIdentity layer).symm fp).1
  change M.portAtom q ∈ C ∧ P.edgeForm (P.portEdge p) = M.piecePortForm Finset.univ C q
  have atom_decode (r : F.Port) :
      ((data.layerCutAtomEquivIdentity layer).symm (F.portAtom r)).1 =
        M.portAtom ((data.layerCutPortEquivIdentity layer).symm r).1 :=
    congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).symm_apply_apply
      (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm r)))
  have hfp : F.portAtom fp ∈ A :=
    (F.mem_toyFreePiecePorts A _).mp (F.toyFreePortEquiv A p).2
  have hq : M.portAtom q ∈ C := by
    have h := (Finset.mem_filter.mp hfp).2
    rwa [atom_decode] at h
  have retained_port {r : M.Port} (hrD : M.portAtom r ∈ D)
      (he : M.portEdge r = M.portEdge q) : M.portAtom r ∈ C := by
    rcases same_edge_ports M hdata.linePathWellFormed q r he with heq | hadj
    · exact heq ▸ hq
    · exact M.toyBondComponentAtoms_closed D component hq hrD hadj.2
  have hFC := data.toy_layerCut_isCMolecule hdata hC layer
  have hFA : F.SegmentIntact A (F.portEdge fp) := by
    apply (F.toy_segmentIntact_iff_ports hFC A _).mpr
    intro r hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [atom_decode]
    apply retained_port
    · exact (data.layers.mem_atomsAt layer _).mpr
        ((data.layerCutPortEquivIdentity layer).symm r).2
    · have hnamed := (data.layerCutEdgeEquivIdentity layer).injective hr
      exact congrArg Subtype.val (Sum.inl.inj hnamed)
  have hsameIntact : M.SegmentIntact D (M.portEdge q) ↔ M.SegmentIntact C (M.portEdge q) := by
    constructor
    · intro hi
      apply (M.toy_segmentIntact_iff_ports hC C _).mpr
      intro r hr
      exact retained_port ((M.toy_segmentIntact_iff_ports hC D _).mp hi r hr) hr
    · exact fun hi => hi.mono (M.toyBondComponentAtoms_subset D component)
  have hforms : M.piecePortForm Finset.univ D q = M.piecePortForm Finset.univ C q := by
    rw [M.toy_piecePortForm_univ hdata.linePathWellFormed hC
      (M.toyBondComponentAtoms_subset D component hq),
      M.toy_piecePortForm_univ hdata.linePathWellFormed hC hq, hsameIntact]
  refine ⟨hq, ?_⟩
  have hrealized := F.toyFreePiece_edgeForm_eq_piecePortForm
    (data.layerCutMoleculeData_wellFormed hdata layer).linePathWellFormed hFC A p
  change P.edgeForm (P.portEdge p) = F.piecePortForm Finset.univ A fp at hrealized
  rw [F.piecePortForm_of_inside (F.segmentIntact_univ _) hFA] at hrealized
  exact hrealized.trans ((layer_cut_port_form data hdata hC layer fp).trans hforms)

end Boltzmann.Molecule.MoleculeData
