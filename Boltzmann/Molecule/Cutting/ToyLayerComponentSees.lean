module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentPortIncidence
public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure

/-!
# Exact outward incidence in a native temporal component free piece

The existing atom and port equivalences preserve and reflect SeesAtom.
In C-incidence, each O-serial chain is reflexive on its original edge.
The proof transports the actual opposite-side port, including its original
atom and edge identity, in both directions. It is independent of a cutting
state and requires no fullness, NoTwo, forest, or target relation certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- A port of the actual native component free piece sees an actual retained
atom exactly when its original port sees the same original atom. Both
outward directions and the actual opposite-side incidence are preserved.
Only ordinary source well-formedness and source C-incidence are assumed. -/
theorem toy_layerComponent_seesAtom (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
    ∀ (p : G.Port) (n : G.Atom),
      G.SeesAtom p n ↔ M.SeesAtom (Eport p).1 (Eatom n).1 := by
  classical
  intro M F C A G Eatom Eport p n
  have hGC : G.IsCMolecule :=
    F.toyFreePiece_isCMolecule (data.toy_layerCut_isCMolecule hdata hC layer) A
  have hatom (r : G.Port) : (Eatom (G.portAtom r)).1 = M.portAtom (Eport r).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component r p).1
  have hside (r : G.Port) : G.portSide r = M.portSide (Eport r).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component r p).2.1
  have hedge (r : G.Port) : G.portEdge r = G.portEdge p ↔
      M.portEdge (Eport r).1 = M.portEdge (Eport p).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component r p).2.2
  have incidence (side : Side) : G.EdgeAtAtomOnSide n side (G.portEdge p) ↔
      M.EdgeAtAtomOnSide (Eatom n).1 side (M.portEdge (Eport p).1) := by
    constructor
    · intro h
      obtain ⟨r, hrn, hrs, hre⟩ := (G.edgeAtAtomOnSide_iff _ _ _).mp h
      apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      refine ⟨(Eport r).1, ?_, (hside r).symm.trans hrs, (hedge r).mp hre⟩
      exact (hatom r).symm.trans (congrArg (fun a => (Eatom a).1) hrn)
    · intro h
      obtain ⟨original, horiginalAtom, horiginalSide, horiginalEdge⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp h
      have hmem : original ∈ M.toyFreePiecePorts C :=
        (M.mem_toyFreePiecePorts C original).mpr (horiginalAtom.symm ▸ (Eatom n).2)
      let r : G.Port := Eport.symm ⟨original, hmem⟩
      have hr : (Eport r).1 = original := by
        simp only [r, Equiv.apply_symm_apply]
      apply (G.edgeAtAtomOnSide_iff _ _ _).mpr
      refine ⟨r, ?_, ?_, ?_⟩
      · apply Eatom.injective
        apply Subtype.ext
        rw [hatom r, hr]
        exact horiginalAtom
      · rw [hside r, hr]
        exact horiginalSide
      · apply (hedge r).mpr
        rw [hr]
        exact horiginalEdge
  constructor
  · rintro (⟨hs, edge, hi, hc⟩ | ⟨hs, edge, hi, hc⟩)
    · have he := G.toy_oSerialChain_eq hGC hc
      subst edge
      exact Or.inl ⟨(hside p).symm.trans hs, M.portEdge (Eport p).1,
        (incidence .top).mp hi, Relation.ReflTransGen.refl⟩
    · have he := G.toy_oSerialChain_eq hGC hc
      subst edge
      exact Or.inr ⟨(hside p).symm.trans hs, M.portEdge (Eport p).1,
        (incidence .bottom).mp hi, Relation.ReflTransGen.refl⟩
  · rintro (⟨hs, edge, hi, hc⟩ | ⟨hs, edge, hi, hc⟩)
    · have he := M.toy_oSerialChain_eq hC hc
      subst edge
      exact Or.inl ⟨(hside p).trans hs, G.portEdge p,
        (incidence .top).mpr hi, Relation.ReflTransGen.refl⟩
    · have he := M.toy_oSerialChain_eq hC hc
      subst edge
      exact Or.inr ⟨(hside p).trans hs, G.portEdge p,
        (incidence .bottom).mpr hi, Relation.ReflTransGen.refl⟩

end Boltzmann.Molecule.MoleculeData
