module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentForms
public import Boltzmann.Molecule.Cutting.ToyLayerComponentPortIncidence
public import Boltzmann.Molecule.Cutting.ToyRefinementNested

/-!
# Current-state port forms in an actual temporal component free piece

After original atoms B inside a component C have been removed, the next
free cut T is evaluated in the actual surviving state. The component's
atom and port equivalences identify this evaluation with the original
ambient state univ \ B. The proof compares actual segment incidences and
reuses the established nested free-cut theorem; it never resets a fixed end.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Removing original B inside the native component, then cutting original
T from its remainder, has exactly the original ambient current-state port
form. The atom and port maps are the existing explicit carrier equivalences.
No full, NoTwo, forest, output-shape or port-form certificate is assumed. -/
theorem toy_layerComponent_current_piecePortForm (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom), B ⊆ C → T ⊆ C \ B →
      ∀ p : G.Port, M.portAtom (Eport p).1 ∈ T →
        G.piecePortForm (pull (C \ B)) (pull T) p =
          M.piecePortForm (Finset.univ \ B) T (Eport p).1 := by
  classical
  intro M C F A G Eatom Eport pull B T hBC hTC p hp
  have hFC : F.IsCMolecule := data.toy_layerCut_isCMolecule hdata hC layer
  have hGC : G.IsCMolecule := F.toyFreePiece_isCMolecule hFC A
  have hGpath : G.LinePathWellFormed :=
    (data.toy_layerComponent_freePiece_linePath hdata hC layer component).2
  have hatom (r : G.Port) :
      (Eatom (G.portAtom r)).1 = M.portAtom (Eport r).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component r p).1
  have hedge (r : G.Port) : G.portEdge r = G.portEdge p ↔
      M.portEdge (Eport r).1 = M.portEdge (Eport p).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component r p).2.2
  have intact (R : Finset M.Atom) :
      G.SegmentIntact (pull R) (G.portEdge p) ↔
        M.segmentAtoms (M.portEdge (Eport p).1) ∩ C ⊆ R := by
    constructor
    · intro hi atom hmem
      obtain ⟨q, hqa, hqe⟩ := (M.mem_segmentAtoms _ atom).mp (Finset.mem_inter.mp hmem).1
      have hqC : M.portAtom q ∈ C := hqa.symm ▸ (Finset.mem_inter.mp hmem).2
      let r : G.Port := Eport.symm ⟨q, (M.mem_toyFreePiecePorts C q).mpr hqC⟩
      have hr : (Eport r).1 = q := by
        simp only [r, Equiv.apply_symm_apply]
      have hredge : G.portEdge r = G.portEdge p := by
        apply (hedge r).mpr
        rw [hr]
        exact ((M.toy_sameMaximalOvSegment_iff hC).mp hqe).symm
      have hrR := (G.toy_segmentIntact_iff_ports hGC (pull R) _).mp hi r hredge
      have hread : (Eatom (G.portAtom r)).1 ∈ R := (Finset.mem_filter.mp hrR).2
      rwa [hatom r, hr, hqa] at hread
    · intro hi
      apply (G.toy_segmentIntact_iff_ports hGC (pull R) _).mpr
      intro r hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hatom r]
      apply hi
      refine Finset.mem_inter.mpr ⟨?_, (M.mem_toyFreePiecePorts C _).mp (Eport r).2⟩
      exact (M.mem_segmentAtoms _ _).mpr
        ⟨(Eport r).1, rfl, (M.toy_sameMaximalOvSegment_iff hC).mpr ((hedge r).mp hr).symm⟩
  let H := M.toyRefinementPiece Finset.univ C
  let q : H.Port := (M.toyFreePortEquiv C).symm (Eport p)
  have hq : (M.toyFreePortEquiv C q).1 = (Eport p).1 := by
    simp only [q, Equiv.apply_symm_apply]
  have hpq : M.portAtom (M.toyFreePortEquiv C q).1 ∈ T := by
    rwa [hq]
  have hHpedge : (M.toyFreeEdgeEquiv C (H.portEdge q)).1 = M.portEdge (Eport p).1 := by
    rw [M.toyFreePiece_portEdge, hq]
  have intactH (R : Finset M.Atom) :
      H.SegmentIntact (M.toyRefinementAtoms C R) (H.portEdge q) ↔
        G.SegmentIntact (pull R) (G.portEdge p) := by
    rw [M.toyRefinementPiece_intact_iff hC, hHpedge]
    exact (intact R).symm
  have hInitial : G.edgeForm (G.portEdge p) = M.piecePortForm Finset.univ C (Eport p).1 :=
    (data.toy_layerComponent_freePiece_port_form hdata hC layer component p).2
  have hInitialH : H.edgeForm (H.portEdge q) =
      M.piecePortForm Finset.univ C (Eport p).1 := by
    rw [M.toyRefinementPiece_initial_form hdata.linePathWellFormed hC, hq]
  have hpull : G.portAtom p ∈ pull T := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hatom p).symm ▸ hp⟩
  calc
    G.piecePortForm (pull (C \ B)) (pull T) p =
        H.piecePortForm (M.toyRefinementAtoms C (C \ B)) (M.toyRefinementAtoms C T) q := by
      rw [G.toyRefinement_original_piece_form hGpath hGC hpull,
        M.toyRefinementPiece_piece_form hdata.linePathWellFormed hC
          Finset.univ C (C \ B) T q hpq,
        propext (intactH (C \ B)), propext (intactH T)]
      split_ifs <;> first | exact hInitial.trans hInitialH.symm | rfl
    _ = M.piecePortForm (Finset.univ \ B) T (Eport p).1 := by
      simpa only [hq] using M.toyRefinementPiece_nested_form
        hdata.linePathWellFormed hC (Finset.subset_univ C) hBC hTC q hpq

end Boltzmann.Molecule.MoleculeData
