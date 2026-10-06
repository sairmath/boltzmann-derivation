module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentSees
public import Boltzmann.Molecule.Cutting.ToyLayerComponentDegrees
public import Boltzmann.Molecule.Cutting.ToyLayerComponentSmallShapes

/-!
# Actual bonded-pair shapes in a native component cutting state

The existing original atom and port equivalences transport both endpoint
witnesses of PieceBondBetween, including the current bond form and both
outward SeesAtom relations. Exact pair-set transport and pointwise degrees
then identify the existing thirty-three, forty-four, and elementary shapes.
Every statement retains the original removed set B and next cut T.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Two actual retained atoms are bonded in the current component piece
exactly when their original atoms are bonded in the original ambient piece.
Both original port witnesses, their current forms, and their outward
incidences are transported; no bond or shape conclusion is assumed. -/
theorem toy_layerComponent_current_bond (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom), B ⊆ C → T ⊆ C \ B →
      ∀ m n : G.Atom, (Eatom m).1 ∈ T → (Eatom n).1 ∈ T →
        (G.PieceBondBetween (pull (C \ B)) (pull T) m n ↔
          M.PieceBondBetween (Finset.univ \ B) T (Eatom m).1 (Eatom n).1) := by
  classical
  intro M C F A G Eatom pull B T hBC hTC m n hm hn
  let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
  have hatom (p : G.Port) : (Eatom (G.portAtom p)).1 = M.portAtom (Eport p).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component p p).1
  have hf (p : G.Port) (hp : M.portAtom (Eport p).1 ∈ T) :
      G.piecePortForm (pull (C \ B)) (pull T) p =
        M.piecePortForm (Finset.univ \ B) T (Eport p).1 :=
    data.toy_layerComponent_current_piecePortForm hdata hC layer component B T hBC hTC p hp
  have hsees (p : G.Port) (a : G.Atom) :
      G.SeesAtom p a ↔ M.SeesAtom (Eport p).1 (Eatom a).1 :=
    data.toy_layerComponent_seesAtom hdata hC layer component p a
  constructor
  · rintro ⟨p, q, hpm, hqn, hpf, hqf, hps, hqs⟩
    have hp : M.portAtom (Eport p).1 = (Eatom m).1 := by
      rw [← hatom p, hpm]
    have hq : M.portAtom (Eport q).1 = (Eatom n).1 := by
      rw [← hatom q, hqn]
    exact ⟨(Eport p).1, (Eport q).1, hp, hq,
      (hf p (hp.symm ▸ hm)).symm.trans hpf,
      (hf q (hq.symm ▸ hn)).symm.trans hqf,
      (hsees p n).mp hps, (hsees q m).mp hqs⟩
  · rintro ⟨p, q, hpm, hqn, hpf, hqf, hps, hqs⟩
    have hpC : p ∈ M.toyFreePiecePorts C :=
      (M.mem_toyFreePiecePorts C p).mpr (hpm.symm ▸ (Eatom m).2)
    have hqC : q ∈ M.toyFreePiecePorts C :=
      (M.mem_toyFreePiecePorts C q).mpr (hqn.symm ▸ (Eatom n).2)
    let p' : G.Port := Eport.symm ⟨p, hpC⟩
    let q' : G.Port := Eport.symm ⟨q, hqC⟩
    have hp : (Eport p').1 = p := by simp only [p', Equiv.apply_symm_apply]
    have hq : (Eport q').1 = q := by simp only [q', Equiv.apply_symm_apply]
    refine ⟨p', q', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Eatom.injective
      apply Subtype.ext
      rw [hatom p', hp]
      exact hpm
    · apply Eatom.injective
      apply Subtype.ext
      rw [hatom q', hq]
      exact hqn
    · simpa only [hf p' (hp.symm ▸ hpm.symm ▸ hm), hp] using hpf
    · simpa only [hf q' (hq.symm ▸ hqn.symm ▸ hn), hq] using hqf
    · exact (hsees p' n).mpr (hp.symm ▸ hps)
    · exact (hsees q' m).mpr (hq.symm ▸ hqs)

/-- The exact current `{33}` predicate is preserved, including its two
distinct original atom identities, both degree-three tests and its actual
bond witnesses. No pair is selected by a cardinality equality. -/
theorem toy_layerComponent_current_thirtyThree (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsThirtyThree (pull (C \ B)) (pull T) ↔
        M.PieceIsThirtyThree (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  apply data.toy_layerComponent_pair_witness_iff hdata layer component
    T (hTC.trans Finset.sdiff_subset)
  intro m n _ hm hn
  rw [data.toy_layerComponent_current_bond hdata hC layer component B T hBC hTC m n hm hn,
    data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC m hm,
    data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC n hn]

/-- The exact current `{44}` predicate is preserved on the same two
original atoms, with their individual degree-four and actual bond tests. -/
theorem toy_layerComponent_current_fortyFour (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsFortyFour (pull (C \ B)) (pull T) ↔
        M.PieceIsFortyFour (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  apply data.toy_layerComponent_pair_witness_iff hdata layer component
    T (hTC.trans Finset.sdiff_subset)
  intro m n _ hm hn
  rw [data.toy_layerComponent_current_bond hdata hC layer component B T hBC hTC m n hm hn,
    data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC m hm,
    data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC n hn]

/-- All five original elementary shape predicates have the same truth
value in the actual current component piece and the original ambient cut.
The proof combines their individual transports; it does not infer a
pointwise shape from a total count or reset any inherited fixed end. -/
theorem toy_layerComponent_current_elementary (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsElementary (pull (C \ B)) (pull T) ↔
        M.PieceIsElementary (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  exact or_congr
    (data.toy_layerComponent_current_two hdata hC layer component B T hBC hTC)
    (or_congr
      (data.toy_layerComponent_current_three hdata hC layer component B T hBC hTC)
      (or_congr
        (data.toy_layerComponent_current_four hdata hC layer component B T hBC hTC)
        (or_congr
          (data.toy_layerComponent_current_thirtyThree hdata hC layer component B T hBC hTC)
          (data.toy_layerComponent_current_fortyFour hdata hC layer component B T hBC hTC))))

end Boltzmann.Molecule.MoleculeData
