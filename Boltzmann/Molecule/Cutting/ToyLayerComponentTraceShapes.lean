module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentPairShapes
public import Boltzmann.Molecule.Cutting.ToyLayerComponentTraceForms

/-!
# Elementary shapes at the original entries of a component DOWN run

The remaining and cut sets of each supplied entry are transported through
the existing atom equivalence. Their pullbacks recover those same sets, so
the proved current-state shape equivalences apply to the original trace.
No completion, replacement run, or shape certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Elementary, four, and thirty-three predicates are preserved at each
actual recorded DOWN entry, with its own original removed and cut sets.
This applies also to a partial run and to empty administrative cuts. -/
theorem toy_layerComponent_down_entry_shapes (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin →
      ∀ entry ∈ steps,
        let R := entry.1.remaining.image fun atom => (Eatom atom).1
        let B := C \ R
        let T := entry.2.image fun atom => (Eatom atom).1
        (G.PieceIsElementary entry.1.remaining entry.2 ↔
          M.PieceIsElementary (Finset.univ \ B) T) ∧
        (G.PieceIsFour entry.1.remaining entry.2 ↔
          M.PieceIsFour (Finset.univ \ B) T) ∧
        (G.PieceIsThirtyThree entry.1.remaining entry.2 ↔
          M.PieceIsThirtyThree (Finset.univ \ B) T) := by
  classical
  intro M C F A G Eatom steps fin hrun entry he R B T
  have hforms := data.toy_layerComponent_down_entry_forms
    hdata hC layer component steps fin hrun entry he
  have hBC : B ⊆ C := hforms.1
  have hTC : T ⊆ C \ B := hforms.2.1
  have hRC : R ⊆ C := by
    intro atom ha
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Eatom a).2
  have hremaining : C \ B = R := by
    ext atom
    simp only [B, Finset.mem_sdiff]
    exact ⟨fun ha => Classical.byContradiction fun hn => ha.2 ⟨ha.1, hn⟩,
      fun ha => ⟨hRC ha, fun hn => hn.2 ha⟩⟩
  let pull := fun S : Finset M.Atom =>
    Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ S
  have hRpull : pull (C \ B) = entry.1.remaining :=
    (data.toy_layerComponent_pull_eq_iff hdata layer component (C \ B)
      Finset.sdiff_subset entry.1.remaining).mpr hremaining
  have hTpull : pull T = entry.2 :=
    (data.toy_layerComponent_pull_eq_iff hdata layer component T
      (hTC.trans Finset.sdiff_subset) entry.2).mpr rfl
  have helementary : G.PieceIsElementary (pull (C \ B)) (pull T) ↔
      M.PieceIsElementary (Finset.univ \ B) T :=
    data.toy_layerComponent_current_elementary hdata hC layer component B T hBC hTC
  have hfour : G.PieceIsFour (pull (C \ B)) (pull T) ↔
      M.PieceIsFour (Finset.univ \ B) T :=
    data.toy_layerComponent_current_four hdata hC layer component B T hBC hTC
  have hthirtyThree : G.PieceIsThirtyThree (pull (C \ B)) (pull T) ↔
      M.PieceIsThirtyThree (Finset.univ \ B) T :=
    data.toy_layerComponent_current_thirtyThree hdata hC layer component B T hBC hTC
  rw [hRpull, hTpull] at helementary hfour hthirtyThree
  exact ⟨helementary, hfour, hthirtyThree⟩

end Boltzmann.Molecule.MoleculeData
