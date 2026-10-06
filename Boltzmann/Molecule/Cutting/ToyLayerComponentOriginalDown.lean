module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentTraceShapes
public import Boltzmann.Molecule.Cutting.ToyLayerComponentDown
public import Boltzmann.Molecule.Cutting.ToyLayerComponentAtomAccounting

/-!
# Original-identity output counters of actual component DOWN executions

Each shape count is transported along the same recorded execution after
proving its predicate equivalent at every entry. The complete execution
then supplies original elementary outputs, exactly one Four, and pointwise
coverage of every original component atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The actual Four and ThirtyThree counters equal the original ambient
counters at the same chronological component states and cuts. -/
theorem toy_layerComponent_down_original_counts (data : MoleculeData)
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
        G.toyReverse.toyUpCount G.PieceIsFour steps =
          G.toyReverse.toyUpCount (fun R T =>
            M.PieceIsFour (Finset.univ \ (C \ R.image fun n => (Eatom n).1))
              (T.image fun n => (Eatom n).1)) steps ∧
        G.toyReverse.toyUpCount G.PieceIsThirtyThree steps =
          G.toyReverse.toyUpCount (fun R T =>
            M.PieceIsThirtyThree (Finset.univ \ (C \ R.image fun n => (Eatom n).1))
              (T.image fun n => (Eatom n).1)) steps := by
  classical
  intro M C F A G Eatom steps fin hrun
  have hshape := data.toy_layerComponent_down_entry_shapes hdata hC layer component
    steps fin hrun
  constructor
  · unfold RawIncidence.toyUpCount
    apply congrArg List.length
    apply List.filter_congr
    intro entry he
    exact decide_eq_decide.mpr (hshape entry he).2.1
  · unfold RawIncidence.toyUpCount
    apply congrArg List.length
    apply List.filter_congr
    intro entry he
    exact decide_eq_decide.mpr (hshape entry he).2.2

/-- A genuine complete native DOWN execution has elementary outputs on
original identities, exactly one original Four, and cuts each original
component atom once. No output or counter certificate is assumed. -/
theorem toy_layerComponent_down_original_exists (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    ∃ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary
          (Finset.univ \ (C \ entry.1.remaining.image fun n => (Eatom n).1))
          (entry.2.image fun n => (Eatom n).1)) ∧
      G.toyReverse.toyUpCount (fun R T =>
        M.PieceIsFour (Finset.univ \ (C \ R.image fun n => (Eatom n).1))
          (T.image fun n => (Eatom n).1)) steps = 1 ∧
      (∀ atom : M.Atom,
        G.toyReverse.toyUpCount (fun _ cut => atom ∈ cut.image fun n => (Eatom n).1) steps =
          if atom ∈ C then 1 else 0) := by
  classical
  intro M C F A G Eatom
  obtain ⟨steps, fin, hrun, hfin, helementary, hfour⟩ :=
    data.toy_layerComponent_down_exists hdata hC hfull h104 layer component
  refine ⟨steps, fin, hrun, hfin, ?_, ?_, ?_⟩
  · intro entry he hne
    exact (data.toy_layerComponent_down_entry_shapes hdata hC layer component
      steps fin hrun entry he).1.mp (helementary entry he hne)
  · exact (data.toy_layerComponent_down_original_counts hdata hC layer component
      steps fin hrun).1.symm.trans hfour
  · exact data.toy_layerComponent_down_original_atom_count hdata layer component
      steps fin hrun hfin

end Boltzmann.Molecule.MoleculeData
