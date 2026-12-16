module

public import Boltzmann.Molecule.Cutting.ToyRemotePieceForms
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyLayerComponentTraceForms

/-!
# Earlier deletions in other original components preserve current port forms

The earlier removed set may be any subset of other components of the same
original atom set. Actual component membership excludes both the current
port's atom and all its bond neighbors from that set. The remote-deletion
identity therefore preserves the existing form, including fixed ends.

For each entry of a supplied component DOWN trace, the same original atom
and port equivalences give its form in `univ \ (E ∪ B)`: E records earlier
other-component deletions and B records the entry's own removed atoms.
This is an entrywise identity, not an assembled global chronological run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Deleting any subset of other original bond components leaves this
component's port forms unchanged in every current state and next cut. -/
theorem toy_component_piecePortForm_sdiff_of_other_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (D : Finset M.Atom) (component : M.BondComponent D)
    (others : Finset (M.BondComponent D)) (hnot : component ∉ others)
    (E : Finset M.Atom) (hE : E ⊆ M.toySelectedComponentAtoms D others)
    (S T : Finset M.Atom) (p : M.Port)
    (hp : M.portAtom p ∈ M.toyBondComponentAtoms D component) :
    M.piecePortForm (S \ E) T p = M.piecePortForm S T p := by
  classical
  have havoid (a : M.Atom) (ha : a ∈ M.toyBondComponentAtoms D component) :
      a ∉ E := by
    intro haE
    have haD := M.toyBondComponentAtoms_subset D component ha
    have hclass := (M.toy_mem_bondComponentAtoms D component ⟨a, haD⟩).mp ha
    have hselected := (M.mem_toySelectedComponentAtoms D others ⟨a, haD⟩).mp (hE haE)
    exact hnot (hclass ▸ hselected)
  have hremote : ∀ a ∈ E, ¬ M.BondAdjacent (M.portAtom p) a := by
    intro a ha hadj
    have haD := M.toySelectedComponentAtoms_subset D others (hE ha)
    exact havoid a (M.toyBondComponentAtoms_closed D component hp haD hadj) ha
  exact M.toy_piecePortForm_sdiff_of_remote hpath hC S E T p
    (havoid _ hp) hremote

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- An actual component DOWN entry retains its original current port form
after any earlier partial deletions in other original same-layer components.
The trace itself supplies the state and cut subsets; no complete terminal
state, fullness, upper detachment, or form equality is an input. -/
theorem toy_layerComponent_down_entry_prior_forms (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer)
    (others : Finset (data.LayerComponent layer)) (hnot : component ∉ others)
    (E : Finset data.incidence.Atom)
    (hE : E ⊆ data.incidence.toySelectedComponentAtoms
      (data.layers.atomsAt layer) others) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
    ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin →
      ∀ entry ∈ steps,
        let R := entry.1.remaining.image fun atom => (Eatom atom).1
        let B := C \ R
        let T := entry.2.image fun atom => (Eatom atom).1
        B ⊆ C ∧ T ⊆ C \ B ∧
          ∀ p : G.Port, G.portAtom p ∈ entry.2 →
            G.piecePortForm entry.1.remaining entry.2 p =
              M.piecePortForm (Finset.univ \ (E ∪ B)) T (Eport p).1 := by
  classical
  intro M C F A G Eatom Eport steps fin hrun entry he R B T
  obtain ⟨hBC, hTC, hform⟩ :=
    data.toy_layerComponent_down_entry_forms hdata hC layer component
      steps fin hrun entry he
  refine ⟨hBC, hTC, ?_⟩
  intro p hp
  have howner : M.portAtom (Eport p).1 ∈ C :=
    (M.mem_toyFreePiecePorts C (Eport p).1).mp (Eport p).2
  have hremote := M.toy_component_piecePortForm_sdiff_of_other_components
    hdata.linePathWellFormed hC (data.layers.atomsAt layer) component
    others hnot E hE (Finset.univ \ B) T (Eport p).1 howner
  have hstate : ((Finset.univ : Finset M.Atom) \ B) \ E =
      Finset.univ \ (E ∪ B) := by
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  rw [hstate] at hremote
  exact (hform p hp).trans hremote.symm

end Boltzmann.Molecule.MoleculeData
