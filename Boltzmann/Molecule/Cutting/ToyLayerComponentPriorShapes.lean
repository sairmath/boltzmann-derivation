module

public import Boltzmann.Molecule.Cutting.ToyRemotePieceShapes
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyLayerComponentOriginalDown

/-!
# Original component DOWN shapes and counters after prior remote deletions

Every entry retains its supplied remaining state and cut. Their original
atom images give R, B, and T, and earlier deletions E may be any subset of
other original same-layer components. Existing shape transport and remote
form stability preserve Elementary, Four, and ThirtyThree in the actual
ambient state `univ \ (E ∪ B)`. The counter equalities follow entry by entry
on that same trace; they do not construct a global chronological execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem other_components_remote (M : RawIncidence)
    (D : Finset M.Atom) (component : M.BondComponent D)
    (others : Finset (M.BondComponent D)) (hnot : component ∉ others)
    (E : Finset M.Atom) (hE : E ⊆ M.toySelectedComponentAtoms D others) :
    Disjoint (M.toyBondComponentAtoms D component) E ∧
      ∀ n ∈ M.toyBondComponentAtoms D component,
        ∀ a ∈ E, ¬ M.BondAdjacent n a := by
  classical
  have havoid (a : M.Atom) (ha : a ∈ M.toyBondComponentAtoms D component) :
      a ∉ E := by
    intro haE
    have haD := M.toyBondComponentAtoms_subset D component ha
    have hclass := (M.toy_mem_bondComponentAtoms D component ⟨a, haD⟩).mp ha
    have hselected := (M.mem_toySelectedComponentAtoms D others ⟨a, haD⟩).mp (hE haE)
    exact hnot (hclass ▸ hselected)
  refine ⟨Finset.disjoint_left.mpr (fun _ ha hE => havoid _ ha hE), ?_⟩
  intro n hn a ha hadj
  have haD := M.toySelectedComponentAtoms_subset D others (hE ha)
  exact havoid a (M.toyBondComponentAtoms_closed D component hn haD hadj) ha

/-- Each supplied actual DOWN entry has the same three shape predicates on
original identities after earlier partial deletions in other components.
The initial-run invariant supplies cut membership, including for empty cuts;
no completion, fullness, NoTwo, forest, or shape conclusion is assumed. -/
theorem toy_layerComponent_down_entry_prior_shapes (data : MoleculeData)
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
    ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin →
      ∀ entry ∈ steps,
        let R := entry.1.remaining.image fun atom => (Eatom atom).1
        let B := C \ R
        let T := entry.2.image fun atom => (Eatom atom).1
        (G.PieceIsElementary entry.1.remaining entry.2 ↔
          M.PieceIsElementary (Finset.univ \ (E ∪ B)) T) ∧
        (G.PieceIsFour entry.1.remaining entry.2 ↔
          M.PieceIsFour (Finset.univ \ (E ∪ B)) T) ∧
        (G.PieceIsThirtyThree entry.1.remaining entry.2 ↔
          M.PieceIsThirtyThree (Finset.univ \ (E ∪ B)) T) := by
  classical
  intro M C F A G Eatom steps fin hrun entry he R B T
  have hTC : T ⊆ C \ B :=
    (data.toy_layerComponent_down_entry_forms
      hdata hC layer component steps fin hrun entry he).2.1
  have hTS : T ⊆ Finset.univ \ B := by
    intro n hn
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hTC hn)).2⟩
  obtain ⟨hCE, hremote⟩ := other_components_remote M (data.layers.atomsAt layer)
    component others hnot E hE
  have hTE : Disjoint T E := Finset.disjoint_left.mpr fun _ hn ha =>
    Finset.disjoint_left.mp hCE (Finset.mem_sdiff.mp (hTC hn)).1 ha
  have hremoteT : ∀ n ∈ T, ∀ a ∈ E, ¬ M.BondAdjacent n a := by
    intro n hn
    exact hremote n (Finset.mem_sdiff.mp (hTC hn)).1
  have hshapes := M.toy_pieceShapes_sdiff_of_remote hdata.linePathWellFormed hC
    (Finset.univ \ B) E T hTS hTE hremoteT
  have hstate : ((Finset.univ : Finset M.Atom) \ B) \ E =
      Finset.univ \ (E ∪ B) := by
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  rw [hstate] at hshapes
  have horiginal := data.toy_layerComponent_down_entry_shapes hdata hC layer component
    steps fin hrun entry he
  exact ⟨horiginal.1.trans hshapes.1.symm,
    horiginal.2.1.trans hshapes.2.1.symm,
    horiginal.2.2.trans hshapes.2.2.symm⟩

/-- On the same supplied trace, native Four and ThirtyThree counts equal
original ambient counts after earlier other-component deletions. The
predicate equivalences are proved for each entry before filtering the list. -/
theorem toy_layerComponent_down_prior_counts (data : MoleculeData)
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
    ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin →
        G.toyReverse.toyUpCount G.PieceIsFour steps =
          G.toyReverse.toyUpCount (fun R T =>
            M.PieceIsFour (Finset.univ \ (E ∪ (C \ R.image fun n => (Eatom n).1)))
              (T.image fun n => (Eatom n).1)) steps ∧
        G.toyReverse.toyUpCount G.PieceIsThirtyThree steps =
          G.toyReverse.toyUpCount (fun R T =>
            M.PieceIsThirtyThree
              (Finset.univ \ (E ∪ (C \ R.image fun n => (Eatom n).1)))
              (T.image fun n => (Eatom n).1)) steps := by
  classical
  intro M C F A G Eatom steps fin hrun
  have hshape := data.toy_layerComponent_down_entry_prior_shapes hdata hC layer component
    others hnot E hE steps fin hrun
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

end Boltzmann.Molecule.MoleculeData
