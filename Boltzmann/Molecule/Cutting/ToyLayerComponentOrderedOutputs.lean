module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentChronology
public import Boltzmann.Molecule.Cutting.ToyLayerComponentPriorShapes

/-!
# Original ordered outputs of native component DOWN

The existing refinement list is formed from the same actual component cuts
in their original order. Its survivor/cut projection agrees with the given
native execution after earlier deletions in other original components.
Entrywise shape transport therefore gives actual ordered output counters.
This does not assert that the ambient focus and anchor form a legal DOWN run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem other_components_disjoint (M : RawIncidence)
    (D : Finset M.Atom) (component : M.BondComponent D)
    (others : Finset (M.BondComponent D)) (hnot : component ∉ others)
    (E : Finset M.Atom) (hE : E ⊆ M.toySelectedComponentAtoms D others) :
    Disjoint E (M.toyBondComponentAtoms D component) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a haE haC
  have haD := M.toyBondComponentAtoms_subset D component haC
  have hclass := (M.toy_mem_bondComponentAtoms D component ⟨a, haD⟩).mp haC
  have hselected := (M.mem_toySelectedComponentAtoms D others ⟨a, haD⟩).mp (hE haE)
  exact hnot (hclass ▸ hselected)

/-- The existing original refinement chronology counts exactly the native
Four and ThirtyThree outputs of the supplied component DOWN run. All cuts
and their order are unchanged; no ambient legal-run or output certificate
is assumed. Earlier E is any partial deletion in other original components. -/
theorem toy_layerComponent_down_ordered_counts (data : MoleculeData)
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
        let ordered := RawIncidence.toyRefinementEntries
          (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState)
          (steps.map fun entry => entry.2.image fun n => (Eatom n).1)
        M.toyUpCount M.PieceIsFour ordered =
          G.toyReverse.toyUpCount G.PieceIsFour steps ∧
        M.toyUpCount M.PieceIsThirtyThree ordered =
          G.toyReverse.toyUpCount G.PieceIsThirtyThree steps := by
  classical
  intro M C F A G Eatom steps fin hrun ordered
  have hEC := other_components_disjoint M (data.layers.atomsAt layer)
    component others hnot E hE
  have hchron := (data.toy_layerComponent_down_original_chronology hdata layer component
    E hEC steps fin hrun).1
  have hcounts := data.toy_layerComponent_down_prior_counts hdata hC layer component
    others hnot E hE steps fin hrun
  have count_projection (P : Finset M.Atom → Finset M.Atom → Prop) :
      M.toyUpCount P ordered = G.toyReverse.toyUpCount (fun R T =>
        P (Finset.univ \ (E ∪ (C \ R.image fun n => (Eatom n).1)))
          (T.image fun n => (Eatom n).1)) steps := by
    have hp := congrArg (fun entries : List (Finset M.Atom × Finset M.Atom) =>
      (entries.filter fun entry => decide (P entry.1 entry.2)).length) hchron
    simpa only [List.filter_map, List.length_map, Function.comp_def,
      RawIncidence.toyUpCount] using hp.symm
  exact ⟨(count_projection M.PieceIsFour).trans hcounts.1.symm,
    (count_projection M.PieceIsThirtyThree).trans hcounts.2.symm⟩

/-- The existing complete native DOWN construction supplies an ordered
original refinement with elementary nonempty outputs, exactly one Four,
and final survivors univ minus E and this component. The actual native run
is retained. Fullness and NoTwo remain explicit original source hypotheses;
no legal whole-molecule DOWN run or focus/anchor identification is claimed. -/
theorem toy_layerComponent_down_ordered_exists (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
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
    ∃ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
      let cuts := steps.map fun entry => entry.2.image fun n => (Eatom n).1
      let ordered := RawIncidence.toyRefinementEntries
        (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState) cuts
      G.ToyDownRun G.toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      (∀ entry ∈ ordered, entry.2.Nonempty →
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour ordered = 1 ∧
      cuts.foldl (fun S T => S \ T) (Finset.univ \ E) =
        Finset.univ \ (E ∪ C) := by
  classical
  intro M C F A G Eatom
  obtain ⟨steps, fin, hrun, hfin, helementary, hfour⟩ :=
    data.toy_layerComponent_down_exists hdata hC hfull h104 layer component
  let cuts := steps.map fun entry => entry.2.image fun n => (Eatom n).1
  let ordered := RawIncidence.toyRefinementEntries
    (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState) cuts
  have hEC := other_components_disjoint M (data.layers.atomsAt layer)
    component others hnot E hE
  have hchron := data.toy_layerComponent_down_original_chronology hdata layer component
    E hEC steps fin hrun
  refine ⟨steps, fin, hrun, hfin, ?_, ?_, hchron.2 hfin⟩
  · intro entry he hne
    have hproject : (entry.1.remaining, entry.2) ∈
        ordered.map (fun entry => (entry.1.remaining, entry.2)) :=
      List.mem_map.mpr ⟨entry, he, rfl⟩
    rw [← hchron.1] at hproject
    obtain ⟨native, hnative, hp⟩ := List.mem_map.mp hproject
    have hremaining := congrArg Prod.fst hp
    change Finset.univ \ (E ∪ (C \ native.1.remaining.image fun n => (Eatom n).1)) =
      entry.1.remaining at hremaining
    have hcut := congrArg Prod.snd hp
    change (native.2.image fun n => (Eatom n).1) = entry.2 at hcut
    have hn : native.2.Nonempty := by
      have himage : (native.2.image fun n => (Eatom n).1).Nonempty := hcut.symm ▸ hne
      exact Finset.image_nonempty.mp himage
    have hs := (data.toy_layerComponent_down_entry_prior_shapes hdata hC layer component
      others hnot E hE steps fin hrun native hnative).1.mp
        (helementary native hnative hn)
    change M.PieceIsElementary
      (Finset.univ \ (E ∪ (C \ native.1.remaining.image fun n => (Eatom n).1)))
      (native.2.image fun n => (Eatom n).1) at hs
    rwa [hremaining, hcut] at hs
  · exact (data.toy_layerComponent_down_ordered_counts hdata hC layer component
      others hnot E hE steps fin hrun).1.trans hfour

end Boltzmann.Molecule.MoleculeData
