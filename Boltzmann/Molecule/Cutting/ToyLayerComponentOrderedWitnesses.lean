module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentChronology
public import Boltzmann.Molecule.Cutting.ToyLayerComponentPriorShapes

/-!
# Transporting a supplied component DOWN witness to original ordered outputs

The original refinement list uses the same recorded cuts and their order.
Elementarity is transported from the supplied native witness; it is not an
existence theorem. Pointwise original-atom accounting uses completeness of
that same actual run and the existing original-atom conservation theorem.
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

/-- A supplied native DOWN run with elementary nonempty outputs has the
same property on its original ordered refinement after prior deletions in
other original components. This is a witness-transport theorem: native
output elementarity is explicit, not inferred from a count or assumed to
be a source existence result. Neither completeness nor full/NoTwo is needed. -/
theorem toy_layerComponent_down_ordered_elementary (data : MoleculeData)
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
      (∀ entry ∈ steps, entry.2.Nonempty →
        G.PieceIsElementary entry.1.remaining entry.2) →
        let ordered := RawIncidence.toyRefinementEntries
          (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState)
          (steps.map fun entry => entry.2.image fun n => (Eatom n).1)
        ∀ entry ∈ ordered, entry.2.Nonempty →
          M.PieceIsElementary entry.1.remaining entry.2 := by
  classical
  intro M C F A G Eatom steps fin hrun helementary ordered entry he hne
  have hEC := other_components_disjoint M (data.layers.atomsAt layer)
    component others hnot E hE
  have hchron := (data.toy_layerComponent_down_original_chronology hdata layer component
    E hEC steps fin hrun).1
  have hproject : (entry.1.remaining, entry.2) ∈
      ordered.map (fun entry => (entry.1.remaining, entry.2)) :=
    List.mem_map.mpr ⟨entry, he, rfl⟩
  rw [← hchron] at hproject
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

/-- On the original ordered refinement of the same supplied complete
native DOWN run, each original component atom occurs in exactly one cut;
every other original atom occurs in none. This is proved for each atom
using the original carrier conservation theorem before any aggregate sum.
No C, full, NoTwo, elementary-shape or target-count hypothesis is required. -/
theorem toy_layerComponent_down_ordered_atom_count (data : MoleculeData)
    (hdata : data.WellFormed)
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
      G.ToyDownRun G.toyReverse.initialUpState steps fin → fin.remaining = ∅ →
        let ordered := RawIncidence.toyRefinementEntries
          (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState)
          (steps.map fun entry => entry.2.image fun n => (Eatom n).1)
        ∀ atom : M.Atom,
          M.toyUpCount (fun _ cut => atom ∈ cut) ordered =
            if atom ∈ C then 1 else 0 := by
  classical
  intro M C F A G Eatom steps fin hrun hfin ordered atom
  have hEC := other_components_disjoint M (data.layers.atomsAt layer)
    component others hnot E hE
  have hchron := (data.toy_layerComponent_down_original_chronology hdata layer component
    E hEC steps fin hrun).1
  have count_projection (P : Finset M.Atom → Finset M.Atom → Prop) :
      M.toyUpCount P ordered = G.toyReverse.toyUpCount (fun R T =>
        P (Finset.univ \ (E ∪ (C \ R.image fun n => (Eatom n).1)))
          (T.image fun n => (Eatom n).1)) steps := by
    have hp := congrArg (fun entries : List (Finset M.Atom × Finset M.Atom) =>
      (entries.filter fun entry => decide (P entry.1 entry.2)).length) hchron
    simpa only [List.filter_map, List.length_map, Function.comp_def,
      RawIncidence.toyUpCount] using hp.symm
  exact (count_projection (fun _ cut => atom ∈ cut)).trans
    (data.toy_layerComponent_down_original_atom_count
      hdata layer component steps fin hrun hfin atom)

end Boltzmann.Molecule.MoleculeData
