module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentCarriers
public import Boltzmann.Molecule.Cutting.ToyDown
public import Boltzmann.Molecule.Cutting.ToyModelIILower

/-!
# Pointwise original-atom accounting for native component DOWN

Each recorded cut is projected through the explicit original atom map.
A complete actual DOWN run cuts each original component atom exactly once
and cuts every atom outside that component zero times. This is proved for
each original atom before any aggregate count, using the existing singleton
trace conservation theorem and the actual inverse atom map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every supplied complete native component DOWN execution accounts for
each original atom on the actual projected chronological cut list. No
output-shape, C, fullness, NoTwo or forest premise is needed for this identity. -/
theorem toy_layerComponent_down_original_atom_count (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).val ∈ C
    let G := F.toyFreePiece A
    let E := data.toy_layerComponent_freeAtomEquiv hdata layer component
    ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom)) (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin → fin.remaining = ∅ →
      ∀ atom : data.incidence.Atom,
        G.toyReverse.toyUpCount
          (fun _ cut => atom ∈ cut.image (fun n => (E n).val)) steps =
          (if atom ∈ C then 1 else 0) := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).val ∈ C
  let G := F.toyFreePiece A
  let E := data.toy_layerComponent_freeAtomEquiv hdata layer component
  dsimp only
  intro steps fin hrun hfin atom
  change G.toyReverse.toyUpCount
    (fun _ cut => atom ∈ cut.image (fun n => (E n).val)) steps =
      (if atom ∈ C then 1 else 0)
  by_cases hmem : atom ∈ C
  · rw [ite_eq_left hmem]
    let original : data.incidence.AtomIn C := ⟨atom, hmem⟩
    have hcut (cut : Finset G.Atom) :
        atom ∈ cut.image (fun n => (E n).val) ↔ E.symm original ∈ cut := by
      constructor
      · rintro h
        obtain ⟨n, hn, he⟩ := Finset.mem_image.mp h
        have hnE : E n = original := Subtype.ext he
        simpa only [← hnE, Equiv.symm_apply_apply] using hn
      · intro h
        exact Finset.mem_image.mpr ⟨E.symm original, h,
          congrArg Subtype.val (E.apply_symm_apply original)⟩
    exact (G.toyDown_count_congr _ _ (fun _ cut => hcut cut) steps).trans
      (hrun.each_atom_once G.toyReverse hfin (E.symm original))
  · rw [ite_eq_right hmem]
    have hcut (cut : Finset G.Atom) :
        ¬ atom ∈ cut.image (fun n => (E n).val) := by
      intro h
      obtain ⟨n, _, he⟩ := Finset.mem_image.mp h
      exact hmem (he ▸ (E n).property)
    simp only [RawIncidence.toyUpCount, hcut, decide_false, List.filter_false, List.length_nil]

end Boltzmann.Molecule.MoleculeData
