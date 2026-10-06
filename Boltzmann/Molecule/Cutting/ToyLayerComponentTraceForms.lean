module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentCurrentForms
public import Boltzmann.Molecule.Cutting.ToyDown

/-!
# Port forms at the actual entries of a component DOWN trace

Each recorded pre-cut state and cut are mapped through the existing original
atom equivalence. The removed set is their complement in the same original
component. The current-state form theorem then applies to that exact entry;
the supplied trace is neither replaced nor required to be complete.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem run_cut_subset (M : RawIncidence)
    {st fin : M.UpState} {steps : List (M.UpState × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.remaining := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact RawIncidence.toyUpStep_cut_subset hstep hinv
      · exact ih (hstep.upInvariant hinv) entry he

/-- Every entry of a supplied actual component DOWN run has exactly the
original current-state port form after its already removed original atoms.
The cut-subset property follows from the legal run, and both subset
pullbacks follow from the actual atom equivalence. No terminal-state,
fullness, NoTwo, forest, or port-form premise is required. -/
theorem toy_layerComponent_down_entry_forms (data : MoleculeData)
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
              M.piecePortForm (Finset.univ \ B) T (Eport p).1 := by
  classical
  intro M C F A G Eatom Eport steps fin hrun entry he R B T
  have hcut : entry.2 ⊆ entry.1.remaining :=
    run_cut_subset G.toyReverse hrun G.toyReverse.toyUp_initial_invariant entry he
  have hf : Function.Injective (fun atom : G.Atom => (Eatom atom).1) := by
    intro a b hab
    exact Eatom.injective (Subtype.ext hab)
  have hRC : R ⊆ C := by
    intro atom ha
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Eatom a).2
  have hremaining : C \ B = R := by
    ext atom
    simp only [B, Finset.mem_sdiff]
    exact ⟨fun ha => Classical.byContradiction fun hn => ha.2 ⟨ha.1, hn⟩,
      fun ha => ⟨hRC ha, fun hn => hn.2 ha⟩⟩
  have hBC : B ⊆ C := Finset.sdiff_subset
  have hTC : T ⊆ C \ B := by
    rw [hremaining]
    intro atom ha
    change atom ∈ entry.2.image (fun a => (Eatom a).1) at ha
    obtain ⟨a, hacut, heq⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨a, hcut hacut, heq⟩
  let pull := fun S : Finset M.Atom =>
    Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ S
  have hpull (S : Finset G.Atom) :
      pull (S.image fun atom => (Eatom atom).1) = S := by
    ext atom
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp ha
      exact hf heq ▸ ha
    · intro ha
      exact Finset.mem_image.mpr ⟨atom, ha, rfl⟩
  have hRpull : pull (C \ B) = entry.1.remaining := by
    rw [hremaining]
    exact hpull entry.1.remaining
  have hTpull : pull T = entry.2 := hpull entry.2
  refine ⟨hBC, hTC, ?_⟩
  intro p hp
  have hpT : M.portAtom (Eport p).1 ∈ T := by
    rw [← (data.toy_layerComponent_port_incidence hdata layer component p p).1]
    exact Finset.mem_image.mpr ⟨G.portAtom p, hp, rfl⟩
  have hform := data.toy_layerComponent_current_piecePortForm
    hdata hC layer component B T hBC hTC p hpT
  change G.piecePortForm (pull (C \ B)) (pull T) p =
    M.piecePortForm (Finset.univ \ B) T (Eport p).1 at hform
  rwa [hRpull, hTpull] at hform

end Boltzmann.Molecule.MoleculeData
