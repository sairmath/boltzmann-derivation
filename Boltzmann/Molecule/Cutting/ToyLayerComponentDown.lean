module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentClosure
public import Boltzmann.Molecule.Cutting.ToyLayerComponentConnected
public import Boltzmann.Molecule.Cutting.ToyLayerCutNoTwo
public import Boltzmann.Molecule.Cutting.ToyDown

/-!
# An actual complete DOWN execution in an original layer component

The component is pulled back through the existing native temporal-layer
atom naming, then realized by the existing free piece. The theorem records
an actual complete DOWN trace and evaluates every output at its recorded
pre-cut state. The original source NoTwo hypothesis is used for elementary
outputs; the exact one-Four count additionally uses actual fullness and
component connectedness, without a forest assumption.

This is a run on the initial temporal component cut free. It does not
identify an arbitrary later asymmetric cutting state with that initial
component, or reset previously created fixed ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- An original full C-molecule and its actual NoTwo property supply a
complete legal DOWN run on each original layer component cut free. Every
nonempty output is elementary, and exactly one actual recorded output is
Four. No target path, connectivity, output-shape or count is assumed. -/
theorem toy_layerComponent_down_exists (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈
        data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let G := F.toyFreePiece A
    ∃ (steps : List (G.toyReverse.UpState × Finset G.Atom)) (fin : G.toyReverse.UpState),
      G.ToyDownRun G.toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      (∀ entry ∈ steps, entry.2.Nonempty → G.PieceIsElementary entry.1.remaining entry.2) ∧
      G.toyReverse.toyUpCount G.PieceIsFour steps = 1 := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈
      data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let G := F.toyFreePiece A
  change ∃ (steps : List (G.toyReverse.UpState × Finset G.Atom))
      (fin : G.toyReverse.UpState),
    G.ToyDownRun G.toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ ∧
    (∀ entry ∈ steps, entry.2.Nonempty → G.PieceIsElementary entry.1.remaining entry.2) ∧
    G.toyReverse.toyUpCount G.PieceIsFour steps = 1
  have hf := data.layerCutMoleculeData_wellFormed hdata layer
  have hFC : F.IsCMolecule := data.toy_layerCut_isCMolecule hdata hC layer
  have hGC : G.IsCMolecule := F.toyFreePiece_isCMolecule hFC A
  have hpath : G.LinePathWellFormed :=
    (data.toy_layerComponent_freePiece_linePath hdata hC layer component).2
  have hacyclic : G.ParentAcyclic :=
    F.toyFreePiece_parentAcyclic hf.linePathWellFormed hFC hf.parentAcyclic A
  have htop : G.AtomsHaveTwoTopPorts := F.toyFreePiece_twoTopPorts hf.atomsHaveTwoTopPorts A
  have hbottom : G.AtomsHaveTwoBottomPorts :=
    F.toyFreePiece_twoBottomPorts hf.atomsHaveTwoBottomPorts A
  have hGfull : G.IsFull :=
    F.toyFreePiece_isFull (data.toy_layerCut_isFull hdata hfull layer) A
  have hnoBottom : G.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro port _ _ _
    rw [G.portForm_of_intact (Finset.subset_univ _)]
    exact G.isFull_iff_no_fixedEnd.mp hGfull _
  have hG104 : G.NoTwoOvSegments := F.toyFreePiece_noTwoOvSegments hFC
    (data.toy_layerCut_noTwoOvSegments hdata hC h104 layer) A
  obtain ⟨hA, hconn⟩ :=
    data.toy_layerComponent_freePiece_connected hdata hC layer component
  have hnonempty : (Finset.univ : Finset G.Atom).Nonempty := by
    obtain ⟨atom, hatom⟩ := hA
    exact ⟨(F.toyFreeAtomEquiv A).symm ⟨atom, hatom⟩, Finset.mem_univ _⟩
  obtain ⟨steps, fin, hrun, hfin⟩ := G.toyDown_exists_complete_run hacyclic
  refine ⟨steps, fin, hrun, hfin, ?_, ?_⟩
  · intro entry hentry hnonempty
    exact (G.toyDown_mono_and_elementary hpath hacyclic hGC htop hbottom hG104
      hnoBottom hrun entry hentry).2 hnonempty
  · exact (G.toyDown_four_count hpath hacyclic hGC htop hbottom hconn hnonempty
      hnoBottom hrun hfin).2.mpr hGfull

end
end Boltzmann.Molecule.MoleculeData
