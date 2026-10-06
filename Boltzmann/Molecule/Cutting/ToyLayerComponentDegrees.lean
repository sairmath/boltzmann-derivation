module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentCurrentForms
public import Boltzmann.Molecule.Cutting.Elementary

/-!
# Actual component port fibers and current degrees

The original atom and port equivalences transport each filtered port fiber.
Current degrees and fixed-end directions follow at each individual atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- Every property of the current form is preserved on the actual port fiber. -/
theorem toy_layerComponent_current_piecePorts_image (data : MoleculeData)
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
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom), B ⊆ C → T ⊆ C \ B →
      ∀ (P : EdgeForm → Prop) (n : G.Atom), (Eatom n).1 ∈ T →
        ((G.portsAtAtom n).filter fun p =>
          P (G.piecePortForm (pull (C \ B)) (pull T) p)).image
            (fun p => (Eport p).1) =
          (M.portsAtAtom (Eatom n).1).filter fun p =>
            P (M.piecePortForm (Finset.univ \ B) T p) := by
  classical
  intro M C F A G Eatom Eport pull B T hBC hTC P n hn
  have hatom (p : G.Port) :
      (Eatom (G.portAtom p)).1 = M.portAtom (Eport p).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component p p).1
  have hf (p : G.Port) (hp : M.portAtom (Eport p).1 ∈ T) :
      G.piecePortForm (pull (C \ B)) (pull T) p =
        M.piecePortForm (Finset.univ \ B) T (Eport p).1 :=
    data.toy_layerComponent_current_piecePortForm hdata hC layer component B T hBC hTC p hp
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqn, hP⟩ := Finset.mem_filter.mp hq
    have hqa : G.portAtom q = n := (G.mem_portsAtAtom n q).mp hqn
    have hqorig : M.portAtom (Eport q).1 = (Eatom n).1 := by
      rw [← hatom q, hqa]
    exact Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom _ _).mpr hqorig,
      (hf q (hqorig.symm ▸ hn)) ▸ hP⟩
  · intro hp
    obtain ⟨hpn, hP⟩ := Finset.mem_filter.mp hp
    have hp' := (M.mem_portsAtAtom _ _).mp hpn
    have hpC : p ∈ M.toyFreePiecePorts C :=
      (M.mem_toyFreePiecePorts C p).mpr (hp'.symm ▸ (Eatom n).2)
    let q := Eport.symm ⟨p, hpC⟩
    have hq : (Eport q).1 = p := congrArg Subtype.val (Eport.apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, ?_⟩, hq⟩
    · apply (G.mem_portsAtAtom _ _).mpr
      apply Eatom.injective
      apply Subtype.ext
      rw [hatom q, hq, hp']
    · simpa only [hf q (hq.symm ▸ hp'.symm ▸ hn), hq] using hP

/-- Current degree is preserved separately at each original retained atom. -/
theorem toy_layerComponent_current_pieceDegree (data : MoleculeData)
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
      ∀ n : G.Atom, (Eatom n).1 ∈ T →
        G.pieceDegree (pull (C \ B)) (pull T) n =
          M.pieceDegree (Finset.univ \ B) T (Eatom n).1 := by
  classical
  intro M C F A G Eatom pull B T hBC hTC n hn
  let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
  have hi := data.toy_layerComponent_current_piecePorts_image hdata hC layer component
    B T hBC hTC (fun f => f ≠ .nonemptyEnd .fixed) n hn
  have hi' : (G.nonFixedPiecePortsIn (pull (C \ B)) (pull T) n).image
      (fun p => (Eport p).1) = M.nonFixedPiecePortsIn (Finset.univ \ B) T (Eatom n).1 := by
    ext p
    simpa only [Finset.mem_image, RawIncidence.mem_nonFixedPiecePortsIn,
      Finset.mem_filter, RawIncidence.mem_portsAtAtom] using Finset.ext_iff.mp hi p
  have hinj : Function.Injective (fun p : G.Port => (Eport p).1) :=
    fun _ _ h => Eport.injective (Subtype.ext h)
  unfold RawIncidence.pieceDegree
  rw [← hi', Finset.card_image_of_injective _ hinj]

/-- Fixed ends have exactly the corresponding original port fiber. -/
theorem toy_layerComponent_current_fixedPorts_image (data : MoleculeData)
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
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom), B ⊆ C → T ⊆ C \ B →
      ∀ n : G.Atom, (Eatom n).1 ∈ T →
        (G.fixedPiecePortsAt (pull (C \ B)) (pull T) n).image
          (fun p => (Eport p).1) = M.fixedPiecePortsAt (Finset.univ \ B) T (Eatom n).1 := by
  classical
  intro M C F A G Eatom Eport pull B T hBC hTC n hn
  have hi := data.toy_layerComponent_current_piecePorts_image hdata hC layer component
    B T hBC hTC (fun f => f = .nonemptyEnd .fixed) n hn
  ext p
  simpa only [Finset.mem_image, RawIncidence.mem_fixedPiecePortsAt,
    Finset.mem_filter, RawIncidence.mem_portsAtAtom] using Finset.ext_iff.mp hi p

/-- Each side condition on the current fixed ends preserves its direction. -/
theorem toy_layerComponent_current_fixedSide (data : MoleculeData)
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
      ∀ n : G.Atom, (Eatom n).1 ∈ T → ∀ side : Side,
        (∀ p ∈ G.fixedPiecePortsAt (pull (C \ B)) (pull T) n, G.portSide p = side) ↔
          ∀ p ∈ M.fixedPiecePortsAt (Finset.univ \ B) T (Eatom n).1, M.portSide p = side := by
  classical
  intro M C F A G Eatom pull B T hBC hTC n hn side
  rw [← data.toy_layerComponent_current_fixedPorts_image hdata hC layer component
    B T hBC hTC n hn]
  simp only [Finset.forall_mem_image]
  let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
  have hside (p : G.Port) : G.portSide p = M.portSide (Eport p).1 :=
    (data.toy_layerComponent_port_incidence hdata layer component p p).2.1
  simp only [hside]
  rfl

end Boltzmann.Molecule.MoleculeData
