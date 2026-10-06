module

public import Boltzmann.Estimates.Proposition72TruncationOccurrenceRecovery
public import Boltzmann.Molecule.LayerCutAtomPortRecovery

/-!
# Recover original truncation atoms and ports from the actual complete code

Existing fixed-code root/link recovery gives full maps of each actual cut.
The already proved physical-layer atom and port sums then recover every
original atom and port, preserving kinds, layers, sides and port incidence.
No top regularity, global primitive map or whole isomorphism is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : Proposition72LayeredCodeGeometry ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : Proposition72LayeredCodeGeometry ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, ((codeFiber source) codes same k).links = ((codeFiber target) codes sameTarget k).links)
variable (sameRoots : ∀ k, ((codeFiber source) codes same k).roots = ((codeFiber target) codes sameTarget k).roots)

/-- The EXISTING complete fixed-code decoder constructs each original cut's
molecule-data map, with the same literal physical singleton bounds. -/
def codePieceIso (k : PositiveCumulantLayerIndex ell.1) :
    MoleculeDataIso (M.layerCut (source.physicalLayer k)).data
      (N.layerCut (target.physicalLayer k)).data :=
  Proposition72PresentationOfCode.moleculeIso
    ((codeFiber source) codes same k) ((codeFiber target) codes sameTarget k)
    (sameLinks k) (sameRoots k) rfl rfl

/-- Existing actual cut-atom recovery on the identical positive indices. -/
def cutAtomDecode :
    (Σ k : PositiveCumulantLayerIndex ell.1, (M.layerCut (source.physicalLayer k)).data.incidence.Atom) ≃
      M.data.incidence.Atom :=
  (Equiv.sigmaCongr source.physicalLayerEquiv fun _ => Equiv.refl _).trans
    (M.data.layerCutAtomSigmaEquiv M.wellFormed)

/-- Existing actual cut-port recovery on the identical positive indices. -/
def cutPortDecode :
    (Σ k : PositiveCumulantLayerIndex ell.1, (M.layerCut (source.physicalLayer k)).data.incidence.Port) ≃
      M.data.incidence.Port :=
  (Equiv.sigmaCongr source.physicalLayerEquiv fun _ => Equiv.refl _).trans
    (M.data.layerCutPortSigmaEquiv M.wellFormed)

/-- Every original atom is recovered, not just the total atom cardinality. -/
def codeAtomEquiv : M.data.incidence.Atom ≃ N.data.incidence.Atom :=
  (cutAtomDecode source).symm.trans
    ((Equiv.sigmaCongrRight fun k =>
      ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.atomEquiv).trans
      (cutAtomDecode target))

/-- Every original port on both sides of every atom is recovered. -/
def codePortEquiv : M.data.incidence.Port ≃ N.data.incidence.Port :=
  (cutPortDecode source).symm.trans
    ((Equiv.sigmaCongrRight fun k =>
      ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.portEquiv).trans
      (cutPortDecode target))

/-- The global atom map is the exact original cut decoder at every tag. -/
theorem codeAtomEquiv_decode (k : PositiveCumulantLayerIndex ell.1)
    (atom : (M.layerCut (source.physicalLayer k)).data.incidence.Atom) :
    (codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots ((cutAtomDecode source) ⟨k, atom⟩) =
      (cutAtomDecode target) ⟨k,
        ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.atomEquiv atom⟩ := by
  change (cutAtomDecode target)
    ((Equiv.sigmaCongrRight _) ((cutAtomDecode source).symm ((cutAtomDecode source) ⟨k, atom⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The global port map retains the exact actual finite cut names. -/
theorem codePortEquiv_decode (k : PositiveCumulantLayerIndex ell.1)
    (port : (M.layerCut (source.physicalLayer k)).data.incidence.Port) :
    (codePortEquiv source) codes same target sameTarget sameLinks sameRoots ((cutPortDecode source) ⟨k, port⟩) =
      (cutPortDecode target) ⟨k,
        ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.portEquiv port⟩ := by
  change (cutPortDecode target)
    ((Equiv.sigmaCongrRight _) ((cutPortDecode source).symm ((cutPortDecode source) ⟨k, port⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- All original C/O atom kinds are preserved by the recovered global map. -/
theorem codeAtomEquiv_kind (atom : M.data.incidence.Atom) :
    N.data.incidence.atomKind ((codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots atom) =
      M.data.incidence.atomKind atom := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutAtomDecode source).surjective atom
  rw [(codeAtomEquiv_decode source)]
  exact (N.data.layerCutAtomSigmaEquiv_kind N.wellFormed (target.physicalLayer k) _).trans
    (((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.atomKind_map original |>.trans
      (M.data.layerCutAtomSigmaEquiv_kind M.wellFormed (source.physicalLayer k) original).symm)

/-- Absolute original physical atom layers are unchanged. -/
theorem codeAtomEquiv_layer (atom : M.data.incidence.Atom) :
    (N.data.layers.atomLayer ((codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots atom)).1 =
      (M.data.layers.atomLayer atom).1 := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutAtomDecode source).surjective atom
  rw [(codeAtomEquiv_decode source)]
  exact (congrArg Subtype.val (N.data.layerCutAtomSigmaEquiv_layer N.wellFormed (target.physicalLayer k) _)).trans
    (congrArg Subtype.val (M.data.layerCutAtomSigmaEquiv_layer M.wellFormed (source.physicalLayer k) original)).symm

/-- Both original port sides are preserved. -/
theorem codePortEquiv_side (port : M.data.incidence.Port) :
    N.data.incidence.portSide ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port) =
      M.data.incidence.portSide port := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutPortDecode source).surjective port
  rw [(codePortEquiv_decode source)]
  exact (N.data.layerCutPortSigmaEquiv_side N.wellFormed (target.physicalLayer k) _).trans
    (((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.portSide_map original |>.trans
      (M.data.layerCutPortSigmaEquiv_side M.wellFormed (source.physicalLayer k) original).symm)

/-- The actual original port-to-atom incidence square is recovered. -/
theorem codePortEquiv_atom (port : M.data.incidence.Port) :
    N.data.incidence.portAtom ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port) =
      (codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots (M.data.incidence.portAtom port) := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutPortDecode source).surjective port
  rw [(codePortEquiv_decode source)]
  let piece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso
  calc
    _ = (cutAtomDecode target) ⟨k,
        (N.layerCut (target.physicalLayer k)).data.incidence.portAtom (piece.portEquiv original)⟩ :=
      (N.data.layerCutPortSigmaEquiv_atom N.wellFormed (target.physicalLayer k) _).symm
    _ = (cutAtomDecode target) ⟨k, piece.atomEquiv
        ((M.layerCut (source.physicalLayer k)).data.incidence.portAtom original)⟩ := by
      rw [piece.portAtom_map]
    _ = (codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots
        ((cutAtomDecode source) ⟨k, (M.layerCut (source.physicalLayer k)).data.incidence.portAtom original⟩) :=
      ((codeAtomEquiv_decode source) codes same target sameTarget sameLinks sameRoots k _).symm
    _ = _ := congrArg ((codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots)
      (M.data.layerCutPortSigmaEquiv_atom M.wellFormed (source.physicalLayer k) original)

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
