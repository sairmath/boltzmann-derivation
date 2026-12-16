module

public import Boltzmann.HardSphere.LayerCutRegularSequence
public import Boltzmann.Molecule.LayerCutAtomPortRecovery
public import Boltzmann.HardSphere.Equation588CandidateRawIncidence

/-!
# Actual cut-sequence tagged atoms and ports recover the original carriers

The complete positive-index/physical-layer equivalence identifies the
actual sequence's tagged carriers with the sums of actual cut carriers.
The proved fixed-name recovery then gives the full original atoms and
ports, preserving physical layer, kind, side, and port-to-atom incidence.
No comparison of counts replaces a carrier map, and no target incidence
isomorphism, edge recovery, gluing inverse or quotient descent is assumed.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31, and the
literal layer merge (5.87)--(5.88), pages 57--58, of the locked paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- All actual sequence-tagged atoms recover every original atom exactly once. -/
def layerCutTaggedAtomEquiv :
    Equation588TaggedAtom (layerCutExactRegularSequence parameters ell M representative) ≃
      M.data.incidence.Atom :=
  (show Equation588TaggedAtom
      (layerCutExactRegularSequence parameters ell M representative) ≃
        (Σ layer : AtomLayer M.data.layers.bounds,
          (M.data.layerCutMoleculeData M.wellFormed layer).incidence.Atom) from
    Equiv.sigmaCongr (layerCutPhysicalLayerEquiv parameters ell M representative)
      fun _ => Equiv.refl _).trans (M.data.layerCutAtomSigmaEquiv M.wellFormed)

/-- The tagged atom map decodes the fixed actual name in its original piece. -/
@[simp] theorem layerCutTaggedAtomEquiv_mk
    (k : PositiveCumulantLayerIndex ell.1)
    (atom : ((layerCutExactRegularSequence parameters ell M representative).pieces k).1.data.incidence.Atom) :
    layerCutTaggedAtomEquiv parameters ell M representative ⟨k, atom⟩ =
      ((M.data.layerCutAtomEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k)).symm atom).1 := rfl

/-- The inverse names exactly the original retained atom at its actual tag. -/
@[simp] theorem layerCutTaggedAtomEquiv_symm_mk
    (k : PositiveCumulantLayerIndex ell.1)
    (atom : {atom : M.data.incidence.Atom // atom ∈ M.data.layers.atomsAt
      (layerCutSourcePhysicalLayer parameters ell M representative k)}) :
    (layerCutTaggedAtomEquiv parameters ell M representative).symm atom.1 =
      ⟨k, M.data.layerCutAtomEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k) atom⟩ := by
  apply (layerCutTaggedAtomEquiv parameters ell M representative).injective
  rw [Equiv.apply_symm_apply, layerCutTaggedAtomEquiv_mk, Equiv.symm_apply_apply]

/-- Recovery preserves the exact physical atom layer, not only its index order. -/
@[simp] theorem layerCutTaggedAtomEquiv_layer
    (atom : Equation588TaggedAtom
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.layers.atomLayer (layerCutTaggedAtomEquiv parameters ell M representative atom) =
      layerCutSourcePhysicalLayer parameters ell M representative atom.1 := by
  rcases atom with ⟨k, atom⟩
  exact M.data.layerCutAtomSigmaEquiv_layer M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative k) atom

/-- The actual tagged atom kind agrees with the original atom's kind. -/
@[simp] theorem layerCutTaggedAtomEquiv_kind
    (atom : Equation588TaggedAtom
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.incidence.atomKind (layerCutTaggedAtomEquiv parameters ell M representative atom) =
      equation588TaggedAtomKind
        (layerCutExactRegularSequence parameters ell M representative) atom := by
  rcases atom with ⟨k, atom⟩
  exact M.data.layerCutAtomSigmaEquiv_kind M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative k) atom

/-- All actual tagged ports recover the complete original port carrier. -/
def layerCutTaggedPortEquiv :
    Equation588TaggedPort (layerCutExactRegularSequence parameters ell M representative) ≃
      M.data.incidence.Port :=
  (show Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative) ≃
        (Σ layer : AtomLayer M.data.layers.bounds,
          (M.data.layerCutMoleculeData M.wellFormed layer).incidence.Port) from
    Equiv.sigmaCongr (layerCutPhysicalLayerEquiv parameters ell M representative)
      fun _ => Equiv.refl _).trans (M.data.layerCutPortSigmaEquiv M.wellFormed)

/-- The tagged port map uses exactly the actual inverse finite port name. -/
@[simp] theorem layerCutTaggedPortEquiv_mk
    (k : PositiveCumulantLayerIndex ell.1)
    (port : ((layerCutExactRegularSequence parameters ell M representative).pieces k).1.data.incidence.Port) :
    layerCutTaggedPortEquiv parameters ell M representative ⟨k, port⟩ =
      ((M.data.layerCutPortEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k)).symm port).1 := rfl

/-- The inverse names the same original port in its original atom's piece. -/
@[simp] theorem layerCutTaggedPortEquiv_symm_mk
    (k : PositiveCumulantLayerIndex ell.1)
    (port : M.data.LayerPort (layerCutSourcePhysicalLayer parameters ell M representative k)) :
    (layerCutTaggedPortEquiv parameters ell M representative).symm port.1 =
      ⟨k, M.data.layerCutPortEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k) port⟩ := by
  apply (layerCutTaggedPortEquiv parameters ell M representative).injective
  rw [Equiv.apply_symm_apply, layerCutTaggedPortEquiv_mk, Equiv.symm_apply_apply]

/-- Every actual tagged port retains its original top/bottom side. -/
@[simp] theorem layerCutTaggedPortEquiv_side
    (port : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.incidence.portSide (layerCutTaggedPortEquiv parameters ell M representative port) =
      equation588TaggedPortSide
        (layerCutExactRegularSequence parameters ell M representative) port := by
  rcases port with ⟨k, port⟩
  exact M.data.layerCutPortSigmaEquiv_side M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative k) port

/-- The complete tagged recovery maps commute with actual port-to-atom incidence. -/
@[simp] theorem layerCutTaggedPortEquiv_atom
    (port : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutTaggedAtomEquiv parameters ell M representative
        (equation588TaggedPortAtom
          (layerCutExactRegularSequence parameters ell M representative) port) =
      M.data.incidence.portAtom
        (layerCutTaggedPortEquiv parameters ell M representative port) := by
  rcases port with ⟨k, port⟩
  exact M.data.layerCutPortSigmaEquiv_atom M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative k) port

end

end Boltzmann.HardSphere
