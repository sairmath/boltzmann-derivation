module

public import Boltzmann.HardSphere.Equation588PiecewiseTaggedCarriers
public import Boltzmann.HardSphere.Equation588CandidateLayerData

/-!
# Implemented atom, port, and link transport under actual piecewise maps

Source: complete atom, edge, port, and initial-link data in Definition 3.1,
printed pages 25--26; adjacent source-piece merging before (5.88), pages
57--58 with Figure 11, of the locked arXiv:2408.07818v3 paper.

Actual tagged atom, port, and link equivalences cross BOTH independent
tagged-carrier/Identity bridges. Forward and inverse naming laws keep each
implementation map explicit. Kind, port ownership, port side, and exact
absolute atom layer commute on the entire implemented carriers.
No cardinality equality or label identification substitutes for a map.

These helpers require only actual piecewise MoleculeDataIso maps. They
require no interface compatibility, label law, kernel, forest, or root-family
equality. Edge slots, redirected port edges, and full incidence naturality
are handled separately; no coarse source-class descent or (5.88) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)

/-- The actual raw atom equivalence crosses both explicit identity bridges. -/
def equation588CandidateRawAtomEquivOfPieceIso :
    (equation588CandidateRawIncidence source).Atom ≃
      (equation588CandidateRawIncidence target).Atom :=
  (equation588TaggedAtomEquivIdentity
    source).symm.trans
      ((equation588TaggedAtomEquivOfPieceIso source target pieceIso).trans
        (equation588TaggedAtomEquivIdentity target))

@[simp] theorem equation588CandidateRawAtomEquivOfPieceIso_identity
    (entity : Equation588TaggedAtom source) :
    equation588CandidateRawAtomEquivOfPieceIso source target pieceIso
        (equation588TaggedAtomEquivIdentity source entity) =
      equation588TaggedAtomEquivIdentity target
        (equation588TaggedAtomEquivOfPieceIso source target pieceIso entity) := by
  change equation588TaggedAtomEquivIdentity target
    (equation588TaggedAtomEquivOfPieceIso source target pieceIso
      ((equation588TaggedAtomEquivIdentity source).symm
        (equation588TaggedAtomEquivIdentity
          source entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588CandidateRawAtomEquivOfPieceIso_symm_identity
    (entity : Equation588TaggedAtom target) :
    (equation588CandidateRawAtomEquivOfPieceIso source target pieceIso).symm
        (equation588TaggedAtomEquivIdentity target entity) =
      equation588TaggedAtomEquivIdentity source
        ((equation588TaggedAtomEquivOfPieceIso source target pieceIso).symm entity) := by
  apply (equation588CandidateRawAtomEquivOfPieceIso source target pieceIso).injective
  rw [Equiv.apply_symm_apply,
    equation588CandidateRawAtomEquivOfPieceIso_identity, Equiv.apply_symm_apply]

/-- The implemented port equivalence crosses both registered tagged
carrier-to-Identity bridges; no finite enumeration is identified implicitly. -/
def equation588CandidateRawPortEquivOfPieceIso :
    (equation588CandidateRawIncidence source).Port ≃
      (equation588CandidateRawIncidence target).Port :=
  (equation588TaggedPortEquivIdentity
    source).symm.trans
      ((equation588TaggedPortEquivOfPieceIso source target pieceIso).trans
        (equation588TaggedPortEquivIdentity target))

@[simp] theorem equation588CandidateRawPortEquivOfPieceIso_identity
    (entity : Equation588TaggedPort source) :
    equation588CandidateRawPortEquivOfPieceIso source target pieceIso
        (equation588TaggedPortEquivIdentity source entity) =
      equation588TaggedPortEquivIdentity target
        (equation588TaggedPortEquivOfPieceIso source target pieceIso entity) := by
  change equation588TaggedPortEquivIdentity target
    (equation588TaggedPortEquivOfPieceIso source target pieceIso
      ((equation588TaggedPortEquivIdentity source).symm
        (equation588TaggedPortEquivIdentity
          source entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588CandidateRawPortEquivOfPieceIso_symm_identity
    (entity : Equation588TaggedPort target) :
    (equation588CandidateRawPortEquivOfPieceIso source target pieceIso).symm
        (equation588TaggedPortEquivIdentity target entity) =
      equation588TaggedPortEquivIdentity source
        ((equation588TaggedPortEquivOfPieceIso source target pieceIso).symm entity) := by
  apply (equation588CandidateRawPortEquivOfPieceIso source target pieceIso).injective
  rw [Equiv.apply_symm_apply,
    equation588CandidateRawPortEquivOfPieceIso_identity, Equiv.apply_symm_apply]

/-- The implemented link equivalence crosses both registered tagged
carrier-to-Identity bridges; no finite enumeration is identified implicitly. -/
def equation588CandidateRawLinkEquivOfPieceIso :
    (equation588CandidateRawIncidence source).Link ≃
      (equation588CandidateRawIncidence target).Link :=
  (equation588TaggedLinkEquivIdentity
    source).symm.trans
      ((equation588TaggedLinkEquivOfPieceIso source target pieceIso).trans
        (equation588TaggedLinkEquivIdentity target))

@[simp] theorem equation588CandidateRawLinkEquivOfPieceIso_identity
    (entity : Equation588TaggedLink source) :
    equation588CandidateRawLinkEquivOfPieceIso source target pieceIso
        (equation588TaggedLinkEquivIdentity source entity) =
      equation588TaggedLinkEquivIdentity target
        (equation588TaggedLinkEquivOfPieceIso source target pieceIso entity) := by
  change equation588TaggedLinkEquivIdentity target
    (equation588TaggedLinkEquivOfPieceIso source target pieceIso
      ((equation588TaggedLinkEquivIdentity source).symm
        (equation588TaggedLinkEquivIdentity
          source entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588CandidateRawLinkEquivOfPieceIso_symm_identity
    (entity : Equation588TaggedLink target) :
    (equation588CandidateRawLinkEquivOfPieceIso source target pieceIso).symm
        (equation588TaggedLinkEquivIdentity target entity) =
      equation588TaggedLinkEquivIdentity source
        ((equation588TaggedLinkEquivOfPieceIso source target pieceIso).symm entity) := by
  apply (equation588CandidateRawLinkEquivOfPieceIso source target pieceIso).injective
  rw [Equiv.apply_symm_apply,
    equation588CandidateRawLinkEquivOfPieceIso_identity, Equiv.apply_symm_apply]

/-- Atom kind commutes on every actual implemented atom. -/
theorem equation588CandidateRawAtomEquivOfPieceIso_kind
    (atom : (equation588CandidateRawIncidence source).Atom) :
    (equation588CandidateRawIncidence target).atomKind
        (equation588CandidateRawAtomEquivOfPieceIso source target pieceIso atom) =
      (equation588CandidateRawIncidence source).atomKind atom := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity source).surjective atom
  rw [equation588CandidateRawAtomEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_atomKind_naming,
    equation588CandidateRawIncidence_atomKind_naming]
  exact equation588TaggedAtomEquivOfPieceIso_kind source target pieceIso tagged

/-- Port ownership commutes in the exact direction required by RawIncidenceIso. -/
theorem equation588CandidateRawPortEquivOfPieceIso_atom
    (port : (equation588CandidateRawIncidence source).Port) :
    (equation588CandidateRawIncidence target).portAtom
        (equation588CandidateRawPortEquivOfPieceIso source target pieceIso port) =
      equation588CandidateRawAtomEquivOfPieceIso source target pieceIso
        ((equation588CandidateRawIncidence source).portAtom port) := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity source).surjective port
  rw [equation588CandidateRawPortEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_portAtom_naming,
    equation588CandidateRawIncidence_portAtom_naming,
    equation588CandidateRawAtomEquivOfPieceIso_identity]
  exact congrArg (equation588TaggedAtomEquivIdentity target)
    (equation588TaggedPortEquivOfPieceIso_atom source target pieceIso tagged)

theorem equation588CandidateRawPortEquivOfPieceIso_side
    (port : (equation588CandidateRawIncidence source).Port) :
    (equation588CandidateRawIncidence target).portSide
        (equation588CandidateRawPortEquivOfPieceIso source target pieceIso port) =
      (equation588CandidateRawIncidence source).portSide port := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity source).surjective port
  rw [equation588CandidateRawPortEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_portSide_naming,
    equation588CandidateRawIncidence_portSide_naming]
  exact equation588TaggedPortEquivOfPieceIso_side source target pieceIso tagged

/-- The absolute atom layer is unchanged after passing through both raw-atom
implementation bridges. The exact layer subtype, not just its cardinality, agrees. -/
theorem equation588CandidateRawAtomEquivOfPieceIso_layer
    (atom : (equation588CandidateRawIncidence source).Atom) :
    (equation588CandidateLayerData target).atomLayer
        (equation588CandidateRawAtomEquivOfPieceIso source target pieceIso atom) =
      (equation588CandidateLayerData source).atomLayer atom := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity source).surjective atom
  rw [equation588CandidateRawAtomEquivOfPieceIso_identity,
    equation588CandidateAtomLayer_tagged, equation588CandidateAtomLayer_tagged]
  rfl

end

end Boltzmann.HardSphere
