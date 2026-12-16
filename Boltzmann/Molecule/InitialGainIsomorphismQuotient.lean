module

public import Boltzmann.Molecule.InitialGainErrorRepresentative

/-!
# The gain-preserving target classes used by the actual source sums

Keep the original complete molecule/root-label isomorphism and the exact
image of its selected initial gain ends. The regular and bounded-error
targets below restrict this SAME relation to full qualified representatives
with the original literal root labels. No integral is declared invariant
merely by forming these quotients.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

namespace InitialGainMoleculeIso

/-- Identity keeps every actual selected gain end. -/
def refl (M : InitialGainMolecule) : InitialGainMoleculeIso M M where
  moleculeIso := LabeledMoleculeIso.refl M.molecule
  gain_map := by
    have same : (LabeledMoleculeIso.refl M.molecule).dataIso.incidenceIso.bottomEndEquiv.toEmbedding =
        Function.Embedding.refl M.molecule.data.incidence.BottomEnd := by
      ext edge
      exact congrArg Subtype.val
        (RawIncidenceIso.bottomEndEquiv_refl_apply M.molecule.data.incidence edge)
    rw [same, Finset.map_refl]

/-- The inverse molecule map recovers precisely the original gain set. -/
def symm {source target : InitialGainMolecule} (iso : InitialGainMoleculeIso source target) :
    InitialGainMoleculeIso target source where
  moleculeIso := iso.moleculeIso.symm
  gain_map := by
    have inverse : iso.moleculeIso.symm.dataIso.incidenceIso.bottomEndEquiv =
        iso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.symm := by
      ext edge
      rfl
    rw [inverse]
    ext edge
    rw [Finset.mem_map_equiv, Equiv.symm_symm, ← iso.gain_map,
      Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Composition carries the same initial gains through both real maps. -/
def trans {first second third : InitialGainMolecule}
    (left : InitialGainMoleculeIso first second) (right : InitialGainMoleculeIso second third) :
    InitialGainMoleculeIso first third where
  moleculeIso := left.moleculeIso.trans right.moleculeIso
  gain_map := by
    have composed : (left.moleculeIso.trans right.moleculeIso).dataIso.incidenceIso.bottomEndEquiv.toEmbedding =
        left.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding.trans
          right.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding := by
      ext edge
      exact congrArg Subtype.val (RawIncidenceIso.bottomEndEquiv_trans_apply
        left.moleculeIso.dataIso.incidenceIso right.moleculeIso.dataIso.incidenceIso edge)
    rw [composed, ← Finset.map_map, left.gain_map, right.gain_map]

end InitialGainMoleculeIso

/-- Existence of a genuine full molecule isomorphism preserving the gains. -/
def InitialGainMoleculeEquivalent (source target : InitialGainMolecule) : Prop :=
  Nonempty (InitialGainMoleculeIso source target)

/-- The actual equivalence relation includes the gain decoration. -/
def initialGainMoleculeSetoid : Setoid InitialGainMolecule where
  r := InitialGainMoleculeEquivalent
  iseqv := ⟨fun M => ⟨InitialGainMoleculeIso.refl M⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,
    fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- The common gain-preserving molecule class. -/
abbrev InitialGainMoleculeClass := Quotient initialGainMoleculeSetoid

/-- Actual full regular representatives with their fixed literal roots. -/
abbrev InitialGainExactFRootRepresentative
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  {M : InitialGainMolecule // M.ExactIsFRepresentative parameters ∧
    M.molecule.data.IsFull ∧ M.molecule.labels.rootLabelSet M.molecule.data.layers = H}

/-- The corrected full regular target, with gains retained in the quotient. -/
abbrev InitialGainExactFRootClass
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  Quotient (Setoid.comap
    (Subtype.val : InitialGainExactFRootRepresentative parameters H → InitialGainMolecule)
    initialGainMoleculeSetoid)

/-- Actual full error representatives keep the original bounded top caps. -/
abbrev InitialGainExactFErrorRootRepresentative
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  {M : InitialGainMolecule // M.ExactIsFErrorRepresentativeBounded parameters ∧
    M.molecule.data.IsFull ∧ M.molecule.labels.rootLabelSet M.molecule.data.layers = H}

/-- The bounded corrected error target uses the same gain-preserving relation. -/
abbrev InitialGainExactFErrorRootClass
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  Quotient (Setoid.comap
    (Subtype.val : InitialGainExactFErrorRootRepresentative parameters H → InitialGainMolecule)
    initialGainMoleculeSetoid)

end
end Boltzmann.Molecule
