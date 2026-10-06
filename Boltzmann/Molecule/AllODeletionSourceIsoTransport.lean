module

public import Boltzmann.Molecule.ODeletionLineCoherentNormalForm

/-!
# Actual complete-deletion transport across a source isomorphism

Given an exact source isomorphism and an actual complete O-deletion chain
from the renamed source, this module constructs a complete chain from the
original source together with an exact terminal isomorphism. The terminal
line map commutes with the supplied source isomorphism and deletion chain.

The two cases matter. For an already-C renamed source, the new chain is
the zero-step chain on the ORIGINAL source and the terminal isomorphism is
the supplied source isomorphism. For a nonempty chain, only the first
deletion is precomposed with the inverse source isomorphism; the remaining
chain and its concrete target are unchanged. Isomorphic molecule data are
never identified by an equality, and no extra normalization premise is used.

Only public one-step source-isomorphism transport is used. This provides a
public construction independently of the private helper inside the proved
global-confluence argument. It does not construct a deletion chain when
none has been supplied, or assert a component-restriction surgery square.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace AllODeletion

/-- An actual complete chain from the original source and a terminal
isomorphism to the supplied chain's target, with the exact line square. -/
structure SourceIsoTransportWitness
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) where
  transportedTarget : MoleculeData
  transported : AllODeletion source transportedTarget
  targetIso : MoleculeDataIso transportedTarget target
  lineEquiv_map : ∀ line : source.incidence.Line,
    targetIso.incidenceIso.lineEquiv (transported.lineEquiv line) =
      deletion.lineEquiv (sourceIso.incidenceIso.lineEquiv line)

/-- Transport an existing complete deletion across its source isomorphism,
retaining the full original tail and target whenever a first deletion is
present. The zero-step case retains a genuine terminal isomorphism. -/
def transportSourceIso
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) :
    SourceIsoTransportWitness sourceIso deletion := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      exact {
        transportedTarget := source
        transported := AllODeletion.done source
          (sourceIso.symm.wellFormed wellFormed)
          (sourceIso.incidenceIso.symm.isCMolecule isCMolecule)
        targetIso := sourceIso
        lineEquiv_map := fun _ => rfl
      }
  | @step _ middle _ first rest =>
      exact {
        transportedTarget := target
        transported := AllODeletion.step
          (first.precomposeSourceIso sourceIso.symm) rest
        targetIso := MoleculeDataIso.refl target
        lineEquiv_map := by
          intro line
          change rest.lineEquiv
              ((first.precomposeSourceIso sourceIso.symm).lineEquiv line) =
            rest.lineEquiv
              (first.lineEquiv (sourceIso.incidenceIso.lineEquiv line))
          apply congrArg rest.lineEquiv
          rw [ODeletion.precomposeSourceIso_lineEquiv_apply]
          change first.lineEquiv
            (sourceIso.incidenceIso.lineEquiv.symm.symm line) = _
          rw [Equiv.symm_symm]
      }

/-- Literal line square of the constructed transport. -/
theorem transportSourceIso_lineEquiv_map
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) (line : source.incidence.Line) :
    (transportSourceIso sourceIso deletion).targetIso.incidenceIso.lineEquiv
        ((transportSourceIso sourceIso deletion).transported.lineEquiv line) =
      deletion.lineEquiv (sourceIso.incidenceIso.lineEquiv line) :=
  (transportSourceIso sourceIso deletion).lineEquiv_map line

/-- The inverse line square uses the exact inverses of the supplied and
constructed maps. This is valid for every certified transport witness. -/
theorem SourceIsoTransportWitness.lineEquiv_symm_map
    {source renamed target : MoleculeData}
    {sourceIso : MoleculeDataIso source renamed}
    {deletion : AllODeletion renamed target}
    (witness : SourceIsoTransportWitness sourceIso deletion)
    (line : target.incidence.Line) :
    witness.transported.lineEquiv.symm
        (witness.targetIso.incidenceIso.lineEquiv.symm line) =
      sourceIso.incidenceIso.lineEquiv.symm (deletion.lineEquiv.symm line) := by
  apply witness.transported.lineEquiv.injective
  apply witness.targetIso.incidenceIso.lineEquiv.injective
  rw [witness.transported.lineEquiv.apply_symm_apply,
    witness.targetIso.incidenceIso.lineEquiv.apply_symm_apply,
    witness.lineEquiv_map, sourceIso.incidenceIso.lineEquiv.apply_symm_apply,
    deletion.lineEquiv.apply_symm_apply]

/-- In the zero-step case the transported terminal data are the original
source, not the isomorphic renamed source. -/
@[simp]
theorem transportSourceIso_done_target
    {source renamed : MoleculeData} (sourceIso : MoleculeDataIso source renamed)
    (wellFormed : renamed.WellFormed) (isCMolecule : renamed.IsCMolecule) :
    (transportSourceIso sourceIso
      (AllODeletion.done renamed wellFormed isCMolecule)).transportedTarget = source :=
  rfl

/-- The zero-step transported chain uses the actually transported source
well-formedness and C-only certificates. -/
@[simp]
theorem transportSourceIso_done_transported
    {source renamed : MoleculeData} (sourceIso : MoleculeDataIso source renamed)
    (wellFormed : renamed.WellFormed) (isCMolecule : renamed.IsCMolecule) :
    (transportSourceIso sourceIso
      (AllODeletion.done renamed wellFormed isCMolecule)).transported =
      AllODeletion.done source (sourceIso.symm.wellFormed wellFormed)
        (sourceIso.incidenceIso.symm.isCMolecule isCMolecule) :=
  rfl

/-- The zero-step terminal isomorphism is exactly the supplied source
isomorphism; it is not replaced by a claimed equality of data. -/
@[simp]
theorem transportSourceIso_done_targetIso
    {source renamed : MoleculeData} (sourceIso : MoleculeDataIso source renamed)
    (wellFormed : renamed.WellFormed) (isCMolecule : renamed.IsCMolecule) :
    (transportSourceIso sourceIso
      (AllODeletion.done renamed wellFormed isCMolecule)).targetIso = sourceIso :=
  rfl

/-- A nonempty supplied chain keeps its literal original target. -/
@[simp]
theorem transportSourceIso_step_target
    {source renamed middle target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (first : ODeletion renamed middle) (rest : AllODeletion middle target) :
    (transportSourceIso sourceIso (AllODeletion.step first rest)).transportedTarget =
      target :=
  rfl

/-- Only the first deletion changes in the nonempty case. Its source
transport uses the inverse source isomorphism with the required orientation. -/
@[simp]
theorem transportSourceIso_step_transported
    {source renamed middle target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (first : ODeletion renamed middle) (rest : AllODeletion middle target) :
    (transportSourceIso sourceIso (AllODeletion.step first rest)).transported =
      AllODeletion.step (first.precomposeSourceIso sourceIso.symm) rest :=
  rfl

/-- The unchanged nonempty-chain target has the literal identity
isomorphism as its terminal comparison. -/
@[simp]
theorem transportSourceIso_step_targetIso
    {source renamed middle target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (first : ODeletion renamed middle) (rest : AllODeletion middle target) :
    (transportSourceIso sourceIso (AllODeletion.step first rest)).targetIso =
      MoleculeDataIso.refl target :=
  rfl

end AllODeletion

end

end Boltzmann.Molecule
