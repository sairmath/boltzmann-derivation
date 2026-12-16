module

public import Boltzmann.Molecule.InitialGainRepresentative
public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# Initial gains in the actual bounded error family

The error terminal retains its original top condition and caps. Only the
strictly lower bottom-support condition gains the author-approved isolated
vertex alternative. These predicates are consumed by the actual Section 5
error splice; an empty gain recovers the existing exact error family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainMolecule
noncomputable section

/-- The actual exact error predicate with the corrected initial support. -/
def ExactIsFErrorRepresentative (parameters : MoleculeData.Definition320Parameters)
    (decorated : InitialGainMolecule) : Prop :=
  let M := decorated.molecule
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    M.data.layers.AllParticleLinesHaveNonemptyLifespan ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    MoleculeData.ExactDefinition320TopErrorClauseA parameters M.data ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    M.data.ExactDefinition320ClauseC M.wellFormed ∧
    ∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        decorated.gain.Definition320ClauseDAt M.wellFormed layer

/-- The same top caps as the original bounded reading of Definition 3.20(2). -/
def ExactIsFErrorRepresentativeBounded (parameters : MoleculeData.Definition320Parameters)
    (decorated : InitialGainMolecule) : Prop :=
  decorated.ExactIsFErrorRepresentative parameters ∧
    MoleculeData.ExactDefinition320TopErrorRetainedCaps parameters
      decorated.molecule.data decorated.molecule.wellFormed

@[simp] theorem ofMolecule_exactIsFErrorRepresentative
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule) :
    (ofMolecule M).ExactIsFErrorRepresentative parameters ↔
      MoleculeData.ExactIsFErrorRepresentative parameters M := by
  simp only [ExactIsFErrorRepresentative, ofMolecule, MoleculeData.ExactIsFErrorRepresentative,
    InitialGainSet.empty_clauseDAt]

@[simp] theorem ofMolecule_exactIsFErrorRepresentativeBounded
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule) :
    (ofMolecule M).ExactIsFErrorRepresentativeBounded parameters ↔
      MoleculeData.ExactIsFErrorRepresentativeBounded parameters M := by
  change ((ofMolecule M).ExactIsFErrorRepresentative parameters ∧
    MoleculeData.ExactDefinition320TopErrorRetainedCaps parameters M.data M.wellFormed) ↔ _
  exact and_congr (ofMolecule_exactIsFErrorRepresentative parameters M) Iff.rfl

end
end Boltzmann.Molecule.InitialGainMolecule
