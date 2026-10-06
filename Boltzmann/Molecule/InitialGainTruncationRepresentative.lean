module

public import Boltzmann.Molecule.InitialGainRepresentative

/-!
# The actual truncation class with the original initial gains

Definition 3.20(4) keeps all strictly lower exact clauses and the complete
exceptional top clause. The author-approved isolated initial vertices only
extend the bottom support alternative. The same molecule, ordinary initial
forest, top bounds and raw-line lifespan condition remain unchanged.

This predicate is consumed by the actual positive-layer truncation splice;
an empty gain recovers the existing exact truncation predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainMolecule
noncomputable section

/-- The corrected actual truncation predicate, retaining the genuine top
clause and allowing precisely the selected initial link-or-gain support. -/
def ExactIsFTruncationErrorRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (decorated : InitialGainMolecule) : Prop :=
  let M := decorated.molecule
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    M.data.layers.AllParticleLinesHaveNonemptyLifespan ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) ∧
    M.data.BottomInitialLinkGraphIsForest M.wellFormed ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        decorated.gain.Definition320ClauseDAt M.wellFormed layer) ∧
    MoleculeData.Definition320TruncationTopClause parameters M.data M.wellFormed

@[simp] theorem ofMolecule_exactIsFTruncationErrorRepresentative
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule) :
    (ofMolecule M).ExactIsFTruncationErrorRepresentative parameters ↔
      MoleculeData.ExactIsFTruncationErrorRepresentative parameters M := by
  simp only [ExactIsFTruncationErrorRepresentative, ofMolecule,
    MoleculeData.ExactIsFTruncationErrorRepresentative, InitialGainSet.empty_clauseDAt]

end
end Boltzmann.Molecule.InitialGainMolecule
