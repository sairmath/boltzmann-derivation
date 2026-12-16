module

public import Boltzmann.Molecule.Section5LayerCutGoverning

/-!
# Actual physical pair and current-layer governing gate under layer cutting

Source: Definition 3.17 and Footnote 6, page 30, and the supported
composition (5.92)--(5.94), pages 58--59, arXiv:2408.07818v3.
An actual normalized cut-particle pair embeds into the SAME two ambient
particles through the genuine occurring-line carrier. The cut governing
gate is exactly existence of a CURRENT-layer ambient enabled witness.
The current-layer qualifier is essential: no claim that arbitrary future
atoms are disabled, or that independently selected history views match,
is made. No dynamics, trajectory conjugacy or operator equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
open Boltzmann.HardSphere
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

/-- The genuine finite physical-particle inclusion, through local and
ambient normalized charts and the actual occurring-line decoder. -/
def particleEmbedding
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence) :
    Fin (data.layerCutMoleculeData wellFormed layer).incidence.lineCount ↪
      Fin data.incidence.lineCount where
  toFun particle := ambientLabels
    (((data.layerCutLineEquivIdentity layer).symm (localLabels.symm particle)).1)
  inj' := by
    intro first second equal
    apply localLabels.symm.injective
    apply (data.layerCutLineEquivIdentity layer).symm.injective
    exact Subtype.ext (ambientLabels.injective equal)

@[simp] theorem particleEmbedding_apply_line
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (line : data.ExactLayerLine layer) :
    particleEmbedding data wellFormed layer localLabels ambientLabels
      (localLabels (data.layerCutLineEquivIdentity layer line)) = ambientLabels line.1 := by
  simp only [particleEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]

/-- The actual unordered pair stays non-diagonal under physical inclusion. -/
def particlePair
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount) :
    DistinctParticlePair data.incidence.lineCount :=
  ⟨Sym2.map (particleEmbedding data wellFormed layer localLabels ambientLabels) pair.1,
    fun diagonal => pair.2 ((Sym2.isDiag_map
      (particleEmbedding data wellFormed layer localLabels ambientLabels).injective).mp diagonal)⟩

/-- The actual two physical particles intersect the named cut atom iff
their embedded ambient particles intersect its original current-layer atom. -/
theorem normalizedPairIntersectsAtAtom_iff
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    NormalizedParticlePairIntersectsAtAtom (data.layerCutMoleculeData wellFormed layer)
      localLabels pair (data.layerCutAtomEquivIdentity layer atom) ↔
    NormalizedParticlePairIntersectsAtAtom data ambientLabels
      (particlePair data wellFormed layer localLabels ambientLabels pair) atom.1 := by
  constructor
  · rintro ⟨first, second, pairEq, firstOn, secondOn⟩
    obtain ⟨first, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective first
    obtain ⟨second, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective second
    refine ⟨first.1, second.1, ?_,
      (data.layerCutRawIncidence_atomOnLine_naming_iff wellFormed layer
        (data.layerCutInitialLinkCount layer) atom first).mp firstOn,
      (data.layerCutRawIncidence_atomOnLine_naming_iff wellFormed layer
        (data.layerCutInitialLinkCount layer) atom second).mp secondOn⟩
    change Sym2.map _ pair.1 = _
    rw [pairEq, Sym2.map_mk, particleEmbedding_apply_line, particleEmbedding_apply_line]
  · rintro ⟨first, second, pairEq, firstOn, secondOn⟩
    have atomLayer := (data.layers.mem_atomsAt layer atom.1).mp atom.2
    have firstOccurs : first ∈ data.layers.linesOccurringAt layer := by
      apply (data.layers.mem_linesOccurringAt layer first).mpr
      rw [← atomLayer]
      exact wellFormed.layerWellFormed.atomsWithinLifespans firstOn
    have secondOccurs : second ∈ data.layers.linesOccurringAt layer := by
      apply (data.layers.mem_linesOccurringAt layer second).mpr
      rw [← atomLayer]
      exact wellFormed.layerWellFormed.atomsWithinLifespans secondOn
    let firstRetained : data.ExactLayerLine layer := ⟨first, firstOccurs⟩
    let secondRetained : data.ExactLayerLine layer := ⟨second, secondOccurs⟩
    refine ⟨data.layerCutLineEquivIdentity layer firstRetained,
      data.layerCutLineEquivIdentity layer secondRetained, ?_,
      (data.layerCutRawIncidence_atomOnLine_naming_iff wellFormed layer
        (data.layerCutInitialLinkCount layer) atom firstRetained).mpr firstOn,
      (data.layerCutRawIncidence_atomOnLine_naming_iff wellFormed layer
        (data.layerCutInitialLinkCount layer) atom secondRetained).mpr secondOn⟩
    apply Sym2.map.injective (particleEmbedding data wellFormed layer localLabels ambientLabels).injective
    rw [Sym2.map_mk, particleEmbedding_apply_line, particleEmbedding_apply_line]
    exact pairEq

/-- The EXISTING local prescribed gate is exactly the current-layer part
of the ambient physical gate after all lower atoms are completed. -/
theorem moleculePrescribedGate_iff_exists_currentLayer
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount) :
    MoleculePrescribedGate (data.layerCutMoleculeData wellFormed layer) localLabels localCompleted pair ↔
      ∃ atom : data.incidence.AtomIn (data.layers.atomsAt layer),
        IsEnabledNextCollisionAtom data
          (completedBeforeLayer data wellFormed layer localCompleted) atom.1 ∧
        NormalizedParticlePairIntersectsAtAtom data ambientLabels
          (particlePair data wellFormed layer localLabels ambientLabels pair) atom.1 := by
  constructor
  · rintro ⟨atom, ready, pairAt⟩
    obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
    exact ⟨atom,
      (enabledNextCollisionAtom_naming_iff data wellFormed layer localCompleted atom).mp ready,
      (normalizedPairIntersectsAtAtom_iff data wellFormed layer localLabels ambientLabels pair atom).mp pairAt⟩
  · rintro ⟨atom, ready, pairAt⟩
    exact ⟨data.layerCutAtomEquivIdentity layer atom,
      (enabledNextCollisionAtom_naming_iff data wellFormed layer localCompleted atom).mpr ready,
      (normalizedPairIntersectsAtAtom_iff data wellFormed layer localLabels ambientLabels pair atom).mpr pairAt⟩

/-- Every actual local gate witness is a genuine ambient gate witness
for the SAME physical pair. The unsupported converse is not asserted. -/
theorem moleculePrescribedGate_implies_ambient
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount)
    (gate : MoleculePrescribedGate (data.layerCutMoleculeData wellFormed layer)
      localLabels localCompleted pair) :
    MoleculePrescribedGate data ambientLabels
      (completedBeforeLayer data wellFormed layer localCompleted)
      (particlePair data wellFormed layer localLabels ambientLabels pair) := by
  obtain ⟨atom, ready, pairAt⟩ :=
    (moleculePrescribedGate_iff_exists_currentLayer data wellFormed layer
      localLabels ambientLabels localCompleted pair).mp gate
  exact ⟨atom.1, ready, pairAt⟩

end
end Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
