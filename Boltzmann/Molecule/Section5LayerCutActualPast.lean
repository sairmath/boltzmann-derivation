module

public import Boltzmann.Molecule.Section5LayerCutPhysicalGate
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# Actual event-time past under a layer cut

Source: Definitions 3.8(4), 3.17 and 3.22, and (5.92)--(5.94),
arXiv:2408.07818v3, printed pp.28, 30--32, 58--59. The actual shifted
layer-time bounds of an associated topological reduction imply that its
strict-past atom set is precisely the union of all strictly lower layers
and the actual strict past in the current layer. This is a proved
identity for `AssociatedTopologicalReduction.completedBefore`, not a
postulated history-view compatibility condition.

The query belongs to the lower-open, upper-closed current-layer window.
That endpoint convention is necessary: at the lower endpoint an atom
in the preceding layer can have the same event time and is not yet past.
Upper-layer atoms are excluded from the strict past, but this does not
claim that their finite prescribed gates are disabled. No selected-flow
conjugacy or full operator composition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds) {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)
  (query : ℝ≥0)

/-- Every genuinely represented lower-layer event is strictly before a
query strictly above the current layer's lower time boundary. -/
theorem eventTime_lt_query_of_lower_layer
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    {atom : data.incidence.Atom}
    (lower : (data.layers.atomLayer atom).1 < layer.1) :
    r.events.eventTime atom < query := by
  have indices : (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 ≤
      layer.1 - data.layers.bounds.ellLo := by
    have := AtomLayer.lower_le (data.layers.atomLayer atom)
    omega
  have castIndices :
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) ≤
        ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) := by exact_mod_cast indices
  exact lt_of_le_of_lt ((r.layer_time atom).2.trans
    (mul_le_mul_of_nonneg_right castIndices zero_le)) afterLower

/-- No genuinely represented upper-layer event is in the strict past at
or before the current layer's upper boundary. -/
theorem query_le_eventTime_of_upper_layer
    (beforeUpper : query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    {atom : data.incidence.Atom}
    (upper : layer.1 < (data.layers.atomLayer atom).1) :
    query ≤ r.events.eventTime atom := by
  have indices : layer.1 - data.layers.bounds.ellLo + 1 ≤
      (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo := by
    have := AtomLayer.lower_le layer
    omega
  have castIndices :
      ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) ≤
        (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) := by
    exact_mod_cast indices
  exact beforeUpper.trans ((mul_le_mul_of_nonneg_right castIndices zero_le).trans
    (r.layer_time atom).1)

/-- The current-layer strict past, using the actual ambient event times
and the actual layer-cut atom decoder. -/
def localCompletedBefore : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer) :=
  Finset.univ.filter (fun atom => r.events.eventTime
    (((data.layerCutAtomEquivIdentity layer).symm atom).1) < query)

/-- The named current-layer atom is past exactly when its original
represented event is strictly before the same physical query time. -/
theorem mem_localCompletedBefore_naming_iff
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.layerCutAtomEquivIdentity layer atom ∈
      localCompletedBefore data wellFormed layer r query ↔
    r.events.eventTime atom.1 < query := by
  constructor
  · intro member
    have before := (Finset.mem_filter.mp member).2
    simpa only [Equiv.symm_apply_apply] using before
  · intro before
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Equiv.symm_apply_apply] using before

/-- The actual reduction's completed set has the required layer split.
Both sides are the existing literal atom carriers, with no history oracle. -/
theorem completedBefore_eq_completedBeforeLayer
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau)) :
    r.completedBefore query = completedBeforeLayer data wellFormed layer
      (localCompletedBefore data wellFormed layer r query) := by
  classical
  ext atom
  simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases lt_trichotomy (data.layers.atomLayer atom).1 layer.1 with lower | same | upper
  · exact iff_of_true
      (eventTime_lt_query_of_lower_layer data layer r query afterLower lower)
      (mem_completedBeforeLayer_of_lower data wellFormed layer _ lower)
  · have retained : atom ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer atom).mpr (Subtype.ext same)
    exact ((mem_completedBeforeLayer_current_iff data wellFormed layer
      (localCompletedBefore data wellFormed layer r query) ⟨atom, retained⟩).trans
      (mem_localCompletedBefore_naming_iff data wellFormed layer r query
        ⟨atom, retained⟩)).symm
  · have notPast := not_lt.mpr
      (query_le_eventTime_of_upper_layer data layer r query beforeUpper upper)
    have notSplit : atom ∉ completedBeforeLayer data wellFormed layer
        (localCompletedBefore data wellFormed layer r query) := by
      rw [completedBeforeLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      rintro (⟨_, lower⟩ | ⟨localAtom, _, equal⟩)
      · exact (not_lt_of_gt upper) lower
      · have sameLayer := (data.layers.mem_atomsAt layer
          (((data.layerCutAtomEquivIdentity layer).symm localAtom).1)).mp
          ((data.layerCutAtomEquivIdentity layer).symm localAtom).2
        rw [equal] at sameLayer
        exact (ne_of_gt upper) (congrArg Subtype.val sameLayer)
    exact iff_of_false notPast notSplit

/-- The genuine reduction strict past gives the exact cut/ambient
readiness equivalence at every current-layer atom. -/
theorem enabledNextCollisionAtom_completedBefore_naming_iff
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    IsEnabledNextCollisionAtom (data.layerCutMoleculeData wellFormed layer)
      (localCompletedBefore data wellFormed layer r query)
      (data.layerCutAtomEquivIdentity layer atom) ↔
    IsEnabledNextCollisionAtom data (r.completedBefore query) atom.1 := by
  rw [completedBefore_eq_completedBeforeLayer data wellFormed layer r query
    afterLower beforeUpper]
  exact enabledNextCollisionAtom_naming_iff data wellFormed layer _ atom

/-- The actual local gate is exactly a current-layer ambient gate witness
for the same physical pair, using the actual represented strict past. -/
theorem moleculePrescribedGate_completedBefore_iff_exists_currentLayer
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount) :
    MoleculePrescribedGate (data.layerCutMoleculeData wellFormed layer) localLabels
      (localCompletedBefore data wellFormed layer r query) pair ↔
    ∃ atom : data.incidence.AtomIn (data.layers.atomsAt layer),
      IsEnabledNextCollisionAtom data (r.completedBefore query) atom.1 ∧
      NormalizedParticlePairIntersectsAtAtom data ambientLabels
        (particlePair data wellFormed layer localLabels ambientLabels pair) atom.1 := by
  rw [completedBefore_eq_completedBeforeLayer data wellFormed layer r query
    afterLower beforeUpper]
  exact moleculePrescribedGate_iff_exists_currentLayer data wellFormed layer
    localLabels ambientLabels _ pair

/-- In particular an actual cut gate always implies the same ambient
gate on the genuine physical strict past; no future-layer converse. -/
theorem moleculePrescribedGate_completedBefore_implies_ambient
    (afterLower : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair (data.layerCutMoleculeData wellFormed layer).incidence.lineCount)
    (gate : MoleculePrescribedGate (data.layerCutMoleculeData wellFormed layer) localLabels
      (localCompletedBefore data wellFormed layer r query) pair) :
    MoleculePrescribedGate data ambientLabels (r.completedBefore query)
      (particlePair data wellFormed layer localLabels ambientLabels pair) := by
  obtain ⟨atom, ready, pairAt⟩ :=
    (moleculePrescribedGate_completedBefore_iff_exists_currentLayer data wellFormed
      layer r query afterLower beforeUpper localLabels ambientLabels pair).mp gate
  exact ⟨atom.1, ready, pairAt⟩

end
end Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
