module

public import Boltzmann.HardSphere.Section5ActualSubsetChartComparison

/-!
# Actual pair-union comparison from the two original molecule charts

The union correspondence is constructed from the original disjoint particle
sets and the two complete data isomorphisms. The actual no-cross comparison
therefore needs only agreement of the original line phases, not a supplied
union covariance or collision equivalence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d K N ell : ℕ}

/-- The exact subset-label correspondence read from a complete data map. -/
def moleculeDataIsoLabelEquiv
    {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data) :
    Definition51SubsetLabel first.particleSet ≃ Definition51SubsetLabel second.particleSet :=
  first.lineLabelEquiv.symm.trans (iso.incidenceIso.lineEquiv.trans second.lineLabelEquiv)

variable {source : Definition53DisjointMoleculePair K ell} {target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (secondIso : MoleculeDataIso source.second.data target.second.data)

/-- The original pair union is the disjoint sum of its actual two subsets. -/
def pairDataIsoUnionLabelEquiv :
    Definition51SubsetLabel source.unionParticleSet ≃ Definition51SubsetLabel target.unionParticleSet :=
  (Equiv.Finset.union source.first.particleSet source.second.particleSet source.particleSets_disjoint).symm.trans
    ((Equiv.sumCongr (moleculeDataIsoLabelEquiv firstIso) (moleculeDataIsoLabelEquiv secondIso)).trans
      (Equiv.Finset.union target.first.particleSet target.second.particleSet target.particleSets_disjoint))

theorem pairDataIsoUnionLabelEquiv_first (label : Definition51SubsetLabel source.first.particleSet) :
    pairDataIsoUnionLabelEquiv firstIso secondIso (source.firstLabelInUnion label) =
      target.firstLabelInUnion (moleculeDataIsoLabelEquiv firstIso label) := by
  have pre := Equiv.Finset.union_symm_left source.particleSets_disjoint label.2
    (show label.1 ∈ source.first.particleSet ∪ source.second.particleSet from Finset.mem_union_left _ label.2)
  change (Equiv.Finset.union target.first.particleSet target.second.particleSet target.particleSets_disjoint)
    ((Equiv.sumCongr (moleculeDataIsoLabelEquiv firstIso) (moleculeDataIsoLabelEquiv secondIso))
      ((Equiv.Finset.union source.first.particleSet source.second.particleSet source.particleSets_disjoint).symm
        (source.firstLabelInUnion label))) = _
  erw [pre]
  rfl

theorem pairDataIsoUnionLabelEquiv_second (label : Definition51SubsetLabel source.second.particleSet) :
    pairDataIsoUnionLabelEquiv firstIso secondIso (source.secondLabelInUnion label) =
      target.secondLabelInUnion (moleculeDataIsoLabelEquiv secondIso label) := by
  have pre := Equiv.Finset.union_symm_right source.particleSets_disjoint label.2
    (show label.1 ∈ source.first.particleSet ∪ source.second.particleSet from Finset.mem_union_right _ label.2)
  change (Equiv.Finset.union target.first.particleSet target.second.particleSet target.particleSets_disjoint)
    ((Equiv.sumCongr (moleculeDataIsoLabelEquiv firstIso) (moleculeDataIsoLabelEquiv secondIso))
      ((Equiv.Finset.union source.first.particleSet source.second.particleSet source.particleSets_disjoint).symm
        (source.secondLabelInUnion label))) = _
  erw [pre]
  rfl

private theorem mapped_phase
    {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N)
    (phases : ∀ line, secondInput (second.particleLabel (iso.incidenceIso.lineEquiv line)) =
      firstInput (first.particleLabel line)) (label : Definition51SubsetLabel first.particleSet) :
    secondInput (moleculeDataIsoLabelEquiv iso label).1 = firstInput label.1 := by
  have same := phases (first.lineLabelEquiv.symm label)
  simpa only [moleculeDataIsoLabelEquiv, Equiv.trans_apply,
    Definition53OneLayerCMolecule.particleLabel, Equiv.apply_symm_apply] using same

/-- The actual union no-cross event is transported by the two complete
molecule charts. ONE local union-input set precedes ALL ambient inputs,
matching line phases and observation windows. -/
theorem ae_pairDataIso_noCross_allInputs
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ selected : Definition51PartialConfiguration d source.unionParticleSet ∂volume,
      ∀ (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N),
      definition51RestrictConfiguration source.unionParticleSet firstInput = selected →
      (∀ line, secondInput (target.first.particleLabel (firstIso.incidenceIso.lineEquiv line)) =
        firstInput (source.first.particleLabel line)) →
      (∀ line, secondInput (target.second.particleLabel (secondIso.incidenceIso.lineEquiv line)) =
        firstInput (source.second.particleLabel line)) → ∀ tau : ℝ≥0,
      NoCrossCollision hd positive Lambda Gamma tau source firstInput ↔
        NoCrossCollision hd positive Lambda Gamma tau target secondInput := by
  filter_upwards [ae_pairNoCrossCollision_chart_allInputs hd positive Lambda Gamma source target
    (pairDataIsoUnionLabelEquiv firstIso secondIso)
    (moleculeDataIsoLabelEquiv firstIso) (moleculeDataIsoLabelEquiv secondIso)
    (pairDataIsoUnionLabelEquiv_first firstIso secondIso)
    (pairDataIsoUnionLabelEquiv_second firstIso secondIso)] with selected comparison
  intro firstInput secondInput restriction firstPhases secondPhases tau
  apply comparison firstInput secondInput restriction _ tau
  intro label
  obtain ⟨part, rfl⟩ := (Equiv.Finset.union source.first.particleSet source.second.particleSet
    source.particleSets_disjoint).surjective label
  cases part with
  | inl label =>
      change secondInput (pairDataIsoUnionLabelEquiv firstIso secondIso (source.firstLabelInUnion label)).1 = _
      rw [pairDataIsoUnionLabelEquiv_first]
      exact mapped_phase firstIso firstInput secondInput firstPhases label
  | inr label =>
      change secondInput (pairDataIsoUnionLabelEquiv firstIso secondIso (source.secondLabelInUnion label)).1 = _
      rw [pairDataIsoUnionLabelEquiv_second]
      exact mapped_phase secondIso firstInput secondInput secondPhases label

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
