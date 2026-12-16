module

public import Boltzmann.Molecule.ActualThinComponentOwner
public import Boltzmann.Estimates.ActualCutTotalRankBudget
public import Boltzmann.Estimates.ActualCutCyclicClusterCriterion
public import Boltzmann.Estimates.ActualRefinedComponentBound

/-!
# Actual regular-source thin layers on the same constructed refinement

Definition 12.8 and Proposition 12.9, proof Parts 2--3, printed137--138
of the locked arXiv:2408.07818v3 paper. Construct the actual regular-source
refining prefix ONCE, retaining its target, physical labels, fullness,
auxiliary forest and original deletion budget. On that SAME target's
actual temporal cut, use the proved complete-component cap and actual
atom-owner equality to apply the existing pure thin-index construction.

The literal finite atom fibers cover the cut, are pairwise disjoint and
are forests, including index zero. Each positive fiber has at most the
ORIGINAL layer's recollision number of atom-bond components, using the
proved whole-cut rank budget. Actual parents never point toward larger
indices. Index zero is identified with the absence of a positive exact
cluster in the SAME current physical-layer component owner fiber.

This is not the old ambient-survivor deletion process or a supplied
successful refinement. Empty-edge complete components remain in the
actual target; atom-fiber component counts do not count them as atoms.
The original zero-layer component count, multi-layer assembly, exception
counts, error-top scope and full P12.9/Chapter12 closure remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Construct the actual single-layer thin assignment from the original
full regular source, with SAME prefix, labels, literal cut and original
budget. No successful run, thin assignment, rank or count is supplied. -/
theorem exists_actualRegularThinLayerAssignment
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (layer : AtomLayer M.data.layers.bounds) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsExactLayerRefining layer ∧ N.data.IsFull ∧
      N.data.ExactLayerClusterGraphIsForest N.wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      (trace.stepCount : ℤ) ≤ M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line,
        N.labels (trace.lineEquiv line) = M.labels line) ∧
      let finalLayer := AtomLayer.cast trace.bounds_eq layer
      let cut := N.layerCut finalLayer
      ∃ index : cut.data.incidence.Atom → ℕ,
        (∀ atom, index atom ≤ parameters.recollisionCap + 1) ∧
        ((Finset.range (parameters.recollisionCap + 2)).biUnion
          (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
        (∀ k k' : ℕ, k ≠ k' →
          Disjoint (Finset.univ.filter fun atom => index atom = k)
            (Finset.univ.filter fun atom => index atom = k')) ∧
        (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
          (Finset.univ.filter fun atom => index atom = k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          (cut.data.incidence.bondComponentNumber
            (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ first second : cut.data.incidence.Atom,
          cut.data.incidence.Parent first second → ¬ index first < index second) ∧
        (∀ atom : cut.data.incidence.Atom, index atom = 0 ↔
          ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent finalLayer
              ((layerCutDefinition57ComponentEquiv N finalLayer).symm
                (cut.data.incidence.moleculeComponentOfAtom
                  cut.wellFormed.atomsHaveTwoBottomPorts atom)),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
              finalLayer cluster) := by
  classical
  obtain ⟨N, trace, refines, targetFull, targetForest, count, labels, cap⟩ :=
    exists_actualRefinedLayer_componentRecollision_le_of_exactF M member full layer
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let cut := N.layerCut finalLayer
  have rank := cut.wellFormed.def128_componentRank_le_of_componentCap
    parameters.recollisionCap cap
  let index : cut.data.incidence.Atom → ℕ :=
    cut.data.incidence.def128ThinIndex cut.wellFormed.bondOrientation
      cut.wellFormed.parentAcyclic parameters.recollisionCap rank
  have index_le (atom : cut.data.incidence.Atom) :
      index atom ≤ parameters.recollisionCap + 1 :=
    cut.data.incidence.def128_thinIndex_le
      (hacyclic := cut.wellFormed.parentAcyclic)
      (gamma := parameters.recollisionCap) (hrank := rank) atom
  have sourceForest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    member.2.2.2.2.2.1.1 layer
  have totalBudget := layerCut_recollisionNumber_univ_le_original_of_actualRefiningPrefix
    M N trace layer refines sourceForest
  refine ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, index_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.eq_univ_iff_forall.mpr
    intro atom
    apply Finset.mem_biUnion.mpr
    refine ⟨index atom, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    apply Finset.mem_range.mpr
    have bound := index_le atom
    omega
  · intro k k' distinct
    apply Finset.disjoint_left.mpr
    intro atom first second
    exact distinct ((Finset.mem_filter.mp first).2.symm.trans
      (Finset.mem_filter.mp second).2)
  · intro k
    exact cut.data.incidence.def128_isForestIn_thinSet
      (hacyclic := cut.wellFormed.parentAcyclic)
      (gamma := parameters.recollisionCap) (hrank := rank) k
  · intro k positive
    have thinCount := cut.data.incidence.def128_bondComponentNumber_thinSet_le
      (hacyclic := cut.wellFormed.parentAcyclic)
      (gamma := parameters.recollisionCap) (hrank := rank) positive
    have integralCount :
        (cut.data.incidence.bondComponentNumber
          (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
        (cut.data.incidence.cyclicComponentNumber cut.wellFormed.bondOrientation
          Finset.univ : ℤ) := by
      exact_mod_cast thinCount
    exact integralCount.trans
      ((cut.data.incidence.proposition129_cyclicComponentNumber_le_recollisionNumber
        cut.wellFormed.bondOrientation Finset.univ).trans totalBudget)
  · intro first second parent
    exact cut.data.incidence.def128_not_thinIndex_lt_of_parent
      (hacyclic := cut.wellFormed.parentAcyclic)
      (gamma := parameters.recollisionCap) (hrank := rank)
      (Finset.mem_univ first) (Finset.mem_univ second) parent
  · intro atom
    have zero : index atom = 0 ↔
        ¬ cut.data.incidence.IsCyclic cut.wellFormed.bondOrientation
          (cut.data.incidence.def128CompOf Finset.univ atom) := by
      simpa only [RawIncidence.def128ThinSet, Finset.mem_filter,
        Finset.mem_univ, true_and] using
        (cut.data.incidence.def128_mem_thinSet_zero
          (hacyclic := cut.wellFormed.parentAcyclic)
          (gamma := parameters.recollisionCap) (hrank := rank) atom)
    rw [cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms atom] at zero
    have criterion := layerCut_component_isCyclic_iff_positive_exactCluster
      N finalLayer targetForest
      ((layerCutDefinition57ComponentEquiv N finalLayer).symm
        (cut.data.incidence.moleculeComponentOfAtom
          cut.wellFormed.atomsHaveTwoBottomPorts atom))
    rw [Equiv.apply_symm_apply] at criterion
    exact zero.trans (not_congr criterion)

end

end Boltzmann.HardSphere
