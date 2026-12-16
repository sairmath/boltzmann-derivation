module

public import Boltzmann.Estimates.ActualClusterFeedbackEnergySum
public import Boltzmann.Molecule.ActualLayerCycleReflection
public import Boltzmann.Molecule.ActualFeedbackClusterAlignment
public import Boltzmann.Molecule.ActualSplitDeletionForest

/-!
# Actual single-layer feedback forest and original bond-energy budget

Locked arXiv:2408.07818v3, printed93, Proposition9.8 proof part3.
The exact layer-cluster feedback construction, its original-cycle
reflection, and the actual split-line deletion output now compose.
The removal set consists only of original C-atoms and is chosen before
the dimension or velocity map. Every original O-atom remains selected.

The auxiliary cluster graph is assumed to be a forest exactly as in the
paper's Definition3.20 hypothesis. The output's well-formedness and
NoBondCycle are DERIVED, not assumed. The output is the existing actual
toyCutOutput on the complementary atom set; its split particle lines and
original isolated empty ends are retained by that construction.

The same removal set has the literal per-RawDeletedCluster budget required
by the original incident-bond estimate. Thus, for every velocity map obeying
local squared-energy equality and O-serial copying, the union of original
feedback bonds has fourth-third energy at most 8*rho times the original
incident-bottom-end fourth-third energy. No momentum or contact-state
assumption substitutes for these paper hypotheses.

This is the constructive forest-deletion and feedback-energy part of the
single-layer argument, not the clock/velocity-product assembly or full
Proposition9.8. The total deleted count is bounded by the exact sum of
original layer-cluster recollision numbers. No layer aggregation, source
identity, or physical Delta conclusion is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleLayerFeedbackForest

open Classical
open scoped BigOperators

noncomputable section

/-- Choose one original C-only feedback set, uniformly before all velocity
parameters. Its complementary ACTUAL split output is a well-formed forest,
and its original feedback bonds obey the paper's cluster-summed energy bound. -/
theorem exists_C_only_feedback_forest_and_fourThird_bound
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest hdata layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber hdata layer cluster ≤ (rho : ℤ)) :
    ∃ removed : Finset data.incidence.Atom,
      (∀ atom ∈ removed, data.incidence.atomKind atom = .C) ∧
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber hdata layer cluster) ∧
      (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        atom ∈ Finset.univ \ removed) ∧
      (∀ cluster : data.incidence.DeletedCluster,
        (removed.filter (fun atom => data.incidence.deletedClusterOfEdge
          ((presentations atom).bottomEdgeAtSlot 0) = cluster)).card ≤ rho) ∧
      (data.toyCutOutput hdata (Finset.univ \ removed) true).WellFormed ∧
      (data.toyCutOutput hdata (Finset.univ \ removed) true).incidence.NoBondCycle ∧
      ∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d),
        (∀ atom : data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∑ edge ∈ ActualClusterFeedbackEnergySum.feedbackBonds data.incidence removed,
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
          (8 * (rho : ℝ)) * ∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
            ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
              ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  classical
  obtain ⟨removed, cOnly, totalCount, budget, clusterForests⟩ :=
    ActualFeedbackClusterAlignment.exists_C_only_feedback_with_raw_cluster_budget
      data hdata layer singleLayer presentations rho rankBound
  let kept : AtomSubmolecule data := Finset.univ \ removed
  have noCycle : ∀ cycle : data.ExactLayerBondCycle layer,
      ¬ cycle.atomSet data ⊆ kept := by
    intro cycle inside
    obtain ⟨atom, onCycle, deleted⟩ :=
      ActualLayerCycleReflection.exactLayerBondCycle_meets_removed
        data hdata layer auxiliaryForest removed clusterForests cycle
    exact (Finset.mem_sdiff.mp (inside onCycle)).2 deleted
  have forest := ActualSplitDeletionForest.wellFormed_and_noBondCycle
    data hdata layer kept (fun atom _ => singleLayer atom) noCycle
  refine ⟨removed, cOnly, totalCount, ?_, budget, forest.1, forest.2, ?_⟩
  · intro atom kind
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro deleted
    have impossible := kind.symm.trans (cOnly atom deleted)
    cases impossible
  · intro d velocity localEnergy oSerial
    exact ActualClusterFeedbackEnergySum.feedback_fourThird_le_cluster_budget
      data.incidence hdata.linePathWellFormed hdata.parentAcyclic presentations
      velocity localEnergy oSerial removed cOnly rho budget

end

end Boltzmann.Molecule.ActualSingleLayerFeedbackForest
