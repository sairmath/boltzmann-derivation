module

public import Boltzmann.Estimates.ActualFiniteLayerRefinement
public import Boltzmann.Estimates.ActualThinPrefixSingleRoot

/-!
# The original total R for actual finite refinement and single-root exceptions

Proposition 12.9(8), complete proof Part 3, printed138--139. The finite
completed-block constructor produces one actual target and deletion prefix.
Its ORIGINAL integer list budget is bounded by the paper's ORIGINAL total R,
using nonnegativity and the exact natural readback of each original rho.

For the actual full regular/error source, construct the required forests
from original Clause C and retain original labels. The SAME target/trace
then serves every strict-below-top query, with an original-line exception
set of size at most 2R BEFORE every choice of target thin indices.

This is the actual ordered deletion-phase consumer, not a construction of
simultaneously valid thin indices or a claim that all P12.9 clauses close.
Original fullness remains explicit; no target-F or total-budget premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private theorem c2646_original_list_sum_le_total
    (data : MoleculeData) (wf : data.WellFormed)
    (layers : List (AtomLayer data.layers.bounds)) (nodup : layers.Nodup) :
    (layers.map fun layer => data.incidence.recollisionNumber wf.bondOrientation
        (data.layers.atomsAt layer)).sum ≤
      (data.incidence.tr129totalRho wf.bondOrientation data.layers : ℤ) := by
  classical
  have total : (data.incidence.tr129totalRho wf.bondOrientation data.layers : ℤ) =
      ∑ layer : AtomLayer data.layers.bounds,
        data.incidence.recollisionNumber wf.bondOrientation (data.layers.atomsAt layer) := by
    unfold RawIncidence.tr129totalRho
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact data.incidence.tr129layerRho_cast wf.bondOrientation data.layers layer
  rw [total, ← List.sum_toFinset _ nodup]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun layer _ _ =>
    data.incidence.recollisionNumber_nonneg wf.bondOrientation (data.layers.atomsAt layer)

/-- Construct completed actual blocks and derive the printed original
total R budget. No desired prefix, terminal result, global budget or
intermediate forest is supplied; the natural readback discards nothing. -/
theorem exists_actualFiniteLayerRefinement_totalRho
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layers : List (AtomLayer data.layers.bounds)) (nodup : layers.Nodup)
    (forests : ∀ layer ∈ layers, data.ExactLayerClusterGraphIsForest wf layer) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      trace.IsCompletedOriginalLayerRefinement rfl layers ∧ target.IsFull ∧
      trace.stepCount ≤ data.incidence.tr129totalRho wf.bondOrientation data.layers := by
  obtain ⟨target, trace, completed, targetFull, count⟩ :=
    data.exists_actualFiniteLayerRefinement_bounded wf full layers nodup forests
  have integral : (trace.stepCount : ℤ) ≤
      (data.incidence.tr129totalRho wf.bondOrientation data.layers : ℤ) :=
    count.trans (c2646_original_list_sum_le_total data wf layers nodup)
  refine ⟨target, trace, completed, targetFull, ?_⟩
  exact_mod_cast integral

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Original-source clause-(8) consumer for genuine completed deletion
blocks in any nonrepeating original layer list. One constructed target and
trace works for every below-top query. The SAME exception set for each
query works for every target index, with the paper's original 2R bound.
Thin-index quality and final simultaneous block terminality are not asserted. -/
theorem exists_actualFiniteRefinement_thinSingleRoot_of_exactF_or_error
    {parameters : MoleculeData.Definition320Parameters}
    (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (full : M.data.IsFull)
    (layers : List (AtomLayer M.data.layers.bounds)) (nodup : layers.Nodup) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl layers ∧ N.data.IsFull ∧
      trace.stepCount ≤ M.data.incidence.tr129totalRho M.wellFormed.bondOrientation
        M.data.layers ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∀ upper : AtomLayer M.data.layers.bounds, upper.val < parameters.ell →
        ∃ next : AtomLayer N.data.layers.bounds, next.val = upper.val + 1 ∧
          ∃ exceptional : Finset M.data.incidence.Line,
            exceptional.card ≤ 2 * M.data.incidence.tr129totalRho
              M.wellFormed.bondOrientation M.data.layers ∧
            ∀ index : N.data.incidence.Atom → ℕ,
              let view : N.data.layers.Refinement := { deleted := ∅, index := index }
              view.atomsThinIio ⟨next, 0⟩ =
                  N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper) ∧
                ∀ line : M.data.incidence.Line, M.data.layers.LineCrossesAt line upper →
                  line ∉ exceptional →
                  N.data.tr129ConnectedWithin N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
                    (view.atomsThinIio ⟨next, 0⟩) (trace.lineEquiv line) := by
  classical
  have forests : ∀ layer ∈ layers,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer := by
    intro layer _
    rcases member with regular | error
    · exact regular.2.2.2.2.2.1.1 layer
    · exact error.2.2.2.2.2.2.1.1 layer
  obtain ⟨target, trace, completed, targetFull, count⟩ :=
    M.data.exists_actualFiniteLayerRefinement_totalRho M.wellFormed full layers nodup forests
  let N : LabeledMolecule :=
    { data := target
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
  refine ⟨N, trace, completed, targetFull, count, ?_, ?_⟩
  · intro line
    change M.labels (trace.lineEquiv.symm (trace.lineEquiv line)) = M.labels line
    rw [Equiv.symm_apply_apply]
  · intro upper below
    obtain ⟨next, value, exceptional, bound, alternatives⟩ :=
      actual_prefix_thinSingleRoot_exceptions M N trace upper below member
    exact ⟨next, value, exceptional,
      bound.trans (Nat.mul_le_mul_left 2 count), alternatives⟩

end
end Boltzmann.HardSphere
