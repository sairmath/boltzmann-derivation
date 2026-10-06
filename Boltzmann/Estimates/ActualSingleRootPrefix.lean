module

public import Boltzmann.Molecule.ActualSingleRootDeletion
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Molecule.Section10.ExactConnectionAlternative

/-!
# Original single-root exceptions through the SAME actual deletion prefix

Proposition 12.9(8), proof Part 3, printed138--139. Sum the proved actual
one-step two-component bound along the original surgery sequence. Original
Section10(9) makes the source single set empty. Pull the target exceptions
back through the SAME line equivalence, retaining every original crossing
root and the SAME original closed physical prefix at the queried boundary.
The refined-layer endpoint uses the original integer recollision budget.

This is the arbitrary-prefix exception bound and its single-refined-layer
application. A multi-layer sum of original budgets and the literal thin
lexicographic-domain correspondence remain separate; no single-layer rho
is silently substituted for the paper's total R.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

private theorem c2636_cast_step {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (upper : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq upper) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq upper := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

/-- Every actual surgery adds at most two single crossing roots. The bound
is accumulated on the SAME literal prefix, without refinement, fullness,
source membership or a supplied add-back inequality. -/
theorem closedPrefix_singleLines_card_le_add_stepCount
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ upper : AtomLayer source.layers.bounds,
      (target.tr129SingleLines trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq upper)
        (target.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))).card ≤
      (source.tr129SingleLines trace.source_wellFormed upper
        (source.layers.regularClosedPrefixAtoms upper)).card + 2 * trace.stepCount := by
  induction trace with
  | done data wf =>
      intro upper
      simp only [stepCount, Nat.mul_zero, Nat.add_zero, AtomLayer.cast_rfl]
      exact Nat.le_refl _
  | @step source middle target first rest ih =>
      intro upper
      have later := ih (AtomLayer.cast first.bounds_eq upper)
      rw [c2636_cast_step first rest upper] at later
      have firstBound := first.closedPrefix_singleLines_card_le_add_two upper
      change (target.tr129SingleLines rest.target_wellFormed
        (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq upper)
        (target.layers.regularClosedPrefixAtoms
          (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq upper))).card ≤
        (source.tr129SingleLines first.sourceWellFormed upper
          (source.layers.regularClosedPrefixAtoms upper)).card + 2 * (rest.stepCount + 1)
      omega

private theorem c2636_crossing {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (upper : AtomLayer source.layers.bounds) (line : source.incidence.Line),
      target.layers.LineCrossesAt (trace.lineEquiv line) (AtomLayer.cast trace.bounds_eq upper) ↔
        source.layers.LineCrossesAt line upper := by
  induction trace with
  | done data wf =>
      intro upper line
      rfl
  | @step source middle target first rest ih =>
      intro upper line
      have later := ih (AtomLayer.cast first.bounds_eq upper) (first.lineEquiv line)
      rw [c2636_cast_step first rest upper] at later
      exact later.trans (first.lineCrossesAt_map_iff upper line)

end
end Boltzmann.Molecule.ODeletionPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- On an actual original regular/error source, all but at most twice the
number of actual surgeries have the original initial-link/cycle/other-root
alternative in the SAME target closed prefix. Error sources retain their
strict below-top range. The exceptions are actual ORIGINAL line identities. -/
theorem actual_prefix_singleRoot_exceptions
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (upper : AtomLayer M.data.layers.bounds)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.val < parameters.ell)) :
    ∃ exceptional : Finset M.data.incidence.Line,
      exceptional.card ≤ 2 * trace.stepCount ∧
      ∀ line : M.data.incidence.Line, M.data.layers.LineCrossesAt line upper →
        line ∉ exceptional →
        N.data.tr129ConnectedWithin N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
          (N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))
          (trace.lineEquiv line) := by
  classical
  have sourceEmpty : M.data.tr129SingleLines M.wellFormed upper
      (M.data.layers.regularClosedPrefixAtoms upper) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro line single
    obtain ⟨crossing, notConnected⟩ :=
      (M.data.tr129mem_singleLines M.wellFormed upper _ line).mp single
    have sourceCrossing := (M.data.layers.mem_linesCrossingAt upper line).mpr crossing
    have original := member.elim
      (fun regular => M.exactF_closedPrefix_connection_alternative regular upper line sourceCrossing)
      (fun error => M.exactFError_closedPrefix_connection_alternative error.1 upper error.2 line sourceCrossing)
    apply notConnected
    rcases original with ⟨other, root, different, connected⟩ | cycle | linked
    · exact Or.inr (Or.inr ⟨other, different,
        (M.data.layers.mem_linesCrossingAt upper other).mp root, connected⟩)
    · exact Or.inr (Or.inl cycle)
    · exact Or.inl linked
  let singles := N.data.tr129SingleLines N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
    (N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))
  let exceptional := singles.map trace.lineEquiv.symm.toEmbedding
  have bound : singles.card ≤ 2 * trace.stepCount := by
    have count := trace.closedPrefix_singleLines_card_le_add_stepCount upper
    rw [sourceEmpty, Finset.card_empty, Nat.zero_add] at count
    exact count
  refine ⟨exceptional, ?_, ?_⟩
  · exact (Finset.card_map _).trans_le bound
  · intro line crossing outside
    by_contra notConnected
    have targetSingle : trace.lineEquiv line ∈ singles :=
      (N.data.tr129mem_singleLines N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
        _ (trace.lineEquiv line)).mpr
        ⟨(ODeletionPrefix.c2636_crossing trace upper line).mpr crossing, notConnected⟩
    exact outside (Finset.mem_map.mpr
      ⟨trace.lineEquiv line, targetSingle, trace.lineEquiv.symm_apply_apply line⟩)

/-- For a SAME actual single-layer refining prefix the original integer rho
supplies its exception budget at every legal queried boundary. The queried
boundary need not equal the refined layer; no target-F assumption is used. -/
theorem actual_refining_singleRoot_exceptions
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (refinedLayer : AtomLayer M.data.layers.bounds)
    (refines : trace.IsExactLayerRefining refinedLayer)
    (upper : AtomLayer M.data.layers.bounds)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.val < parameters.ell)) :
    ∃ exceptional : Finset M.data.incidence.Line,
      (exceptional.card : ℤ) ≤ 2 * M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt refinedLayer) ∧
      ∀ line : M.data.incidence.Line, M.data.layers.LineCrossesAt line upper →
        line ∉ exceptional →
        N.data.tr129ConnectedWithin N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
          (N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))
          (trace.lineEquiv line) := by
  obtain ⟨exceptional, count, alternatives⟩ :=
    actual_prefix_singleRoot_exceptions M N trace upper member
  refine ⟨exceptional, ?_, alternatives⟩
  have integralCount : (exceptional.card : ℤ) ≤ 2 * (trace.stepCount : ℤ) := by
    exact_mod_cast count
  exact integralCount.trans (mul_le_mul_of_nonneg_left
    (trace.stepCount_le_original_layer_recollision refinedLayer refines) (by norm_num))

end
end Boltzmann.HardSphere
