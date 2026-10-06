module

public import Boltzmann.Estimates.ActualGlobalZeroThinRoot
public import Boltzmann.Estimates.ActualCompletedLayerExceptions

/-!
# Original per-layer line alternatives on the SAME global thin refinement

Proposition 12.9(7), printed pages 137--138, proof Part 3. The completed
nonrepeating ORIGINAL layer list supplies an exceptional set with bound
twice the ORIGINAL queried-layer rho. Original Section10 clause B gives
a crossing line or an actual original query atom on each occurring line.
Outside that set, the SAME prefix retains the atom. Its genuine physical
layer and incidence readers put the final raw atom in the SAME chosen
global thin fiber, at index zero or between one and Gamma+1.

The actual full regular constructor calls the existing root-enriched global
producer once and retains its molecule, prefix, indices and every conclusion.
The supplied-view implication also covers original error membership, but
no error-source global existence is claimed. No whole mixed prefix is
declared single-layer refining, and no total-R budget replaces per-layer rho.
P12.9(8), arbitrary unrefined-layer conventions and chapter closure remain
separate. Empty occurring lines are covered without inventing an atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-- Original per-layer two-rho line alternatives for a supplied SAME actual
completed trace and pure global thin view. The raw index bound is explicit
here and is produced internally by the actual constructor below. Neither
the exceptional set nor survival, incidence or fiber membership is assumed. -/
theorem actual_globalThinLayer_line_alternatives
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layers : List (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (nodup : layers.Nodup)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (indexBound : ∀ atom,
      (actualGlobalThinRefinement N.data N.wellFormed indices).index atom ≤
        parameters.recollisionCap + 1)
    (query : AtomLayer M.data.layers.bounds) :
    let view := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ exceptional : Finset M.data.incidence.Line,
      (exceptional.card : ℤ) ≤ 2 * M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt query) ∧
      ∀ line : M.data.ExactLayerLine query, line.val ∉ exceptional →
        line.val ∈ M.data.layers.linesCrossingAt query ∨
          ∃ k : ℕ, ∃ atom : N.data.incidence.Atom,
            atom ∈ view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq query, k⟩ ∧
            N.data.incidence.AtomOnLine atom (trace.lineEquiv line.val) ∧
            (k = 0 ∨ (1 ≤ k ∧ k ≤ parameters.recollisionCap + 1)) := by
  classical
  let view := actualGlobalThinRefinement N.data N.wellFormed indices
  obtain ⟨exceptional, exceptionBound, survives⟩ :=
    trace.exists_exceptionalLines_retainedLayerAtoms_of_completed
      layers completed nodup query
  refine ⟨exceptional, exceptionBound, ?_⟩
  intro line outside
  have clause := MoleculeData.section10_clauseB_of_exactF_or_error member query
  rcases clause.1 line.val line.property with ⟨root, _, connection⟩ | crossing
  · obtain ⟨originalAtom, _, originalMember, _, originalOn, _, _⟩ := connection
    have originalLayer : M.data.layers.atomLayer originalAtom = query :=
      (M.data.layers.mem_atomsAt query originalAtom).mp originalMember
    obtain ⟨finalAtom, read⟩ :=
      survives line.val outside originalAtom originalLayer originalOn
    let finalLayer := AtomLayer.cast trace.bounds_eq query
    have finalInLayer : N.data.layers.atomLayer finalAtom = finalLayer := by
      apply Subtype.ext
      obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
      have values := congrArg Subtype.val (layerRead finalAtom)
      simp only [AtomLayer.val_cast] at values
      rw [read, originalLayer] at values
      simpa only [finalLayer, AtomLayer.val_cast] using values
    have currentOn : N.data.incidence.AtomOnLine finalAtom
        (trace.lineEquiv line.val) := by
      apply (trace.atomOnLine_retainedAtomEmbedding_iff finalAtom line.val).mpr
      rwa [read]
    have thinMember : finalAtom ∈ view.atomsAtThin
        ⟨finalLayer, view.index finalAtom⟩ := by
      apply (view.mem_atomsAtThin _ _).mpr
      refine ⟨Finset.notMem_empty _, ?_⟩
      apply (ThinLayer.ext_iff' _ _).mpr
      exact ⟨congrArg Subtype.val finalInLayer, rfl⟩
    refine Or.inr ⟨view.index finalAtom, finalAtom, thinMember, currentOn, ?_⟩
    by_cases zero : view.index finalAtom = 0
    · exact Or.inl zero
    · exact Or.inr ⟨by omega, indexBound finalAtom⟩
  · exact Or.inl crossing

/-- The original full regular source produces one SAME global refinement
with every earlier forest, count, order and actual zero-root conclusion,
and now original per-layer two-rho line alternatives in its literal raw
thin fibers. No additional premise is imposed on the original source. -/
theorem exists_actualGlobalThinRefinement_lineAlternatives_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList ∧
      N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤ (∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer)) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
        let view := actualGlobalThinRefinement N.data N.wellFormed indices
        view.deleted = ∅ ∧
        (∀ atom, view.index atom ≤ parameters.recollisionCap + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.recollisionCap + 2)).biUnion
            (fun k => view.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (view.atomsAtThin zeta) (view.atomsAtThin xi)) ∧
        (∀ zeta : ThinLayer N.data.layers.bounds,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation (view.atomsAtThin zeta)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ query : AtomLayer N.data.layers.bounds,
          ∀ atom : (N.layerCut query).data.incidence.Atom, indices query atom = 0 ↔
            ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent query
                ((layerCutDefinition57ComponentEquiv N query).symm
                  ((N.layerCut query).data.incidence.moleculeComponentOfAtom
                    (N.layerCut query).wellFormed.atomsHaveTwoBottomPorts atom)),
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed query cluster) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.bondComponentNumber
              (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          ∀ component : N.data.incidence.BondComponent
              (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩),
            ∃ root : M.data.ExactLayerLine layer,
              root.val ∈ M.data.layers.linesCrossingAt layer ∧
              ∃ atom : N.data.incidence.AtomIn
                  (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩),
                N.data.incidence.atomBondComponent
                    (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) atom = component ∧
                N.data.incidence.AtomOnLine atom.val (trace.lineEquiv root.val)) ∧
        (∀ query : AtomLayer M.data.layers.bounds,
          ∃ exceptional : Finset M.data.incidence.Line,
            (exceptional.card : ℤ) ≤ 2 * M.data.incidence.recollisionNumber
              M.wellFormed.bondOrientation (M.data.layers.atomsAt query) ∧
            ∀ line : M.data.ExactLayerLine query, line.val ∉ exceptional →
              line.val ∈ M.data.layers.linesCrossingAt query ∨
                ∃ k : ℕ, ∃ atom : N.data.incidence.Atom,
                  atom ∈ view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq query, k⟩ ∧
                  N.data.incidence.AtomOnLine atom (trace.lineEquiv line.val) ∧
                  (k = 0 ∨ (1 ≤ k ∧ k ≤ parameters.recollisionCap + 1))) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion,
    zeroCount, roots⟩ :=
    exists_actualGlobalThinRefinement_zeroCount_root_of_exactF M member full
  refine ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion,
    zeroCount, roots, ?_⟩
  intro query
  exact actual_globalThinLayer_line_alternatives M N trace (Or.inl member)
    (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList
    completed (Finset.nodup_toList _) indices indexBound query

end

end Boltzmann.HardSphere
