module

public import Boltzmann.Estimates.ActualZeroThinRoot
public import Boltzmann.Estimates.ActualExceptionalLineSurvival

/-!
# Actual single-layer line alternatives with the original exception bound

Proposition 12.9(7), printed137--138 of arXiv:2408.07818v3, proof Part 3.
The original Section10 clause B supplies a crossing line or an actual
original layer atom incident to the queried line. Outside the finite
exceptional set from the SAME actual deletion prefix, that atom survives.
Actual layer/incidence readers and the literal cut naming put it in the
SAME returned thin assignment, at index zero or a positive bounded index.
The exception count is twice the ORIGINAL selected-layer integer rho.

This is the single-refined-layer application. No multiple-layer total is
substituted for its original per-layer budget. The distinct single-root
connection/cycle count in P12.9(8) is not implied or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Outside at most twice the ORIGINAL layer rho many original lines,
every occurring line is an original crossing root or really meets the
SAME actual cut's zero/positive thin layer. Both the exception set and
surviving incident atoms are produced; neither is a new premise. -/
theorem actual_thinLayer_line_alternatives
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (refines : trace.IsExactLayerRefining layer)
    (index : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom → ℕ)
    (indexBound : ∀ atom, index atom ≤ parameters.recollisionCap + 1) :
    ∃ exceptional : Finset M.data.incidence.Line,
      (exceptional.card : ℤ) ≤ 2 * M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      ∀ line : M.data.ExactLayerLine layer, line.val ∉ exceptional →
        line.val ∈ M.data.layers.linesCrossingAt layer ∨
          ∃ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.AtomOnLine atom
              (N.data.layerCutLineEquivIdentity (AtomLayer.cast trace.bounds_eq layer)
                (trace.exactLayerLineEquiv layer line)) ∧
            (index atom = 0 ∨ (1 ≤ index atom ∧ index atom ≤ parameters.recollisionCap + 1)) := by
  classical
  obtain ⟨exceptional, exceptionBound, survives⟩ := trace.exists_exceptionalLines_retainedAtoms
  refine ⟨exceptional, ?_, ?_⟩
  · have integralBound : (exceptional.card : ℤ) ≤ 2 * (trace.stepCount : ℤ) := by
      exact_mod_cast exceptionBound
    exact integralBound.trans (mul_le_mul_of_nonneg_left
      (trace.stepCount_le_original_layer_recollision layer refines) (by norm_num))
  · intro line outside
    have clause := MoleculeData.section10_clauseB_of_exactF_or_error member layer
    rcases clause.1 line.val line.property with ⟨root, _, connection⟩ | crossing
    · obtain ⟨originalAtom, _, originalMember, _, originalOn, _, _⟩ := connection
      obtain ⟨finalAtom, read⟩ := survives line.val outside originalAtom originalOn
      let finalLayer := AtomLayer.cast trace.bounds_eq layer
      have originalLayer : M.data.layers.atomLayer originalAtom = layer :=
        (M.data.layers.mem_atomsAt layer originalAtom).mp originalMember
      have finalInLayer : N.data.layers.atomLayer finalAtom = finalLayer := by
        apply Subtype.ext
        obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
        have values := congrArg Subtype.val (layerRead finalAtom)
        simp only [AtomLayer.val_cast] at values
        rw [read, originalLayer] at values
        simpa only [finalLayer, AtomLayer.val_cast] using values
      let selected : N.data.incidence.AtomIn (N.data.layers.atomsAt finalLayer) :=
        ⟨finalAtom, (N.data.layers.mem_atomsAt finalLayer finalAtom).mpr finalInLayer⟩
      let named := N.data.layerCutAtomEquivIdentity finalLayer selected
      have currentOn : N.data.incidence.AtomOnLine selected.val
          (trace.exactLayerLineEquiv layer line).val := by
        rw [trace.exactLayerLineEquiv_val]
        apply (trace.atomOnLine_retainedAtomEmbedding_iff finalAtom line.val).mpr
        rwa [read]
      refine Or.inr ⟨named, ?_, ?_⟩
      · change (N.data.layerCutRawIncidence N.wellFormed finalLayer
            (N.data.layerCutInitialLinkCount finalLayer)).AtomOnLine
          (N.data.layerCutAtomEquivIdentity finalLayer selected)
          (N.data.layerCutLineEquivIdentity finalLayer (trace.exactLayerLineEquiv layer line))
        exact (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed finalLayer
          (N.data.layerCutInitialLinkCount finalLayer) selected
          (trace.exactLayerLineEquiv layer line)).mpr currentOn
      · by_cases zero : index named = 0
        · exact Or.inl zero
        · exact Or.inr ⟨by omega, indexBound named⟩
    · exact Or.inl crossing

/-- The original full regular source supplies one SAME actual thin
assignment with every earlier conclusion, class-exact root incidence,
and the original per-layer two-rho line-exception alternatives. -/
theorem exists_actualRegularThinLayerAssignment_lineAlternatives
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
              finalLayer cluster) ∧
        (cut.data.incidence.bondComponentNumber (Finset.univ.filter fun atom => index atom = 0) ≤
          M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer)) ∧
        (∀ component : cut.data.incidence.BondComponent (Finset.univ.filter fun atom => index atom = 0),
          ∃ root : M.data.ExactLayerLine layer, root.val ∈ M.data.layers.linesCrossingAt layer ∧
            ∃ atom : cut.data.incidence.AtomIn (Finset.univ.filter fun atom => index atom = 0),
              cut.data.incidence.atomBondComponent (Finset.univ.filter fun atom => index atom = 0)
                  atom = component ∧
              cut.data.incidence.AtomOnLine atom.val
                (N.data.layerCutLineEquivIdentity finalLayer (trace.exactLayerLineEquiv layer root))) ∧
        ∃ exceptional : Finset M.data.incidence.Line,
          (exceptional.card : ℤ) ≤ 2 * M.data.incidence.recollisionNumber
            M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
          ∀ line : M.data.ExactLayerLine layer, line.val ∉ exceptional →
            line.val ∈ M.data.layers.linesCrossingAt layer ∨
              ∃ atom : cut.data.incidence.Atom,
                cut.data.incidence.AtomOnLine atom
                  (N.data.layerCutLineEquivIdentity finalLayer (trace.exactLayerLineEquiv layer line)) ∧
                (index atom = 0 ∨
                  (1 ≤ index atom ∧ index atom ≤ parameters.recollisionCap + 1)) := by
  obtain ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order,
    zeroCriterion, zeroCount, roots⟩ :=
    exists_actualRegularThinLayerAssignment_zeroCount_root M member full layer
  exact ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order,
    zeroCriterion, zeroCount, roots,
    actual_thinLayer_line_alternatives M N trace (Or.inl member) layer refines index indexBound⟩

end

end Boltzmann.HardSphere
