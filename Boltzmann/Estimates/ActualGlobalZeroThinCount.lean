module

public import Boltzmann.Estimates.ActualZeroThinCount
public import Boltzmann.Estimates.ActualGlobalThinAssembly
public import Boltzmann.Estimates.ActualCompletedZeroPreservation

/-!
# Original zero-thin counts on the SAME actual globally refined molecule

Proposition 12.9(4), and the arbitrary set of refined layers in proof Part 3.
Consume the actual global thin producer ONCE and retain every earlier
conclusion on its SAME target, prefix and chosen local-index family.
For each original queried layer, the completed-prefix zero-component law
discharges the existing atom-component count proof's forward-fiber premise.
Exact selected raw/cut fiber equality gives the count on this SAME global
view. No second target/index, aggregate-rho substitute, assumed preservation
record, or atom representing an empty particle line is introduced.

This source requires the narrowly proposed ActualZeroThinCount refactor
in C2660ActualZeroThinCount.proposed.lean.txt. The old API is retained there;
the original injection proof is not copied into a competing module here.
Original zero-root incidence and the remaining P12.9 claims are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

noncomputable section

/-- The SAME global refinement produced from the original full regular
source additionally has at most the ORIGINAL queried physical layer's
atom-bond component count in its zero thin fiber. All previous global
forest, positive-count, partition, parent-order, zero-criterion, label,
fullness and total-deletion conclusions are retained unchanged. -/
theorem exists_actualGlobalThinRefinement_zeroCount_of_exactF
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
            M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer)) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion⟩ :=
    exists_actualGlobalThinRefinement_of_exactF M member full
  refine ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion, ?_⟩
  intro layer
  rw [actualGlobalThinRefinement_atomsAtThin_eq N.data N.wellFormed indices
      ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩,
    layerCutThinFiber_bondComponentNumber_eq]
  apply actual_zeroThin_bondComponentNumber_le_original_of_zeroFiber M N trace layer
    ?_ (indices (AtomLayer.cast trace.bounds_eq layer))
    (zeroCriterion (AtomLayer.cast trace.bounds_eq layer))
  intro a targetZero b connected
  exact ((trace.exactLayer_zero_component_preserved_of_completed
    (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList completed
    layer a targetZero).2 b).mp connected

end

end Boltzmann.HardSphere
