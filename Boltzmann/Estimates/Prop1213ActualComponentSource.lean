module

public import Boltzmann.Estimates.Prop1213ActualIntrinsicThinSource
public import Boltzmann.Estimates.Prop1213ActualZeroFiber
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# One actual selected source supplies the raw thin component estimates

Retain one actual N and one global index with both current and original
budgets. Selected zero fibers use their actual cluster criterion;
unchosen positive fibers are empty. This gives all current positive-fiber
component bounds and zero-fiber closure without asserting forests on
unchosen physical layers or assuming complete Refinement.WellFormed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

/-- The same actual selected thin source supplies zero-fiber closure and
component injection on its already constructed target, with all prior laws retained. -/
theorem q1213_exists_actual_selected_component_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (chosen : Finset (AtomLayer M.data.layers.bounds)) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (∑ layer ∈ chosen, M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ∧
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
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          view.survivors = Finset.univ ∧
          (view.atomsThinIcc lower upper)ᶜ = view.atomsThinIoi upper ∪ view.atomsThinIio lower ∧
          view.atomsThinIoi upper ⊆ (view.atomsThinIcc lower upper)ᶜ ∧
          (view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper = view.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (view.atomsThinIcc lower upper)ᶜ
            (view.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)
            ((view.atomsThinIcc lower upper)ᶜ \ view.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ view.atomsThinIcc lower upper, ∀ b ∈ view.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ view.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (view.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) := by
  classical
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion, current⟩ :=
    q1213_exists_actual_selected_intrinsic_thin_source M member full chosen
  refine ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, parentOrder, unchosen, forests, components, criterion, ?_, ?_, ?_, current, ?_⟩
  · intro lower upper loHi
    obtain ⟨survivors, complement, inside, remainder⟩ :=
      RawIncidence.q1215_actual_thin_band_partition N.data.incidence
        (actualGlobalThinRefinement N.data N.wellFormed indices) empty lower upper loHi
    obtain ⟨noTop, noBottom⟩ := RawIncidence.q1215_actual_thin_band_no_fixed_sides
      N.data.incidence (actualGlobalThinRefinement N.data N.wellFormed indices)
      N.wellFormed.linePathWellFormed targetFull empty parentOrder lower upper loHi
    exact ⟨survivors, complement, inside, remainder, noTop, noBottom⟩
  · intro lower upper
    exact RawIncidence.q1215_actual_thin_band_parent_convex N.data.incidence
      (actualGlobalThinRefinement N.data N.wellFormed indices) empty parentOrder lower upper
  · intro layer
    let target := AtomLayer.cast trace.bounds_eq layer
    by_cases selected : layer ∈ chosen
    · let P := fun component : (N.data.layerCutMoleculeData N.wellFormed target).incidence.MoleculeComponent =>
        ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent target
            ((layerCutDefinition57ComponentEquiv N target).symm component),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed target cluster
      exact ⟨q1213_actual_zero_fiber_closed N.data N.wellFormed indices target P (criterion layer selected),
        q1213_actual_zero_fiber_component_bound N.data N.wellFormed indices target P (criterion layer selected)⟩
    · have whole := (unchosen layer selected).2.1
      rw [whole]
      exact ⟨fun _ _ _ within _ => within, Nat.le_refl _⟩
  · intro layer k positive
    let original := AtomLayer.cast trace.bounds_eq.symm layer
    have same : AtomLayer.cast trace.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    by_cases selected : original ∈ chosen
    · have bound := current original selected k positive
      rw [same] at bound
      have natBound := Int.toNat_le_toNat bound
      simpa only [RawIncidence.layerSelectionLayerRecollisions, Int.toNat_natCast] using natBound
    · have absent := (unchosen original selected).2.2 k positive
      rw [same] at absent
      rw [absent, N.data.incidence.b1213BondComponentNumber_empty]
      exact Nat.zero_le _

end Boltzmann.HardSphere
