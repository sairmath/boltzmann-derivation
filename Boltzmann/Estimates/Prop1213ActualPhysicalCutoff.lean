module

public import Boltzmann.Estimates.Prop1213ActualCrossingSelector

/-!
# Fix the original physical refinement cutoff before deleting O atoms

Definition 12.12(1) depends only on original physical crossing counts and
rho, which are unchanged by the actual prefix. Its maximal threshold layer
and adjacent physical layer can therefore be chosen on the original M.
Every selector on the later actual refinement has these SAME physical layers.
This permits the original algorithm to refine precisely through that cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Construct the original physical cutoff before any thin refinement or
O deletion, by the printed maximal crossing threshold and its next layer. -/
theorem q1213_original_physical_cutoff_exists
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (positive : 0 < layerSelectionRho M.data.layers M.wellFormed.bondOrientation)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen)
    (top : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ M.data.layers.bounds.ellHi) :
    ∃ below one : AtomLayer M.data.layers.bounds,
      below.val + 1 = one.val ∧
      K.cSeven⁻¹ ^ below.val * (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount M.data.layers below : ℝ) ∧
      ∀ layer : AtomLayer M.data.layers.bounds, one.val ≤ layer.val →
        (layerSelectionCrossingCount M.data.layers layer : ℝ) <
          K.cSeven⁻¹ ^ layer.val * (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) := by
  obtain ⟨below, crossing, later⟩ := definition1212_exists_layerBelow M.data.layers
    M.wellFormed.bondOrientation K (q1213_actual_crossing_threshold_nonempty M M member
      (.done M.data M.wellFormed) K reduction seven ten)
  have beforeTop := definition1212_layerBelow_lt_top M.data.layers M.wellFormed.bondOrientation
    K reduction positive top crossing
  obtain ⟨one, adjacent⟩ := definition1212_exists_layerOne below beforeTop
  exact ⟨below, one, adjacent, crossing, fun layer bound => later layer (by omega)⟩

/-- Every selector on the actual target retains the physical cutoff chosen
on original M; no particular thin indices, chosen set or target selector
alignment is assumed. -/
theorem q1213_actual_prefix_physical_cutoff
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (below one : AtomLayer M.data.layers.bounds) (adjacent : below.val + 1 = one.val)
    (crossing : K.cSeven⁻¹ ^ below.val *
      (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount M.data.layers below : ℝ))
    (later : ∀ layer : AtomLayer M.data.layers.bounds, one.val ≤ layer.val →
      (layerSelectionCrossingCount M.data.layers layer : ℝ) <
        K.cSeven⁻¹ ^ layer.val * (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ))
    {R : N.data.layers.Refinement} {gamma : ℕ}
    (sel : Definition1212Upper N.data.layers N.wellFormed.bondOrientation R gamma K) :
    sel.layerBelow = AtomLayer.cast trace.bounds_eq below ∧
      sel.layerOne = AtomLayer.cast trace.bounds_eq one := by
  have rho := q1213_actual_prefix_rho_eq M N trace (fun layer => member.2.2.2.2.2.1.1 layer)
  have currentCrossing : K.cSeven⁻¹ ^ (AtomLayer.cast trace.bounds_eq below).val *
      (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers (AtomLayer.cast trace.bounds_eq below) : ℝ) := by
    rw [q1213_actual_prefix_crossing_count trace below, rho]
    simpa only [AtomLayer.val_cast] using crossing
  let originalAfter := AtomLayer.cast trace.bounds_eq.symm sel.layerBelow
  have back : AtomLayer.cast trace.bounds_eq originalAfter = sel.layerBelow := by
    apply Subtype.ext
    simp only [originalAfter, AtomLayer.val_cast]
  have currentCount := q1213_actual_prefix_crossing_count trace originalAfter
  rw [back] at currentCount
  have reflectedCrossing : K.cSeven⁻¹ ^ originalAfter.val *
      (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount M.data.layers originalAfter : ℝ) := by
    rw [← currentCount, ← rho]
    simpa only [originalAfter, AtomLayer.val_cast] using sel.crossing_ge
  have equal : sel.layerBelow.val = below.val := by
    have currentAdjacent := sel.layerBelow_succ
    rcases lt_trichotomy sel.layerBelow.val below.val with lower | same | higher
    · have strict := sel.crossing_lt (AtomLayer.cast trace.bounds_eq below) (by
        simp only [AtomLayer.val_cast]
        omega)
      exact (not_lt_of_ge currentCrossing strict).elim
    · exact same
    · have strict := later originalAfter (by
        simp only [originalAfter, AtomLayer.val_cast]
        omega)
      exact (not_lt_of_ge reflectedCrossing strict).elim
  refine ⟨Subtype.ext (by simpa only [AtomLayer.val_cast] using equal), ?_⟩
  apply Subtype.ext
  have currentAdjacent := sel.layerBelow_succ
  simp only [AtomLayer.val_cast]
  omega

end Boltzmann.HardSphere
