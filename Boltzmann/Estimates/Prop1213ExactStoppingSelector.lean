module

public import Boltzmann.Estimates.Prop1213ActualSelectorExistence

/-!
# Preserve the exact original stopping reason in the lower selector

Apply the two printed stopping tests. In the remaining case the finite
maximal threshold construction supplies the same original zetaD and both
(12.25) inequalities. No lower selector or stopping outcome is assumed. In particular, absence
is equivalent to one of the two printed tests, rather than merely following
from them. This extra output is needed by the absent-lower proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Extend the given upper selection by the exact original two stopping
rules and finite lower-threshold maximization, recording the exact
reason for the absent case. The upper selection is literally unchanged. -/
theorem q1213_definition1212_with_exact_stopping
    {M : RawIncidence} {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {R : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (upper : Definition1212Upper data hbond R gamma K) :
    ∃ sel : Definition1212 data hbond R gamma K, sel.upper = upper ∧
      (sel.zetaD = none ↔ upper.layerBelow = data.bounds.bottom ∨
        (upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
          K.cFive⁻¹ * (upper.rhoSecond : ℝ)) := by
  by_cases bottom : upper.layerBelow = data.bounds.bottom
  · refine ⟨{
      upper := upper
      zetaD := none
      zetaD_eq_none_of_bottom := fun _ => rfl
      zetaD_eq_none_of_small := fun _ => rfl
      zetaD_index_lt := ?_
      zetaD_le := ?_
      v_ge := ?_
      v_lt := ?_ }, rfl, ?_⟩
    · intro z impossible; cases impossible
    · intro z impossible; cases impossible
    · intro z impossible; cases impossible
    · intro z impossible; cases impossible
    · exact ⟨fun _ => Or.inl bottom, fun _ => rfl⟩
  · by_cases small : (upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
        K.cFive⁻¹ * (upper.rhoSecond : ℝ)
    · refine ⟨{
        upper := upper
        zetaD := none
        zetaD_eq_none_of_bottom := fun _ => rfl
        zetaD_eq_none_of_small := fun _ => rfl
        zetaD_index_lt := ?_
        zetaD_le := ?_
        v_ge := ?_
        v_lt := ?_ }, rfl, ?_⟩
      · intro z impossible; cases impossible
      · intro z impossible; cases impossible
      · intro z impossible; cases impossible
      · intro z impossible; cases impossible
      · exact ⟨fun _ => Or.inr small, fun _ => rfl⟩
    · obtain ⟨z, index, below, threshold, later⟩ := definition1212_exists_zetaD upper (lt_of_not_ge small)
      refine ⟨{
        upper := upper
        zetaD := some z
        zetaD_eq_none_of_bottom := fun impossible => False.elim (bottom impossible)
        zetaD_eq_none_of_small := fun impossible => False.elim (small impossible)
        zetaD_index_lt := ?_
        zetaD_le := ?_
        v_ge := ?_
        v_lt := ?_ }, rfl, ?_⟩
      · intro xi same
        cases Option.some.inj same
        exact index
      · intro xi same
        cases Option.some.inj same
        exact below
      · intro xi same
        cases Option.some.inj same
        exact threshold
      · intro xi same
        cases Option.some.inj same
        exact later
      · constructor
        · intro impossible; cases impossible
        · rintro (impossible | impossible)
          · exact False.elim (bottom impossible)
          · exact False.elim (small impossible)

/-- The actual original refinement produces a selector retaining the exact
stopping test, so the absent branch needs no external stopping premise. -/
theorem q1213_actual_selected_exact_stopping_exists
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (positive : 0 < layerSelectionRho M.data.layers M.wellFormed.bondOrientation)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen)
    (top : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ N.data.layers.bounds.ellHi)
    (thin : ∀ layer : AtomLayer N.data.layers.bounds,
      K.cSeven⁻¹ + K.cTen⁻¹ * K.cSeven ^ layer.val ≤
        K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K,
      sel.zetaD = none ↔ sel.upper.layerBelow = N.data.layers.bounds.bottom ∨
        (sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
          K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ) := by
  obtain ⟨old⟩ := q1213_actual_selected_definition1212_exists M N member trace chosen budget
    R empty cap K reduction positive seven ten top thin
  obtain ⟨sel, same, stopping⟩ := q1213_definition1212_with_exact_stopping old.upper
  exact ⟨sel, by simpa only [same] using stopping⟩

end Boltzmann.HardSphere
