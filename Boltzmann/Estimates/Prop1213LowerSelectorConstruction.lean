module

public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# Construct the original optional lower selector from its upper selection

Apply the two printed stopping tests. In the remaining case the finite
maximal threshold construction supplies the same original zetaD and both
(12.25) inequalities. No lower selector or stopping outcome is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Extend the given upper selection by the exact original two stopping
rules and finite lower-threshold maximization, allowing the absent case. -/
theorem q1213_definition1212_of_upper
    {M : RawIncidence} {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {R : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (upper : Definition1212Upper data hbond R gamma K) :
    ∃ sel : Definition1212 data hbond R gamma K, sel.upper = upper := by
  by_cases bottom : upper.layerBelow = data.bounds.bottom
  · refine ⟨{
      upper := upper
      zetaD := none
      zetaD_eq_none_of_bottom := fun _ => rfl
      zetaD_eq_none_of_small := fun _ => rfl
      zetaD_index_lt := ?_
      zetaD_le := ?_
      v_ge := ?_
      v_lt := ?_ }, rfl⟩ <;> intro z impossible <;> cases impossible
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
        v_lt := ?_ }, rfl⟩ <;> intro z impossible <;> cases impossible
    · obtain ⟨z, index, below, threshold, later⟩ := definition1212_exists_zetaD upper (lt_of_not_ge small)
      refine ⟨{
        upper := upper
        zetaD := some z
        zetaD_eq_none_of_bottom := fun impossible => False.elim (bottom impossible)
        zetaD_eq_none_of_small := fun impossible => False.elim (small impossible)
        zetaD_index_lt := ?_
        zetaD_le := ?_
        v_ge := ?_
        v_lt := ?_ }, rfl⟩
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

end Boltzmann.HardSphere
