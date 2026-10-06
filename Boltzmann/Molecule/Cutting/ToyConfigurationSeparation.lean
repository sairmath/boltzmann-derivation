module

public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Exact non-overlap of the original concatenated configuration

The existing fixed-order configuration concatenation is non-overlapping
exactly when its original two blocks are non-overlapping and every actual
cross-block pair has the required separation. A Euclidean coordinate gives
an explicit lower bound for that separation, without inspecting velocities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Original non-overlap is precisely the two internal conditions and
all pointwise cross-block distances on the existing concatenation. -/
theorem toy_appendConfiguration_nonoverlap_iff {d leftCount rightCount : ℕ}
    (epsilon : ℝ) (left : Configuration d leftCount) (right : Configuration d rightCount) :
    Nonoverlap epsilon (Statistical.appendConfiguration left right) ↔
      Nonoverlap epsilon left ∧ Nonoverlap epsilon right ∧
        ∀ first second, epsilon ≤ dist (position (left first)) (position (right second)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro first second hne
      simpa only [Statistical.appendConfiguration_castAdd] using
        h (Fin.castAdd rightCount first) (Fin.castAdd rightCount second) (by simpa using hne)
    · intro first second hne
      simpa only [Statistical.appendConfiguration_natAdd] using
        h (Fin.natAdd leftCount first) (Fin.natAdd leftCount second) (by simpa using hne)
    · intro first second
      have hne : Fin.castAdd rightCount first ≠ Fin.natAdd leftCount second := by
        intro heq
        have hval := congrArg Fin.val heq
        have := first.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      simpa only [Statistical.appendConfiguration_castAdd, Statistical.appendConfiguration_natAdd]
        using h _ _ hne
  · rintro ⟨hleft, hright, hcross⟩ first
    refine Fin.addCases ?_ ?_ first
    · intro i second
      refine Fin.addCases ?_ ?_ second
      · intro j hne
        simpa only [Statistical.appendConfiguration_castAdd] using
          hleft i j (by simpa using hne)
      · intro j _
        simpa only [Statistical.appendConfiguration_castAdd, Statistical.appendConfiguration_natAdd]
          using hcross i j
    · intro i second
      refine Fin.addCases ?_ ?_ second
      · intro j _
        simpa only [Statistical.appendConfiguration_castAdd, Statistical.appendConfiguration_natAdd,
          dist_comm] using hcross j i
      · intro j hne
        simpa only [Statistical.appendConfiguration_natAdd] using
          hright i j (by simpa using hne)

/-- The gap in any specified Euclidean coordinate is bounded by the
actual spatial distance. The coordinate and both original points remain fixed. -/
theorem toy_coordinate_gap_le_distance {d : ℕ}
    (first second : Position d) (coordinate : Fin d) :
    |first coordinate - second coordinate| ≤ dist first second := by
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (first - second) coordinate

end Boltzmann.Molecule
