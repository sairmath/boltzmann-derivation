module

public import Boltzmann.Molecule.Cutting.ToySortedGhost
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FunProp
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Original ranks at continuously perturbed pair crossings

The two crossing labels remain fixed. Every other original label has a
strict position gap at the original crossing. Continuity preserves those
individual comparisons for sufficiently small perturbations, so the two
original ranks stay unchanged. This does not assert that other simultaneous
pairs retain their ranks or that all event times are distinct.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology

noncomputable section

private theorem toy_permutation_rank_eq_of_comparisons {N : ℕ}
    (p q : Equiv.Perm (Fin N)) (label : Fin N)
    (h : ∀ other, p.symm other < p.symm label ↔ q.symm other < q.symm label) :
    p.symm label = q.symm label := by
  apply Fin.ext
  rw [← Fin.card_Iio, ← Fin.card_Iio]
  apply Finset.card_bij (fun rank _ => q.symm (p rank))
  · intro rank hrank
    simpa only [Finset.mem_Iio, Equiv.symm_apply_apply] using
      (h (p rank)).mp (by simpa using hrank)
  · intro a _ b _ hab
    exact p.injective (q.symm.injective hab)
  · intro rank hrank
    refine ⟨p.symm (q rank), ?_, by simp⟩
    simpa only [Finset.mem_Iio, Equiv.symm_apply_apply] using
      (h (q rank)).mpr (by simpa using hrank)

/-- Preserving each original label's lower-position comparison and tie
with a specified label preserves that label's actual canonical rank. -/
theorem toyGhostLabelPermutation_rank_eq_of_position_comparisons {N : ℕ}
    (X Y V : Fin N → ℝ) (oldTime newTime : ℝ) (label : Fin N)
    (hless : ∀ other,
      X other + oldTime * V other < X label + oldTime * V label ↔
        Y other + newTime * V other < Y label + newTime * V label)
    (htie : ∀ other,
      X other + oldTime * V other = X label + oldTime * V label ↔
        Y other + newTime * V other = Y label + newTime * V label) :
    (toyGhostLabelPermutation X V oldTime).symm label =
      (toyGhostLabelPermutation Y V newTime).symm label := by
  apply toy_permutation_rank_eq_of_comparisons
  intro other
  rw [toyGhostLabelPermutation_rank_lt_iff, toyGhostLabelPermutation_rank_lt_iff,
    hless other, htie other]


private theorem toy_position_comparisons_eventually {N : ℕ}
    (F : ℝ → Fin N → ℝ) (hcontinuous : ∀ k, ContinuousAt (fun u => F u k) 0)
    (label : Fin N)
    (hties : ∀ other, F 0 other = F 0 label →
      ∀ᶠ u in 𝓝 (0 : ℝ), F u other = F u label) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ other,
      (F 0 other < F 0 label ↔ F u other < F u label) ∧
      (F 0 other = F 0 label ↔ F u other = F u label) := by
  apply Filter.eventually_all.mpr
  intro other
  rcases lt_trichotomy (F 0 other) (F 0 label) with hlt | heq | hgt
  · filter_upwards [(hcontinuous other).eventually_lt (hcontinuous label) hlt] with u hu
    exact ⟨iff_of_true hlt hu, iff_of_false hlt.ne hu.ne⟩
  · filter_upwards [hties other heq] with u hu
    exact ⟨iff_of_false (by simp [heq]) (by simp [hu]), iff_of_true heq hu⟩
  · filter_upwards [(hcontinuous label).eventually_lt (hcontinuous other) hgt] with u hu
    exact ⟨iff_of_false hgt.not_gt hu.not_gt, iff_of_false hgt.ne' hu.ne'⟩

/-- If no third original label shares this pair's original crossing
position, each of its two actual incoming ranks persists near zero
quadratic perturbation. Other pairs may be simultaneous elsewhere. -/
theorem toyGhostLabelPermutation_eventually_rank_eq_at_crossing {N : ℕ}
    (X V : Fin N → ℝ) (first second : Fin N)
    (hvelocity : V first ≠ V second)
    (hthird : ∀ other, other ≠ first → other ≠ second →
      X other + toyAffineCrossingTime X V first second * V other ≠
        X first + toyAffineCrossingTime X V first second * V first) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm first =
        (toyGhostLabelPermutation (fun k => X k + u * V k ^ 2) V
          (toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V first second)).symm first ∧
      (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm second =
        (toyGhostLabelPermutation (fun k => X k + u * V k ^ 2) V
          (toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V first second)).symm second := by
  let F : ℝ → Fin N → ℝ := fun u k => X k + u * V k ^ 2 +
    toyAffineCrossingTime (fun j => X j + u * V j ^ 2) V first second * V k
  have hcontinuous (k : Fin N) : ContinuousAt (fun u => F u k) 0 := by
    dsimp [F, toyAffineCrossingTime]
    fun_prop
  have hzero (k : Fin N) :
      F 0 k = X k + toyAffineCrossingTime X V first second * V k := by
    simp [F]
  have hcross (u : ℝ) : F u first = F u second :=
    (toyAffineCrossingTime_eq_iff (fun k => X k + u * V k ^ 2)
      V first second hvelocity _).mp rfl
  have hfirstTies (other : Fin N) (h : F 0 other = F 0 first) :
      ∀ᶠ u in 𝓝 (0 : ℝ), F u other = F u first := by
    by_cases hi : other = first
    · subst other
      exact Eventually.of_forall fun _ => rfl
    by_cases hj : other = second
    · subst other
      exact Eventually.of_forall fun u => (hcross u).symm
    exact (hthird other hi hj (by simpa only [hzero] using h)).elim
  have hsecondTies (other : Fin N) (h : F 0 other = F 0 second) :
      ∀ᶠ u in 𝓝 (0 : ℝ), F u other = F u second := by
    filter_upwards [hfirstTies other (h.trans (hcross 0).symm)] with u hu
    exact hu.trans (hcross u)
  filter_upwards [toy_position_comparisons_eventually F hcontinuous first hfirstTies,
    toy_position_comparisons_eventually F hcontinuous second hsecondTies] with u hfirst hsecond
  constructor
  · apply toyGhostLabelPermutation_rank_eq_of_position_comparisons
    · intro other
      simpa only [hzero] using (hfirst other).1
    · intro other
      simpa only [hzero] using (hfirst other).2
  · apply toyGhostLabelPermutation_rank_eq_of_position_comparisons
    · intro other
      simpa only [hzero] using (hsecond other).1
    · intro other
      simpa only [hzero] using (hsecond other).2


/-- The same two rank identities hold throughout a nonempty closed
positive perturbation interval, with size chosen from the original data. -/
theorem toyGhostLabelPermutation_rank_eq_at_small_crossing {N : ℕ}
    (X V : Fin N → ℝ) (first second : Fin N)
    (hvelocity : V first ≠ V second)
    (hthird : ∀ other, other ≠ first → other ≠ second →
      X other + toyAffineCrossingTime X V first second * V other ≠
        X first + toyAffineCrossingTime X V first second * V first) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm first =
        (toyGhostLabelPermutation (fun k => X k + u * V k ^ 2) V
          (toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V first second)).symm first ∧
      (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm second =
        (toyGhostLabelPermutation (fun k => X k + u * V k ^ 2) V
          (toyAffineCrossingTime (fun k => X k + u * V k ^ 2) V first second)).symm second := by
  obtain ⟨delta, hdelta, hball⟩ := Metric.eventually_nhds_iff.mp
    (toyGhostLabelPermutation_eventually_rank_eq_at_crossing X V first second hvelocity hthird)
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro u hu
  apply hball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
  exact lt_of_le_of_lt hu.2 (half_lt_self hdelta)

end
end Boltzmann.Molecule
