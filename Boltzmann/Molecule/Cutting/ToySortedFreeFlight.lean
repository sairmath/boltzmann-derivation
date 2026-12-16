module

public import Boltzmann.Molecule.Cutting.ToySortedRods
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Free flight between actual affine ghost crossings

The actual original-label permutation is constant on any preconnected set
avoiding the complete finite pair-event set. This follows from the intermediate
value theorem for each pair of original affine coordinates, not from a supplied
permutation-constancy assumption. Consequently the concrete sorted-rank path
satisfies the original free-flight and piecewise-affine trajectory predicates.
No collision admissibility or associated molecule reduction is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem toy_affine_lt_of_preconnected_no_crossings
    {N : ℕ} (X V : Fin N → ℝ) (hV : Function.Injective V)
    {S : Set ℝ} (hS : IsPreconnected S)
    (hnoCross : ∀ t ∈ S, t ∉ toyAffineCrossingTimes X V)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S)
    (i j : Fin N) (hij : i ≠ j)
    (hbefore : X i + t₀ * V i < X j + t₀ * V j) :
    X i + t * V i < X j + t * V j := by
  by_contra hnot
  obtain ⟨u, hu, heq⟩ := hS.intermediate_value₂ ht₀ ht
    (f := fun u => X i + u * V i) (g := fun u => X j + u * V j)
    (by fun_prop) (by fun_prop) hbefore.le (le_of_not_gt hnot)
  exact hij ((toyAffine_coordinates_injective_of_not_mem X V hV u (hnoCross u hu)) heq)

/-- On a preconnected set containing no actual original-pair crossing,
the canonical rank-to-original-label permutation is constant. -/
theorem toyGhostLabelPermutation_eq_of_preconnected
    {N : ℕ} (X V : Fin N → ℝ) (hV : Function.Injective V)
    {S : Set ℝ} (hS : IsPreconnected S)
    (hnoCross : ∀ t ∈ S, t ∉ toyAffineCrossingTimes X V)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) :
    toyGhostLabelPermutation X V t = toyGhostLabelPermutation X V t₀ := by
  have hcoords := toyAffine_coordinates_injective_of_not_mem X V hV t₀ (hnoCross t₀ ht₀)
  have hposition : StrictMono (fun r =>
      X (toyGhostLabelPermutation X V t₀ r) +
        t₀ * V (toyGhostLabelPermutation X V t₀ r)) :=
    (toyGhostLabelPermutation_positions_monotone X V t₀).strictMono_of_injective
      (hcoords.comp (toyGhostLabelPermutation X V t₀).injective)
  have hkey : StrictMono
      (toyGhostKey X V t ∘ toyGhostLabelPermutation X V t₀) := by
    intro r s hrs
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inl (toy_affine_lt_of_preconnected_no_crossings X V hV hS hnoCross ht₀ ht
      (toyGhostLabelPermutation X V t₀ r) (toyGhostLabelPermutation X V t₀ s)
      ((toyGhostLabelPermutation X V t₀).injective.ne hrs.ne) (hposition hrs))
  symm
  apply Tuple.eq_sort_iff.mpr
  exact ⟨hkey.monotone, fun _ _ hrs heq => ((hkey hrs).ne heq).elim⟩

/-- Between actual affine pair-event times, each original physical rank
has one fixed ghost velocity and the matching affine position slope. -/
theorem toySortedRodTrajectory_freeFlightOn
    {d N : ℕ} (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) (a b : ℝ≥0) (hab : a < b)
    (hdis : Disjoint (Set.Ioo a b)
      ((fun t : ℝ≥0 => (t : ℝ)) ⁻¹' (toyAffineCrossingTimes X V : Set ℝ))) :
    ParticleFreeFlightOn (toySortedRodTrajectory direction epsilon X V) rank
      (Set.Ioo a b) := by
  obtain ⟨t₀, hat₀, ht₀b⟩ := exists_between hab
  have hnoCross : ∀ t ∈ Set.Ioo (a : ℝ) (b : ℝ), t ∉ toyAffineCrossingTimes X V := by
    intro t ht hmem
    let tn : ℝ≥0 := ⟨t, a.property.trans ht.1.le⟩
    have htn : tn ∈ Set.Ioo a b := ht
    exact Set.disjoint_left.mp hdis htn hmem
  have hsame : ∀ t ∈ Set.Ioo a b,
      toyGhostLabelPermutation X V (t : ℝ) = toyGhostLabelPermutation X V (t₀ : ℝ) := by
    intro t ht
    exact toyGhostLabelPermutation_eq_of_preconnected X V hV isPreconnected_Ioo
      hnoCross ⟨hat₀, ht₀b⟩ ht
  let label := toyGhostLabelPermutation X V (t₀ : ℝ) rank
  refine ⟨(X label + (rank.val : ℝ) * epsilon) • direction, V label • direction, ?_, ?_⟩
  · intro t ht
    change ((X (toyGhostLabelPermutation X V (t : ℝ) rank) +
      (t : ℝ) * V (toyGhostLabelPermutation X V (t : ℝ) rank)) +
      (rank.val : ℝ) * epsilon) • direction = _
    rw [hsame t ht]
    change (X label + (t : ℝ) * V label + (rank.val : ℝ) * epsilon) • direction = _
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · intro t ht
    change V (toyGhostLabelPermutation X V (t : ℝ) rank) • direction = _
    rw [hsame t ht]

/-- The actual finite original-pair crossing set supplies a discrete break
set for the original piecewise-free-flight predicate of every physical rank. -/
theorem toySortedRodTrajectory_piecewiseAffine
    {d N : ℕ} (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) :
    PiecewiseAffineParticle (toySortedRodTrajectory direction epsilon X V) rank := by
  refine ⟨(fun t : ℝ≥0 => (t : ℝ)) ⁻¹' (toyAffineCrossingTimes X V : Set ℝ), ?_, ?_⟩
  · exact ((toyAffineCrossingTimes X V).finite_toSet.preimage
      NNReal.coe_injective.injOn).isDiscrete
  · intro a b hab hdis
    exact toySortedRodTrajectory_freeFlightOn direction epsilon X V hV rank a b hab hdis

end

end Boltzmann.Molecule
