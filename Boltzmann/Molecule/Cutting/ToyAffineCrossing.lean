module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Scalar affine crossings on the original finite labels

The crossing time keeps its two original labels. The finite set of all
crossing times is the image of the actual ordered representatives `i < j`,
so coincident event times are allowed and no equivalence is inferred from
cardinality. Injective velocities give exactly one crossing per distinct
pair and exclude every coordinate equality outside that finite set.

The quadratic perturbation changes the intercept at each same original
label and gives an exact pairwise time shift. These are scalar affine
identities; they assert no physical collision, trajectory or molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The scalar intersection time of the two specified original labels.
Statements about an actual crossing require their velocities to differ. -/
def toyAffineCrossingTime {N : ℕ} (X V : Fin N → ℝ) (first second : Fin N) : ℝ :=
  (X second - X first) / (V first - V second)

/-- The complete finite set of pair times, retaining the actual `first <
second` source pair in the image construction. Times need not be distinct. -/
def toyAffineCrossingTimes {N : ℕ} (X V : Fin N → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun pair => pair.1 < pair.2).image
    fun pair => toyAffineCrossingTime X V pair.1 pair.2

/-- Two scalar affine functions with different velocities agree precisely
at their explicit intersection time. No finite carrier is needed here. -/
theorem toy_affine_eq_iff (x v y w t : ℝ) (hvelocity : v ≠ w) :
    x + t * v = y + t * w ↔ t = (y - x) / (v - w) := by
  rw [eq_div_iff (sub_ne_zero.mpr hvelocity)]
  constructor <;> intro h <;> nlinarith [h]

/-- Exact crossing characterization for these two original finite labels. -/
theorem toyAffineCrossingTime_eq_iff {N : ℕ} (X V : Fin N → ℝ)
    (first second : Fin N) (hvelocity : V first ≠ V second) (t : ℝ) :
    t = toyAffineCrossingTime X V first second ↔
      X first + t * V first = X second + t * V second :=
  (toy_affine_eq_iff (X first) (V first) (X second) (V second) t hvelocity).symm

/-- Injective original velocities give one and only one time for every
specified distinct original pair. -/
theorem toyAffineCrossingTime_existsUnique {N : ℕ} (X V : Fin N → ℝ)
    (hvelocities : Function.Injective V) (first second : Fin N) (hne : first ≠ second) :
    ∃! t : ℝ, X first + t * V first = X second + t * V second := by
  have hvelocity : V first ≠ V second := fun h => hne (hvelocities h)
  refine ⟨toyAffineCrossingTime X V first second, ?_, ?_⟩
  · exact (toyAffineCrossingTime_eq_iff X V first second hvelocity _).mp rfl
  · intro t hcross
    exact (toyAffineCrossingTime_eq_iff X V first second hvelocity t).mpr hcross

/-- Membership in the finite event set is equivalent to a crossing of an
actual original pair in its unique increasing label order. -/
theorem mem_toyAffineCrossingTimes_iff {N : ℕ} (X V : Fin N → ℝ)
    (hvelocities : Function.Injective V) (t : ℝ) :
    t ∈ toyAffineCrossingTimes X V ↔
      ∃ first second : Fin N, first < second ∧
        X first + t * V first = X second + t * V second := by
  classical
  unfold toyAffineCrossingTimes
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨first, second, horder, htime⟩
    have hvelocity : V first ≠ V second := fun h => (ne_of_lt horder) (hvelocities h)
    exact ⟨first, second, horder,
      (toyAffineCrossingTime_eq_iff X V first second hvelocity t).mp htime.symm⟩
  · rintro ⟨first, second, horder, hcross⟩
    have hvelocity : V first ≠ V second := fun h => (ne_of_lt horder) (hvelocities h)
    exact ⟨first, second, horder,
      ((toyAffineCrossingTime_eq_iff X V first second hvelocity t).mpr hcross).symm⟩

/-- Outside the complete pair-event set all original scalar coordinates
are pairwise distinct. This is pointwise injectivity, not a count argument. -/
theorem toyAffine_coordinates_injective_of_not_mem {N : ℕ} (X V : Fin N → ℝ)
    (hvelocities : Function.Injective V) (t : ℝ) (ht : t ∉ toyAffineCrossingTimes X V) :
    Function.Injective (fun label => X label + t * V label) := by
  intro first second hcross
  by_contra hne
  apply ht
  apply (mem_toyAffineCrossingTimes_iff X V hvelocities t).mpr
  rcases lt_or_gt_of_ne hne with horder | horder
  · exact ⟨first, second, horder, hcross⟩
  · exact ⟨second, first, horder, hcross.symm⟩

/-- A quadratic intercept perturbation shifts the crossing of this same
original pair by exactly minus eta times its original velocity sum. -/
theorem toyAffineCrossingTime_quadratic_shift {N : ℕ} (X V : Fin N → ℝ)
    (first second : Fin N) (hvelocity : V first ≠ V second) (eta : ℝ) :
    toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V first second =
      toyAffineCrossingTime X V first second - eta * (V first + V second) := by
  unfold toyAffineCrossingTime
  field_simp [sub_ne_zero.mpr hvelocity]
  ring

end
end Boltzmann.Molecule
