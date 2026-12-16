module

public import Boltzmann.Molecule.Cutting.ToyLayerChainCore
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Actual strict associated times for the layer chain

The original atom identities are assigned times in the existing strict
Definition 7.3 domain (7.5). The lower atoms have time
`(i+1)*tau/(n+1)`, the upper atoms have time
`tau+(i+1)*tau/(n+1)`, and the isolated lower atom has time
`tau/(2*(n+1))`. Every pair of distinct original atoms has at least the
latter positive time gap.

This constructs only the time coordinates. It does not assert that any
collision position/velocity equations have a solution, or that a physical
trajectory or a nonempty actual kernel support realizes the chain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open scoped NNReal

noncomputable section

private def timeSlot (n : ℕ) (atom : (raw n).Atom) : ℕ :=
  if atom.val.val < n then 2 * (atom.val.val + 1)
  else if atom.val.val < 2 * n then 2 * (atom.val.val + 2)
  else 1

private theorem timeSlot_ne (n : ℕ) {first second : (raw n).Atom}
    (hne : first ≠ second) : timeSlot n first ≠ timeSlot n second := by
  have hindex : first.val.val ≠ second.val.val := by
    intro heq
    exact hne (Identity.equivFin.injective (Fin.ext heq))
  have hf := first.val.isLt
  have hs := second.val.isLt
  change first.val.val < 2 * n + 1 at hf
  change second.val.val < 2 * n + 1 at hs
  unfold timeSlot
  split_ifs <;> omega

private theorem timeSlot_parent_lt (n : ℕ) {parent child : (raw n).Atom}
    (hparent : (raw n).Parent parent child) : timeSlot n child < timeSlot n parent := by
  have hinc := parent_increases n hparent
  unfold timeSlot
  split_ifs <;> omega

private theorem timeSlot_windows (n : ℕ) (atom : (raw n).Atom) :
    (((layers n).atomLayer atom).val - 1) * (2 * (n + 1)) < timeSlot n atom ∧
      timeSlot n atom < ((layers n).atomLayer atom).val * (2 * (n + 1)) := by
  have ha := atom.val.isLt
  change atom.val.val < 2 * n + 1 at ha
  dsimp [layers, bounds, LayerBounds.bottom, LayerBounds.top, timeSlot]
  split_ifs <;> dsimp <;> omega

/-- The concrete time tuple on the original chain atom carrier. -/
def chainTimes (n : ℕ) (tau : PositiveLayerWidth) : Definition73AtomTimes (raw n) :=
  fun atom => tau.1 / (2 * ((n : ℝ≥0) + 1)) * (timeSlot n atom : ℝ≥0)

private theorem chainTimes_coe (n : ℕ) (tau : PositiveLayerWidth) (atom : (raw n).Atom) :
    (chainTimes n tau atom : ℝ) =
      (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) * (timeSlot n atom : ℝ) := by
  simp [chainTimes]

/-- Each lower regular atom has its specified time in the first layer. -/
theorem chainTimes_lower (n : ℕ) (tau : PositiveLayerWidth) {i : ℕ} (hi : i < n) :
    (chainTimes n tau ⟨⟨i, by dsimp [raw]; omega⟩⟩ : ℝ) =
      ((i : ℝ) + 1) * (tau.1 : ℝ) / ((n : ℝ) + 1) := by
  rw [chainTimes_coe]
  simp only [timeSlot, hi, ite_eq_left]
  push_cast
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Each upper regular atom has its specified time in the second layer. -/
theorem chainTimes_upper (n : ℕ) (tau : PositiveLayerWidth) {i : ℕ} (hi : i < n) :
    (chainTimes n tau ⟨⟨n + i, by dsimp [raw]; omega⟩⟩ : ℝ) =
      (tau.1 : ℝ) + ((i : ℝ) + 1) * (tau.1 : ℝ) / ((n : ℝ) + 1) := by
  rw [chainTimes_coe]
  simp only [timeSlot, show ¬ n + i < n by omega,
    show n + i < 2 * n by omega, ite_eq_left]
  push_cast
  field_simp
  ring

/-- The isolated atom occurs strictly before every regular lower atom. -/
theorem chainTimes_isolated (n : ℕ) (tau : PositiveLayerWidth) :
    (chainTimes n tau ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ : ℝ) =
      (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
  rw [chainTimes_coe]
  simp [timeSlot, show ¬ 2 * n < n by omega]

/-- The exact printed strict layer windows and every actual oriented parent
inequality hold, on the existing Definition 7.3 time domain. -/
theorem chainTimes_mem_domain (n : ℕ) (tau : PositiveLayerWidth) :
    chainTimes n tau ∈ definition73AssociatedTimeDomain (layers n) tau := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) := div_pos htau hden
  have hcancel : (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1)) =
      (tau.1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hden)
  constructor
  · intro atom
    have hwindow := timeSlot_windows n atom
    have hlayer : 1 ≤ ((layers n).atomLayer atom).val :=
      ((layers n).atomLayer atom).lower_le
    have hlower :
        ((((layers n).atomLayer atom).val : ℝ) - 1) * (2 * ((n : ℝ) + 1)) <
          (timeSlot n atom : ℝ) := by
      exact_mod_cast hwindow.1
    have hupper : (timeSlot n atom : ℝ) <
        (((layers n).atomLayer atom).val : ℝ) * (2 * ((n : ℝ) + 1)) := by
      exact_mod_cast hwindow.2
    rw [chainTimes_coe]
    constructor
    · have h := mul_lt_mul_of_pos_left hlower hstep
      nlinarith [hcancel]
    · have h := mul_lt_mul_of_pos_left hupper hstep
      nlinarith [hcancel]
  · intro parent child hparent
    have hslot : (timeSlot n child : ℝ) < (timeSlot n parent : ℝ) := by
      exact_mod_cast timeSlot_parent_lt n hparent
    apply (NNReal.coe_lt_coe).mp
    rw [chainTimes_coe, chainTimes_coe]
    exact mul_lt_mul_of_pos_left hslot hstep

/-- A single positive gap works for every pair of distinct original atoms. -/
theorem chainTimes_separated (n : ℕ) (tau : PositiveLayerWidth)
    {first second : (raw n).Atom} (hne : first ≠ second) :
    (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤
      |(chainTimes n tau first : ℝ) - (chainTimes n tau second : ℝ)| := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  have hne' := timeSlot_ne n hne
  have hgap : (1 : ℝ) ≤ |(timeSlot n first : ℝ) - (timeSlot n second : ℝ)| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hle : timeSlot n first + 1 ≤ timeSlot n second := hlt
      have hle' : (timeSlot n first : ℝ) + 1 ≤ (timeSlot n second : ℝ) := by
        exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : timeSlot n second + 1 ≤ timeSlot n first := hgt
      have hle' : (timeSlot n second : ℝ) + 1 ≤ (timeSlot n first : ℝ) := by
        exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [chainTimes_coe, chainTimes_coe, ← mul_sub, abs_mul, abs_of_pos hstep]
  simpa using mul_le_mul_of_nonneg_left hgap (le_of_lt hstep)

end
end Boltzmann.Molecule.ToyLayerChainFixture
