module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Strict original layer times from the existing acyclic atom schedule

The existing Definition 7.3 linearization supplies distinct atom indices
and their strict parent order. Placing these indices inside their original
physical layer blocks constructs an actual tuple in the original time
domain (7.5), with uniform gap tau/(atomCount+1). No new atom order, layer
carrier, physical trajectory, or collision-supported reader is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

open scoped NNReal

noncomputable section

private def scheduledSlot {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (atom : M.Atom) : ℕ :=
  (M.atomCount + 1) * ((layers.atomLayer atom).1 - 1) +
    (schedule.indexOf atom).1 + 1

private theorem scheduledSlot_windows {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (hpositive : 1 ≤ layers.bounds.ellLo)
    (atom : M.Atom) :
    (M.atomCount + 1) * ((layers.atomLayer atom).1 - 1) < scheduledSlot layers schedule atom ∧
      scheduledSlot layers schedule atom < (M.atomCount + 1) * (layers.atomLayer atom).1 := by
  have hindex := (schedule.indexOf atom).isLt
  have hlayer := hpositive.trans (layers.atomLayer atom).lower_le
  have hsucc : (layers.atomLayer atom).1 = ((layers.atomLayer atom).1 - 1) + 1 := by omega
  constructor
  · dsimp only [scheduledSlot]
    omega
  · have hmul := congrArg (fun layer : ℕ => (M.atomCount + 1) * layer) hsucc
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    dsimp only [scheduledSlot]
    omega

private theorem scheduledSlot_lt_of_layer_lt {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (hpositive : 1 ≤ layers.bounds.ellLo)
    {first second : M.Atom}
    (horder : (layers.atomLayer first).1 < (layers.atomLayer second).1) :
    scheduledSlot layers schedule first < scheduledSlot layers schedule second := by
  have hf := scheduledSlot_windows layers schedule hpositive first
  have hs := scheduledSlot_windows layers schedule hpositive second
  have hle : (layers.atomLayer first).1 ≤ (layers.atomLayer second).1 - 1 := by omega
  exact hf.2.trans_le ((Nat.mul_le_mul_left (M.atomCount + 1) hle).trans hs.1.le)

private theorem scheduledSlot_injective {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (hpositive : 1 ≤ layers.bounds.ellLo) :
    Function.Injective (scheduledSlot layers schedule) := by
  intro first second heq
  have hlayer : (layers.atomLayer first).1 = (layers.atomLayer second).1 := by
    rcases lt_trichotomy (layers.atomLayer first).1 (layers.atomLayer second).1 with h | h | h
    · exact ((ne_of_lt (scheduledSlot_lt_of_layer_lt layers schedule hpositive h)) heq).elim
    · exact h
    · exact ((ne_of_lt (scheduledSlot_lt_of_layer_lt layers schedule hpositive h)) heq.symm).elim
  apply schedule.indexOf_injective
  apply Fin.ext
  dsimp only [scheduledSlot] at heq
  rw [hlayer] at heq
  omega

/-- The actual nonnegative time tuple obtained from the original layer
blocks and the existing strict acyclic atom schedule. -/
def toyScheduledLayerTimes {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth) :
    Definition73AtomTimes M :=
  fun atom => tau.1 / (M.atomCount + 1 : ℝ≥0) * (scheduledSlot layers schedule atom : ℝ≥0)

private theorem scheduledTimes_coe {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth) (atom : M.Atom) :
    (layers.toyScheduledLayerTimes schedule tau atom : ℝ) =
      (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) * (scheduledSlot layers schedule atom : ℝ) := by
  simp [toyScheduledLayerTimes]

/-- Every original strict layer window and every actual parent inequality
holds for the constructed tuple. The supplied schedule is the existing
finite atom linearization, not an additional physical time assumption. -/
theorem toyScheduledLayerTimes_mem_domain {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (hpositive : 1 ≤ layers.bounds.ellLo) (hmono : layers.ParentLayersMonotone) :
    layers.toyScheduledLayerTimes schedule tau ∈ definition73AssociatedTimeDomain layers tau := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hden : (0 : ℝ) < M.atomCount + 1 := by positivity
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) := div_pos htau hden
  have hcancel : (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) * (M.atomCount + 1 : ℝ) =
      (tau.1 : ℝ) := div_mul_cancel₀ _ hden.ne'
  constructor
  · intro atom
    have hw := scheduledSlot_windows layers schedule hpositive atom
    have hlayer : 1 ≤ (layers.atomLayer atom).1 := hpositive.trans (layers.atomLayer atom).lower_le
    have hl : (M.atomCount + 1 : ℝ) * ((layers.atomLayer atom).1 - 1 : ℝ) <
        (scheduledSlot layers schedule atom : ℝ) := by exact_mod_cast hw.1
    have hu : (scheduledSlot layers schedule atom : ℝ) <
        (M.atomCount + 1 : ℝ) * ((layers.atomLayer atom).1 : ℝ) := by exact_mod_cast hw.2
    rw [scheduledTimes_coe]
    constructor
    · have h := mul_lt_mul_of_pos_left hl hstep
      nlinarith [hcancel]
    · have h := mul_lt_mul_of_pos_left hu hstep
      nlinarith [hcancel]
  · intro parent child hparent
    have hslot : scheduledSlot layers schedule child < scheduledSlot layers schedule parent := by
      rcases (hmono hparent).lt_or_eq with hlt | heq
      · exact scheduledSlot_lt_of_layer_lt layers schedule hpositive hlt
      · have hi := schedule.indexOf_lt_of_parent hparent
        dsimp only [scheduledSlot]
        rw [heq]
        exact Nat.add_lt_add_left (Nat.add_lt_add_right hi 1) _
    apply NNReal.coe_lt_coe.mp
    rw [scheduledTimes_coe, scheduledTimes_coe]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hslot) hstep

/-- Every pair of distinct original atoms has this positive uniform gap. -/
theorem toyScheduledLayerTimes_separated {M : RawIncidence} (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (hpositive : 1 ≤ layers.bounds.ellLo)
    {first second : M.Atom} (hne : first ≠ second) :
    (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) ≤
      |(layers.toyScheduledLayerTimes schedule tau first : ℝ) -
        (layers.toyScheduledLayerTimes schedule tau second : ℝ)| := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) := by positivity
  have hi : scheduledSlot layers schedule first ≠ scheduledSlot layers schedule second :=
    fun heq => hne (scheduledSlot_injective layers schedule hpositive heq)
  have hgap : (1 : ℝ) ≤
      |(scheduledSlot layers schedule first : ℝ) - (scheduledSlot layers schedule second : ℝ)| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have h : (scheduledSlot layers schedule first : ℝ) + 1 ≤
          (scheduledSlot layers schedule second : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h : (scheduledSlot layers schedule second : ℝ) + 1 ≤
          (scheduledSlot layers schedule first : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [scheduledTimes_coe, scheduledTimes_coe, ← mul_sub, abs_mul, abs_of_pos hstep]
  simpa using mul_le_mul_of_nonneg_left hgap hstep.le

end

end Boltzmann.Molecule.LayerData
