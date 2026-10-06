module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The clock budget at the fixed width (node B5)

Locked arXiv:2408.07818v3, Proposition 9.8, (9.85): `B * |D~| ≤ (C γ^{-1/2} τ)^{|M|}
|log ε|^{C*(ρ+|A|)}` for the projected time domain `D~` of the normal `{3}`
clocks. The paper's estimate pays the omitted atoms at a scale `≥ 1/τ`, which
is affordable only when `τ` is not small compared with `|log ε|^{-C}`. As in
the fixed-`Delta` payment of the Section 9.2 closure, the per-class (14.28)
bound pays it at the fixed width `Delta = T/L ≥ τ`.

For a molecule whose atoms all lie in one layer `ell`, the strict time domain
(7.5) at width `width` is the homothetic image, with ratio `width/τ`, of the
domain at width `τ`: the layer windows `((ell-1)τ, ellτ)` and the parent
inequalities are homogeneous. Hence

* `projectedDomain_smul_subset`: `(width/τ) • D~_τ ⊆ D~_width`;
* `volume_projectedDomain_le_of_width`: `|D~_τ| ≤ |D~_width|` for `τ ≤ width`;
* `clockPrefactor_budget`: the Proposition 9.8 prefactor at the width pays the
  actual projected domain at `τ`, with `scale = max(1/width, n)` and `K = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule
open scoped ENNReal NNReal Pointwise

noncomputable section

section Scaling

variable {M : RawIncidence} (layers : LayerData M) (ell : ℕ)
  (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = ell)

include singleLayer in
/-- Scaling the strict single-layer time domain by `width / τ` lands in the
domain at width `width`. -/
theorem timeDomain_smul_mem (tau width : PositiveLayerWidth)
    {times : Definition73RealAtomTimes M}
    (member : times ∈ definition73RealAssociatedTimeDomain layers tau) :
    ((width.1 : ℝ) / (tau.1 : ℝ)) • times ∈ definition73RealAssociatedTimeDomain layers width := by
  have tauPositive : (0 : ℝ) < tau.1 := tau.2
  have widthPositive : (0 : ℝ) < width.1 := width.2
  set r : ℝ := (width.1 : ℝ) / (tau.1 : ℝ) with hr
  have rPositive : 0 < r := div_pos widthPositive tauPositive
  have rTau : r * (tau.1 : ℝ) = width.1 := by
    rw [hr]; field_simp
  refine ⟨?_, ?_⟩
  · intro atom
    obtain ⟨lower, upper⟩ := member.1 atom
    rw [singleLayer atom] at lower upper ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · calc
        ((ell : ℝ) - 1) * (width.1 : ℝ) = r * (((ell : ℝ) - 1) * (tau.1 : ℝ)) := by
          rw [← rTau]; ring
        _ < r * times atom := mul_lt_mul_of_pos_left lower rPositive
    · calc
        r * times atom < r * ((ell : ℝ) * (tau.1 : ℝ)) := mul_lt_mul_of_pos_left upper rPositive
        _ = (ell : ℝ) * (width.1 : ℝ) := by rw [← rTau]; ring
  · intro parent child relation
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (member.2 parent child relation) rPositive

include singleLayer in
/-- The scaled projected domain lies in the projected domain at the width. -/
theorem projectedDomain_smul_subset (tau width : PositiveLayerWidth) (omitted : Finset M.Atom) :
    ((width.1 : ℝ) / (tau.1 : ℝ)) • ActualProjectedClockDomain.projectedDomain layers tau omitted ⊆
      ActualProjectedClockDomain.projectedDomain layers width omitted := by
  rintro _ ⟨retained, ⟨times, member, rfl⟩, rfl⟩
  refine ⟨((width.1 : ℝ) / (tau.1 : ℝ)) • times,
    timeDomain_smul_mem layers ell singleLayer tau width member, ?_⟩
  funext atom
  simp only [Pi.smul_apply, smul_eq_mul]

include singleLayer in
/-- **Width monotonicity of the projected clock volume** for a single layer. -/
theorem volume_projectedDomain_le_of_width (tau width : PositiveLayerWidth)
    (le : (tau.1 : ℝ) ≤ width.1) (omitted : Finset M.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      volume (ActualProjectedClockDomain.projectedDomain layers width omitted) := by
  have tauPositive : (0 : ℝ) < tau.1 := tau.2
  set r : ℝ := (width.1 : ℝ) / (tau.1 : ℝ) with hr
  have rOne : 1 ≤ r := (one_le_div tauPositive).mpr le
  have scaled := MeasureTheory.Measure.addHaar_smul
    (volume : Measure (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ)) r
    (ActualProjectedClockDomain.projectedDomain layers tau omitted)
  have factorOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |r ^ Module.finrank ℝ
      (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ)| := by
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans rOne) _)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_pow₀ rOne)
  calc
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) =
        1 * volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left factorOne _
    _ = volume (r • ActualProjectedClockDomain.projectedDomain layers tau omitted) := scaled.symm
    _ ≤ _ := measure_mono (projectedDomain_smul_subset layers ell singleLayer tau width omitted)

end Scaling

/-- **The Proposition 9.8 clock budget at the fixed width.** If the prefactor
holds at the width `width ≥ τ` and the molecule's atoms lie in one layer, the
SAME `B` pays the actual projected domain at `τ`, with the scale
`max(1/width, n)` and exponent `K = 1`. -/
theorem clockPrefactor_budget (M : LabeledMolecule)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {L Gamma : ℕ} {beta T : ℝ} (tau width : PositiveLayerWidth) (le : (tau.1 : ℝ) ≤ width.1)
    (ell : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = ell)
    (prefactor : Section14ClockPrefactor M presentations L Gamma beta T width)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) :
    let scale := max (max 1 ((width.1 : ℝ)⁻¹)) (M.data.incidence.atomCount : ℝ)
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
        (∀ edge, ‖velocity edge‖ ≤ speed) →
        (∀ atom : M.data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : M.data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp ((beta / (100000 * (L : ℝ))) *
            ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ∀ omitted : Finset M.data.incidence.Atom,
        ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          M.data.layers tau omitted) ≤
          ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
            (Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
              (1 + 8 * (Gamma : ℝ))) ^ 3)) ^ M.definition71Rho *
            (Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
                (1 + 8 * (Gamma : ℝ))) ^ 3) *
              (4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
              Real.sqrt (100000 * T / beta) * Real.sqrt (width.1 : ℝ)) ^ M.data.incidence.atomCount *
            scale ^ ((1 + 1) * (omitted.card : ℝ))) := by
  intro scale
  obtain ⟨B, one, velocity, clock⟩ := prefactor speed nonnegativeSpeed
  refine ⟨B, one, velocity, ?_⟩
  intro omitted
  have scaleOne : 1 ≤ scale := (le_max_left _ _).trans (le_max_left _ _)
  have atoms : (M.data.incidence.atomCount : ℝ) ≤ scale ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_max_right _ _
  have inverse : (width.1 : ℝ)⁻¹ ≤ scale := (le_max_right _ _).trans (le_max_left _ _)
  calc
    ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted) ≤
        ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain M.data.layers width omitted) :=
      mul_le_mul_right (volume_projectedDomain_le_of_width M.data.layers ell singleLayer tau width le omitted) _
    _ ≤ _ := clock scale 1 scaleOne zero_le_one atoms inverse omitted

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
