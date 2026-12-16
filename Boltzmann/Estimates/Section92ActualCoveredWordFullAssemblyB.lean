module

public import Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB
public import Boltzmann.Main.Section92ActualCoveredPlusVelocityPropagation
public import Boltzmann.Estimates.ActualEndDyadicGaussian
public import Boltzmann.Estimates.DyadicGaussianSummability

/-!
# The (9.75) word-rate assembly on the full covered payload, for every output

Locked arXiv:2408.07818v3: the velocity cut of the bottom ends (printed p. 86), the energy
conservation and dyadic end-radius decomposition (9.67)–(9.71) (printed p. 88), the per-sector
bound (9.75) and its combination (9.80) (printed p. 89), and the end-radius count
`∏_e (X_e^d e^{-(β/96)|X_e|²}) ≤ C^{|M|}` (printed p. 90).

`Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assembly_of_sectorB`
bounds the normalized original integral of the radius-and-cap restricted payload
`1_{|v_e| ≤ X_e ∀ end e} · 1_{cap} · W_β` (`W_β` = `coveredWeightedPlusPayload … β`) by the
literal leaf sum with the radius product `∏_e X_e^d`. Taking `X_e = |log ε|^Cv` once costs
`|log ε|^{Cv·d·#ends}`, a `|log ε|^{O(m)}` loss. This module removes the radius sector the
paper's way, with NO such loss:

* On the payload's support every original atom satisfies the regular contact condition
  (`coveredPlusPayload_ne_zero_regularContact`), hence local energy conservation
  (`local_energy_eq_of_regularContact`), hence the top-end and bottom-end energies agree
  (`sum_topEnd_energy_eq_sum_bottomEnd_energy`) and the all-end energy is at most twice the
  bottom-end energy (`endEnergy_le_two_bottomEnergy`): the replacement of
  `(β/6) Σ_{e ∈ E_end^-}` by `(β/12) Σ_{e ∈ E_end}` in (9.68).
* A full payload of strictly smaller weight, `W_{βfull}` with `βfull + 5·reserve ≤ β`, keeps the
  reserve Gaussian `e^{-reserve·E_bottom} ≤ e^{-(reserve/2)·E_end}`; the published dyadic
  majorant `allEndGaussian_le_tsum_dyadicFamily` turns it into a sum of end-radius sectors
  `X_e = 2^{n_e}` with the weights `∏_e e^{-(reserve/8)·4^{n_e}}` (`capped_full_le_tsum_dyadic`).
  The payload `W_β` of the capped assembly's own weight has no such room: covering the cap by
  end-radius sectors with nonnegative coefficients and no Gaussian costs at least
  `|log ε|^{Cv·d·#ends}` wherever the end velocities reach the cap. To bound `W_β` itself, run
  this module with the assembly at the larger weight `β + 5·reserve` (its covered
  measurability and solution bound at that weight) and `βfull = β`.
* The capped assembly is applied on every dyadic sector, and the dyadic sum is evaluated
  exactly by finite-Pi Tonelli: `Σ_n ∏_e e^{-(reserve/8)·4^{n_e}} 2^{n_e d}` is
  `endDyadicConstant d reserve ^ #endEdges` (`tsum_dyadicEndWeight_mul_radius_pow`), finite
  for `reserve > 0` (`endDyadicConstant_ne_top`). The literal original end count is kept; it is
  not replaced by the atom count.
* Beyond the velocity cap the payload is kept as its own integral (the velocity tail). On the
  tail some edge velocity exceeds the cap, so the bottom energy does
  (`edge_velocity_energy_le_bottom_sum`), and the same reserve gives
  `tail(W_{βfull}) ≤ e^{-reserve·|log ε|^{2Cv}} · tail(W_β)` (`tail_integral_le_reserve`); for
  `Cv ≥ 1` the factor is at most `ε^N` for any fixed `N` once `ε ≤ exp (-max 1 (N/reserve))`
  (`tail_factor_le_epsilon_pow`).

The theorems:

* `full_le_dyadic_capped_sum`: the dyadic summation for any measure, any normalizing factor
  and any per-leaf capped bound;
* `exists_actual_word_full_assembly_of_sectorB`: the full assembly from GIVEN word-sector
  bounds `Csec` (the same hypotheses as the capped assembly), with the literal tail;
* `exists_actual_word_full_assembly_absorbed_of_sectorB`: the same with the tail as
  `ε^N · (normalized tail integral of W_β)`, `N` fixed before the threshold;
* `exists_actual_word_full_assemblyB`: the full assembly from the literal extended fold
  (`exists_actual_word_975_capped_assemblyB`), with the literal tail.

## Nonclaims

No bound on the tail integral of `W_β` itself is given: the absorbed form multiplies it by
`ε^N`, and a downstream absorption needs an a priori bound of that integral. No (9.53),
(9.54) or (9.81) rate, no producer of `Csec` other than the published fold, and no producer of
`ThirtyThreeBSeparatedOnRestrictionCore` are given here; the end count `#endEdges` is not
compared with the atom count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordFullAssemblyB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open ActualNativeFreeSpine ActualGeneralFreeFullness
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB MixedFixedRootCompositionReorderWordGraphB
open Section92ActualCoveredWordOuterIntegralB
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordGaussianAmplitude
open scoped ENNReal BigOperators

noncomputable section

/-! ## The dyadic end radii and their Gaussian weights -/

section Dyadic

/-- The dyadic end radii `X_e = 2^{n_e}` of (9.68). -/
def dyadicEndRadius {M : RawIncidence} (n : ↥M.endEdges → ℕ) : ↥M.endEdges → ℝ :=
  fun edge => (2 : ℝ) ^ n edge

/-- The Gaussian weight `∏_e e^{-(reserve/8) X_e²}` of the dyadic end radii `n`. -/
def dyadicEndWeight {M : RawIncidence} (reserve : ℝ) (n : ↥M.endEdges → ℕ) : ℝ≥0∞ :=
  ∏ edge : ↥M.endEdges,
    ENNReal.ofReal (Real.exp (-(reserve / 8) * (dyadicEndRadius n edge) ^ 2))

/-- The one-dimensional dyadic end constant `Σ_k e^{-(reserve/8) 4^k} 2^{k d}`. -/
def endDyadicConstant (d : ℕ) (reserve : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ k) ^ 2)) *
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)

/-- **The dyadic end constant is finite** for a positive reserve, by the published dyadic
Gaussian-polynomial summability. -/
theorem endDyadicConstant_ne_top (d : ℕ) {reserve : ℝ} (positive : 0 < reserve) :
    endDyadicConstant d reserve ≠ ⊤ := by
  have finite := Boltzmann.Kinetic.tsum_dyadicGaussian_mul_affine_pow_ne_top
    (theta := reserve / 8) (a := 1) (b := 0) (by positivity) (by norm_num) (by norm_num) d
  simpa only [endDyadicConstant, one_mul, add_zero] using finite

/-- **The dyadic end sum (p. 90).** The dyadic weights times the radius products, summed over
all end-labelled dyadic indices, are exactly the dyadic end constant to the power of the
literal original end count (finite-Pi Tonelli for the counting measures). -/
theorem tsum_dyadicEndWeight_mul_radius_pow (M : RawIncidence) (d : ℕ) (reserve : ℝ) :
    (∑' n : ↥M.endEdges → ℕ, dyadicEndWeight reserve n *
      ∏ edge : ↥M.endEdges, ENNReal.ofReal (dyadicEndRadius n edge ^ d)) =
      endDyadicConstant d reserve ^ M.endEdges.card := by
  let factor : ↥M.endEdges → ℕ → ℝ≥0∞ := fun _ k =>
    ENNReal.ofReal (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ k) ^ 2)) *
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)
  have tonelli := FinitePiDensity.lintegral_pi_prod
    (fun _ : ↥M.endEdges => (Measure.count : Measure ℕ)) factor
    (fun edge => measurable_of_countable (factor edge))
  have rewrite : ∀ n : ↥M.endEdges → ℕ, dyadicEndWeight reserve n *
      ∏ edge : ↥M.endEdges, ENNReal.ofReal (dyadicEndRadius n edge ^ d) =
      ∏ edge : ↥M.endEdges, factor edge (n edge) := by
    intro n
    simp only [dyadicEndWeight, dyadicEndRadius, factor]
    rw [← Finset.prod_mul_distrib]
  calc
    _ = ∑' n : ↥M.endEdges → ℕ, ∏ edge : ↥M.endEdges, factor edge (n edge) :=
      tsum_congr rewrite
    _ = ∏ _edge : ↥M.endEdges, endDyadicConstant d reserve := by
      simpa only [lintegral_countable', Measure.pi_singleton,
        Measure.count_singleton, Finset.prod_const_one, mul_one,
        factor, endDyadicConstant] using tonelli
    _ = endDyadicConstant d reserve ^ M.endEdges.card := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **The end count is at most twice the line count.** Every original line has one bottom and
one top end (an empty end is both), so the dyadic end power is at most
`max 1 (endDyadicConstant d reserve) ^ (2 · #lines)`. -/
theorem endDyadicConstant_pow_le_lines (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (d : ℕ) (reserve : ℝ) :
    endDyadicConstant d reserve ^ M.endEdges.card ≤
      max 1 (endDyadicConstant d reserve) ^ (2 * Fintype.card M.Line) := by
  have count : M.endEdges.card ≤ 2 * Fintype.card M.Line := by
    have total := M.card_endEdges_add_card_emptyEndEdges hpath
    omega
  calc
    endDyadicConstant d reserve ^ M.endEdges.card ≤
        max 1 (endDyadicConstant d reserve) ^ M.endEdges.card :=
      pow_le_pow_left₀ zero_le (le_max_right _ _) _
    _ ≤ max 1 (endDyadicConstant d reserve) ^ (2 * Fintype.card M.Line) :=
      pow_le_pow_right₀ (le_max_left _ _) count

/-- **The Gaussian tail factor is at most `ε^N`.** For `Cv ≥ 1`, a positive reserve and
`ε ≤ exp (-max 1 (N/reserve))`, `exp (-reserve · (|log ε|^Cv)²) ≤ ε^N`. The threshold depends
only on `N` and the reserve. -/
theorem tail_factor_le_epsilon_pow {reserve Cv epsilon : ℝ} (reservePositive : 0 < reserve)
    (cvOne : 1 ≤ Cv) (N : ℕ) (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-max 1 ((N : ℝ) / reserve))) :
    Real.exp (-reserve * (|Real.log epsilon| ^ Cv) ^ 2) ≤ epsilon ^ N := by
  have logBound : Real.log epsilon ≤ -max 1 ((N : ℝ) / reserve) := by
    have bound := Real.log_le_log epsilonPositive small
    rwa [Real.log_exp] at bound
  have maxPositive : (0 : ℝ) < max 1 ((N : ℝ) / reserve) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have logNegative : Real.log epsilon < 0 := by linarith
  have absEq : |Real.log epsilon| = -Real.log epsilon := abs_of_neg logNegative
  have large : max 1 ((N : ℝ) / reserve) ≤ |Real.log epsilon| := by
    rw [absEq]
    linarith
  have one : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans large
  have ratio : (N : ℝ) / reserve ≤ |Real.log epsilon| := (le_max_right _ _).trans large
  have capLarge : |Real.log epsilon| ≤ |Real.log epsilon| ^ Cv :=
    Real.self_le_rpow_of_one_le one cvOne
  have capNonnegative : 0 ≤ |Real.log epsilon| ^ Cv := Real.rpow_nonneg (abs_nonneg _) _
  have square : |Real.log epsilon| * |Real.log epsilon| ≤ (|Real.log epsilon| ^ Cv) ^ 2 := by
    rw [sq]
    exact mul_le_mul capLarge capLarge (abs_nonneg _) capNonnegative
  have count : (N : ℝ) ≤ reserve * |Real.log epsilon| := by
    rw [div_le_iff₀ reservePositive] at ratio
    linarith
  have linear : (N : ℝ) * |Real.log epsilon| ≤ reserve * (|Real.log epsilon| ^ Cv) ^ 2 := by
    calc
      (N : ℝ) * |Real.log epsilon| ≤ reserve * |Real.log epsilon| * |Real.log epsilon| :=
        mul_le_mul_of_nonneg_right count (abs_nonneg _)
      _ = reserve * (|Real.log epsilon| * |Real.log epsilon|) := by ring
      _ ≤ reserve * (|Real.log epsilon| ^ Cv) ^ 2 :=
        mul_le_mul_of_nonneg_left square reservePositive.le
  have product : (N : ℝ) * |Real.log epsilon| = -((N : ℝ) * Real.log epsilon) := by
    rw [absEq]
    ring
  calc
    Real.exp (-reserve * (|Real.log epsilon| ^ Cv) ^ 2) ≤
        Real.exp ((N : ℝ) * Real.log epsilon) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = Real.exp (Real.log epsilon) ^ N := Real.exp_nat_mul _ _
    _ = epsilon ^ N := by rw [Real.exp_log epsilonPositive]

end Dyadic

/-! ## The full payload, its velocity cap and its dyadic sectors -/

section Payload

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The original end-radius sector on the all-edge chart (the set of the capped assembly). -/
def endRadiusSet (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

theorem measurableSet_endRadiusSet (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (endRadiusSet (source := source) (d := d) X) := by
  unfold endRadiusSet
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

/-- The literal velocity cap `|log ε|^Cv` on every edge (the set of the capped assembly). -/
def velocityCapSet (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

theorem measurableSet_velocityCapSet (Cv : ℝ) :
    MeasurableSet (velocityCapSet (source := source) (d := d) p Cv) := by
  unfold velocityCapSet
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

/-- The radius-and-cap restricted covered weighted payload of the capped assembly
(definitionally its `cappedRadiusPayload`). -/
def cappedPayload (input : QualifiedSourceInput source family d p.epsilon)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSet (source := source) (d := d) X).indicator
    ((velocityCapSet (source := source) (d := d) p Cv).indicator
      (coveredWeightedPlusPayload p hd two f0 finite input beta))

/-- The covered weighted payload is measurable at every weight, from the covered
measurability at the solution's parameter. -/
theorem measurable_weightedPayload (input : QualifiedSourceInput source family d p.epsilon)
    (weight beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedPlusPayload p hd two f0 finite input weight) := by
  have energy : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  exact (measurable_coveredPlusPayload p hd two f0 finite input beta q ell before highest).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.mul energy).exp)

theorem measurable_cappedPayload (input : QualifiedSourceInput source family d p.epsilon)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (cappedPayload p hd two f0 finite input X Cv beta) := by
  unfold cappedPayload
  exact ((measurable_weightedPayload p hd two f0 finite input beta beta q ell before
    highest).indicator (measurableSet_velocityCapSet p Cv)).indicator
      (measurableSet_endRadiusSet X)

/-- The plain covered PLUS payload is at most every weighted one of nonnegative weight. -/
theorem coveredPlusPayload_le_weighted (input : QualifiedSourceInput source family d p.epsilon)
    {weight : ℝ} (nonnegative : 0 ≤ weight)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredPlusPayload p hd two f0 finite input raw ≤
      coveredWeightedPlusPayload p hd two f0 finite input weight raw := by
  have one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((weight / 5) *
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp
    exact mul_nonneg (div_nonneg nonnegative (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact le_mul_of_one_le_right' one

/-- **Energy conservation on the payload's support (p. 88).** Where the covered PLUS payload
does not vanish, the energy of all original ends is at most twice the bottom-end energy: the
payload's support satisfies the regular contact condition at every original atom, hence local
energy conservation, hence the top-end and bottom-end energies agree; empty ends are counted
on both sides. -/
theorem endEnergy_le_two_bottomEnergy (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (nonzero : coveredPlusPayload p hd two f0 finite input raw ≠ 0) :
    (∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2) ≤
      2 * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2 := by
  let M := source.molecule.data.incidence
  have hpath : M.LinePathWellFormed := source.molecule.wellFormed.linePathWellFormed
  have localEnergy : ∀ atom : M.Atom,
      ‖(raw.1 ((input.presentations atom).bottomEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(raw.1 ((input.presentations atom).bottomEdgeAtSlot 1)).2‖ ^ 2 =
        ‖(raw.1 ((input.presentations atom).topEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(raw.1 ((input.presentations atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
    intro atom
    exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact (input.presentations atom)
      p.epsilon raw
      (Section92ActualCoveredPlusVelocityPropagation.coveredPlusPayload_ne_zero_regularContact
        p hd two f0 finite input raw nonzero atom)
  have top : (∑ edge ∈ M.topEndEdges, ‖(raw.1 edge).2‖ ^ 2) =
      ∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2 :=
    ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy M hpath
      input.presentations (fun edge => (raw.1 edge).2) localEnergy
  have ends : (∑ edge ∈ M.bottomEndEdges ∪ M.topEndEdges, ‖(raw.1 edge).2‖ ^ 2) +
      ∑ edge ∈ M.bottomEndEdges ∩ M.topEndEdges, ‖(raw.1 edge).2‖ ^ 2 =
      (∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2) +
        ∑ edge ∈ M.topEndEdges, ‖(raw.1 edge).2‖ ^ 2 :=
    Finset.sum_union_inter
  rw [M.bottomEndEdges_union_topEndEdges hpath, M.bottomEndEdges_inter_topEndEdges hpath,
    top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(raw.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ edge ∈ M.endEdges, ‖(raw.1 edge).2‖ ^ 2) ≤
    2 * ∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
  linarith

/-- **The dyadic end-radius majorant on the cap ((9.68)).** On the velocity cap, the full
payload of weight `βfull` is at most the dyadic sum, over all end-labelled indices `n`, of the
Gaussian weight `∏_e e^{-(reserve/8)·4^{n_e}}` times the capped payload of weight `β` at the
radii `X_e = 2^{n_e}`, provided `βfull + 5·reserve ≤ β`. -/
theorem capped_full_le_tsum_dyadic (input : QualifiedSourceInput source family d p.epsilon)
    (Cv beta betaFull reserve : ℝ) (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (velocityCapSet (source := source) (d := d) p Cv).indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) raw ≤
      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ, dyadicEndWeight reserve n *
        cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta raw := by
  by_cases cap : raw ∈ velocityCapSet (source := source) (d := d) p Cv
  · rw [Set.indicator_of_mem cap]
    by_cases zero : coveredPlusPayload p hd two f0 finite input raw = 0
    · have vanish : coveredWeightedPlusPayload p hd two f0 finite input betaFull raw = 0 := by
        simp only [coveredWeightedPlusPayload, zero, zero_mul]
      rw [vanish]
      exact bot_le
    · have energy := endEnergy_le_two_bottomEnergy p hd two f0 finite input raw zero
      have bottomNonnegative : 0 ≤
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have weight : ENNReal.ofReal (Real.exp ((betaFull / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) ≤
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(reserve / 2) *
              ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have endReserve := mul_le_mul_of_nonneg_left energy
          (by positivity : (0 : ℝ) ≤ reserve / 2)
        have room := mul_le_mul_of_nonneg_right
          (show reserve ≤ (beta - betaFull) / 5 by linarith) bottomNonnegative
        linarith
      have dyadic := ActualEndDyadicGaussian.allEndGaussian_le_tsum_dyadicFamily
        source.molecule.data.incidence (fun edge => (raw.1 edge).2) reservePositive reserveUpper
      have shells : ∀ n : ↥source.molecule.data.incidence.endEdges → ℕ,
          (∏ edge : ↥source.molecule.data.incidence.endEdges,
            {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)}.indicator
              (fun _ => ENNReal.ofReal
                (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ (n edge)) ^ 2)))
              ‖(raw.1 edge.val).2‖) *
            coveredWeightedPlusPayload p hd two f0 finite input beta raw =
          dyadicEndWeight reserve n *
            cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta raw := by
        intro n
        by_cases inside : raw ∈ endRadiusSet (source := source) (d := d) (dyadicEndRadius n)
        · have product : (∏ edge : ↥source.molecule.data.incidence.endEdges,
              {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)}.indicator
                (fun _ => ENNReal.ofReal
                  (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ (n edge)) ^ 2)))
                ‖(raw.1 edge.val).2‖) = dyadicEndWeight reserve n := by
            unfold dyadicEndWeight
            apply Finset.prod_congr rfl
            intro edge _
            have member : ‖(raw.1 edge.val).2‖ ∈ {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)} :=
              inside edge
            rw [Set.indicator_of_mem member]
            rfl
          rw [product]
          unfold cappedPayload
          rw [Set.indicator_of_mem inside, Set.indicator_of_mem cap]
        · have outsideSome : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(raw.1 edge.1).2‖ ≤ dyadicEndRadius n edge := inside
          obtain ⟨edge, outside⟩ := not_forall.mp outsideSome
          have nonmember : ‖(raw.1 edge.val).2‖ ∉ {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)} := outside
          have product : (∏ edge : ↥source.molecule.data.incidence.endEdges,
              {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)}.indicator
                (fun _ => ENNReal.ofReal
                  (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ (n edge)) ^ 2)))
                ‖(raw.1 edge.val).2‖) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ edge) (Set.indicator_of_notMem nonmember _)
          rw [product, zero_mul]
          unfold cappedPayload
          rw [Set.indicator_of_notMem inside, mul_zero]
      calc
        coveredWeightedPlusPayload p hd two f0 finite input betaFull raw =
            coveredPlusPayload p hd two f0 finite input raw *
              ENNReal.ofReal (Real.exp ((betaFull / 5) *
                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                  ‖(raw.1 edge).2‖ ^ 2)) := rfl
        _ ≤ coveredPlusPayload p hd two f0 finite input raw *
            (ENNReal.ofReal (Real.exp ((beta / 5) *
              ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) *
              ENNReal.ofReal (Real.exp (-(reserve / 2) *
                ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2))) :=
          mul_le_mul_right weight _
        _ = coveredWeightedPlusPayload p hd two f0 finite input beta raw *
            ENNReal.ofReal (Real.exp (-(reserve / 2) *
              ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) := by
          rw [← mul_assoc]
          rfl
        _ ≤ coveredWeightedPlusPayload p hd two f0 finite input beta raw *
            ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
              ∏ edge : ↥source.molecule.data.incidence.endEdges,
                {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)}.indicator
                  (fun _ => ENNReal.ofReal
                    (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ (n edge)) ^ 2)))
                  ‖(raw.1 edge.val).2‖ :=
          mul_le_mul_right dyadic _
        _ = ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
              (∏ edge : ↥source.molecule.data.incidence.endEdges,
                {x : ℝ | x ≤ (2 : ℝ) ^ (n edge)}.indicator
                  (fun _ => ENNReal.ofReal
                    (Real.exp (-(reserve / 8) * ((2 : ℝ) ^ (n edge)) ^ 2)))
                  ‖(raw.1 edge.val).2‖) *
              coveredWeightedPlusPayload p hd two f0 finite input beta raw := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun n => mul_comm _ _
        _ = _ := tsum_congr shells
  · rw [Set.indicator_of_notMem cap]
    exact bot_le

/-- **The velocity tail keeps the reserve.** Beyond the cap some edge velocity, hence the
bottom energy, exceeds the cap, so the full payload of weight `βfull` is at most
`exp (-reserve · (|log ε|^Cv)²)` times the payload of weight `β` there. -/
theorem tail_full_le_reserve (input : QualifiedSourceInput source family d p.epsilon)
    (Cv beta betaFull reserve : ℝ) (reserveNonnegative : 0 ≤ reserve)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) raw ≤
      ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
        (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p hd two f0 finite input beta) raw := by
  by_cases tail : raw ∈ (velocityCapSet (source := source) (d := d) p Cv)ᶜ
  · rw [Set.indicator_of_mem tail, Set.indicator_of_mem tail]
    by_cases zero : coveredPlusPayload p hd two f0 finite input raw = 0
    · have vanish : coveredWeightedPlusPayload p hd two f0 finite input betaFull raw = 0 := by
        simp only [coveredWeightedPlusPayload, zero, zero_mul]
      rw [vanish]
      exact bot_le
    · have contact : ∀ atom : source.molecule.data.incidence.Atom,
          raw ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon :=
        fun atom =>
          Section92ActualCoveredPlusVelocityPropagation.coveredPlusPayload_ne_zero_regularContact
            p hd two f0 finite input raw zero atom
      have notCap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
          ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := tail
      obtain ⟨edge, notLe⟩ := not_forall.mp notCap
      have large : |Real.log p.epsilon| ^ Cv < ‖(raw.1 edge).2‖ := not_le.mp notLe
      have bound := Section92ActualCoveredPlusVelocityPropagation.edge_velocity_energy_le_bottom_sum
        p input raw contact edge
      have capNonnegative : 0 ≤ |Real.log p.epsilon| ^ Cv := Real.rpow_nonneg (abs_nonneg _) _
      have capSquare : (|Real.log p.epsilon| ^ Cv) ^ 2 ≤
          ∑ bottom ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 bottom).2‖ ^ 2 :=
        (pow_le_pow_left₀ capNonnegative large.le 2).trans bound
      have bottomNonnegative : 0 ≤
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have weight : ENNReal.ofReal (Real.exp ((betaFull / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) ≤
          ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            ENNReal.ofReal (Real.exp ((beta / 5) *
              ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have capReserve := mul_le_mul_of_nonneg_left capSquare reserveNonnegative
        have room := mul_le_mul_of_nonneg_right
          (show reserve ≤ (beta - betaFull) / 5 by linarith) bottomNonnegative
        linarith
      calc
        coveredWeightedPlusPayload p hd two f0 finite input betaFull raw =
            coveredPlusPayload p hd two f0 finite input raw *
              ENNReal.ofReal (Real.exp ((betaFull / 5) *
                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                  ‖(raw.1 edge).2‖ ^ 2)) := rfl
        _ ≤ coveredPlusPayload p hd two f0 finite input raw *
            (ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
              ENNReal.ofReal (Real.exp ((beta / 5) *
                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                  ‖(raw.1 edge).2‖ ^ 2))) :=
          mul_le_mul_right weight _
        _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            coveredWeightedPlusPayload p hd two f0 finite input beta raw := by
          rw [mul_left_comm]
          rfl
  · rw [Set.indicator_of_notMem tail]
    exact bot_le

/-- The velocity tail integral keeps the reserve: `tail(W_{βfull}) ≤ e^{-reserve·|log ε|^{2Cv}}
· tail(W_β)`, for every measure. -/
theorem tail_integral_le_reserve (input : QualifiedSourceInput source family d p.epsilon)
    (Cv beta betaFull reserve : ℝ) (reserveNonnegative : 0 ≤ reserve)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (μ : Measure (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)) :
    (∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ) ≤
      ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
        ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p hd two f0 finite input beta) state ∂μ :=
  (lintegral_mono fun state => tail_full_le_reserve p hd two f0 finite input Cv beta betaFull
    reserve reserveNonnegative reserveRoom state).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- **The dyadic summation of a capped word bound (p. 88–90).** For any measure, any
normalizing factor and any per-leaf bound of the capped payload at every end radius `X ≥ 1`
with the radius product `∏_e X_e^d`, the normalized integral of the FULL payload of weight
`βfull` is at most the same leaf sum with `∏_e X_e^d` replaced by
`endDyadicConstant d reserve ^ #endEdges`, plus the normalized velocity tail. -/
theorem full_le_dyadic_capped_sum (input : QualifiedSourceInput source family d p.epsilon)
    (Cv beta betaFull reserve : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (μ : Measure (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence))
    (factor : ℝ≥0∞) {ι : Type*} [Fintype ι] (A V S : ι → ℝ≥0∞) (G : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ G i)
    (capped : ∀ X : ↥source.molecule.data.incidence.endEdges → ℝ, (∀ edge, 1 ≤ X edge) →
      factor * ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state ∂μ ≤
        ∑ i, A i * ENNReal.ofReal (G i *
          ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) * V i * S i) :
    factor * ∫⁻ state, coveredWeightedPlusPayload p hd two f0 finite input betaFull state ∂μ ≤
      ∑ i, A i * ENNReal.ofReal (G i) *
          endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
          V i * S i +
        factor * ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ := by
  have measurableFull := measurable_weightedPayload p hd two f0 finite input betaFull beta q ell
    before highest
  have measurableCapped : ∀ n : ↥source.molecule.data.incidence.endEdges → ℕ,
      Measurable (cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta) :=
    fun n => measurable_cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta q ell
      before highest
  have split : (∫⁻ state, coveredWeightedPlusPayload p hd two f0 finite input betaFull state ∂μ) =
      (∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv).indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ) +
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ := by
    rw [← lintegral_add_left (measurableFull.indicator (measurableSet_velocityCapSet p Cv))]
    apply lintegral_congr
    intro state
    exact (congrFun (Set.indicator_self_add_compl
      (velocityCapSet (source := source) (d := d) p Cv)
      (coveredWeightedPlusPayload p hd two f0 finite input betaFull)) state).symm
  have cappedPart : (∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv).indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ) ≤
      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ, dyadicEndWeight reserve n *
        ∫⁻ state, cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta state ∂μ := by
    calc
      _ ≤ ∫⁻ state, ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
            dyadicEndWeight reserve n *
              cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta state ∂μ :=
        lintegral_mono fun state => capped_full_le_tsum_dyadic p hd two f0 finite input Cv beta
          betaFull reserve reservePositive reserveUpper reserveRoom state
      _ = ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
            ∫⁻ state, dyadicEndWeight reserve n *
              cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta state ∂μ :=
        lintegral_tsum fun n => (measurable_const.mul (measurableCapped n)).aemeasurable
      _ = _ := tsum_congr fun n => lintegral_const_mul _ (measurableCapped n)
  have shell : ∀ n : ↥source.molecule.data.incidence.endEdges → ℕ,
      factor * ∫⁻ state, cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta
          state ∂μ ≤
        ∑ i, A i * ENNReal.ofReal (G i) *
          (∏ edge : ↥source.molecule.data.incidence.endEdges,
            ENNReal.ofReal (dyadicEndRadius n edge ^ d)) * V i * S i := by
    intro n
    refine (capped (dyadicEndRadius n) fun edge => one_le_pow₀ (by norm_num)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (nonnegative i),
      ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (f := fun edge => dyadicEndRadius n edge ^ d)
        fun edge _ => pow_nonneg (pow_nonneg zero_le_two _) d]
    ring
  calc
    factor * ∫⁻ state, coveredWeightedPlusPayload p hd two f0 finite input betaFull state ∂μ =
        factor * (∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv).indicator
          (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ) +
        factor * ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ := by
      rw [split, mul_add]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      calc
        factor * (∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv).indicator
            (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state ∂μ) ≤
            factor * ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
              dyadicEndWeight reserve n * ∫⁻ state,
                cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta state ∂μ :=
          mul_le_mul_right cappedPart _
        _ = ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
              dyadicEndWeight reserve n * (factor * ∫⁻ state,
                cappedPayload p hd two f0 finite input (dyadicEndRadius n) Cv beta state ∂μ) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun n => mul_left_comm _ _ _
        _ ≤ ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
              dyadicEndWeight reserve n * ∑ i, A i * ENNReal.ofReal (G i) *
                (∏ edge : ↥source.molecule.data.incidence.endEdges,
                  ENNReal.ofReal (dyadicEndRadius n edge ^ d)) * V i * S i :=
          ENNReal.tsum_le_tsum fun n => mul_le_mul_right (shell n) _
        _ = ∑ i, A i * ENNReal.ofReal (G i) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              V i * S i := by
          simp_rw [Finset.mul_sum]
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          apply Finset.sum_congr rfl
          intro i _
          have regroup : ∀ n : ↥source.molecule.data.incidence.endEdges → ℕ,
              dyadicEndWeight reserve n * (A i * ENNReal.ofReal (G i) *
                (∏ edge : ↥source.molecule.data.incidence.endEdges,
                  ENNReal.ofReal (dyadicEndRadius n edge ^ d)) * V i * S i) =
              (A i * ENNReal.ofReal (G i) * V i * S i) * (dyadicEndWeight reserve n *
                ∏ edge : ↥source.molecule.data.incidence.endEdges,
                  ENNReal.ofReal (dyadicEndRadius n edge ^ d)) := fun n => by ring
          rw [tsum_congr regroup, ENNReal.tsum_mul_left,
            tsum_dyadicEndWeight_mul_radius_pow source.molecule.data.incidence d reserve]
          ring

end Payload

/-! ## The assembly -/

section Assembly

variable {d : ℕ}

/-- **The (9.75) word-rate assembly on the full covered payload from given word-sector bounds,
for every output.** One epsilon threshold (the capped assembly's) is chosen before all
parameters, sources and physical times; the SAME full-speed `B` pays every omitted clock domain
once. For every output, every per-leaf selection and `noTwo`, under (9.23) on GAIN's goodness
restriction, and for every per-leaf finite constant `Csec` with its word-sector bound at every
lattice label, choice, orientation, schedule and angle (the hypotheses of
`exists_actual_word_975_capped_assembly_of_sectorB`, at the cap `Cv`), the normalized original
integral of the FULL covered weighted payload of weight `βfull` (no radius sector, no velocity
cap) is bounded by the literal leaf sum with the radius product `∏_e X_e^d` replaced by
`endDyadicConstant d reserve ^ #endEdges`, plus the normalized velocity tail beyond the cap.
The reserve condition `βfull + 5·reserve ≤ β` leaves the dyadic Gaussian reserve; `βfull = 0`
is the plain payload (`coveredPlusPayload_le_weighted`). -/
theorem exists_actual_word_full_assembly_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma betaFull reserve : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq alpha
                  Cv) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
                (coveredWeightedPlusPayload p dimension two f0 finite input betaFull) state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon := by
  obtain ⟨epsilon0, positive, assembly⟩ :=
    Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assembly_of_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound Csec finiteSec sector sourceSchedule
  exact full_le_dyadic_capped_sum p dimension two f0 finite input Cv beta betaFull reserve q ell
    before highest reservePositive reserveUpper reserveRoom
    (sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor
      d source.molecule.data.incidence p.epsilon))
    (fun leaf : Leaf output.word => ENNReal.ofReal B * Csec leaf)
    (fun leaf : Leaf output.word =>
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
        input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)))
    (fun leaf : Leaf output.word =>
      (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
        collisionSphereMeasure d)) Set.univ)
    (fun leaf : Leaf output.word =>
      ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
        |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
          ((Finset.univ \ selectedTerminalComponentsB
            (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)))
    (fun leaf => by positivity)
    (fun X one => perOutput output select noTwo separated tau_same q ell before highest T horizon
      Bq BqNonnegative solutionBound Csec finiteSec sector sourceSchedule X one)

/-- **The full assembly with the velocity tail absorbed into `ε^N`.** The same as
`exists_actual_word_full_assembly_of_sectorB`, for `Cv ≥ 1` and any `N` fixed before the
threshold: the velocity tail of the full payload of weight `βfull` is at most `ε^N` times the
normalized velocity tail of the payload of weight `β`. The threshold additionally contains
`exp (-max 1 (N / reserve))`. -/
theorem exists_actual_word_full_assembly_absorbed_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma betaFull reserve : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta) (cvOne : 1 ≤ Cv) (N : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq alpha
                  Cv) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (p.epsilon ^ N) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                  d source.molecule.data.incidence p.epsilon) *
                ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
                  (coveredWeightedPlusPayload p dimension two f0 finite input beta) state
                  ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                    p.epsilon) := by
  obtain ⟨epsilon0, positive, main⟩ := exists_actual_word_full_assembly_of_sectorB
    layers Gamma Delta Cv beta gamma betaFull reserve dimension betaPositive gammaPositive
      gammaUpper gammaReserve reservePositive reserveUpper reserveRoom
  refine ⟨min epsilon0 (Real.exp (-max 1 ((N : ℝ) / reserve))),
    lt_min positive (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := main p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _)) two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound Csec finiteSec sector sourceSchedule
  have full := perOutput output select noTwo separated tau_same q ell before highest T horizon
    Bq BqNonnegative solutionBound Csec finiteSec sector sourceSchedule
  have factorBound := tail_factor_le_epsilon_pow reservePositive cvOne N p.epsilon_positive
    (small.trans (min_le_right _ _))
  have tailBound := tail_integral_le_reserve p dimension two f0 finite input Cv beta betaFull
    reserve reservePositive.le reserveRoom
    (sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
  refine full.trans (add_le_add le_rfl ?_)
  calc
    ENNReal.ofReal (definition73AssociatedEpsilonFactor
          d source.molecule.data.incidence p.epsilon) *
        ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p dimension two f0 finite input betaFull) state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
            p.epsilon ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor
          d source.molecule.data.incidence p.epsilon) *
          (ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p dimension two f0 finite input beta) state
              ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) :=
      mul_le_mul_right tailBound _
    _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor
              d source.molecule.data.incidence p.epsilon) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p dimension two f0 finite input beta) state
              ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) :=
      mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal factorBound) _

/-- **The (9.75) word-rate assembly on the full covered payload, for every output**, from the
literal extended fold (`exists_actual_word_975_capped_assemblyB`): the leaf constant is the
fold's finite `Cf leaf`, constructed after the solution bound; one epsilon threshold (the capped
assembly's, which contains the Case 3 and leaf-kernel thresholds) precedes all parameters, and
the physical layer width lies in the range paid by the clock bound. The full payload of weight
`βfull` with `βfull + 5·reserve ≤ β` is bounded by the leaf sum with
`endDyadicConstant d reserve ^ #endEdges` in place of the radius product, plus the normalized
velocity tail beyond the cap. -/
theorem exists_actual_word_full_assemblyB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma betaFull reserve : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ Cf : Leaf output.word → ℝ≥0∞, (∀ leaf, Cf leaf ≠ ⊤) ∧
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Cf leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
                (coveredWeightedPlusPayload p dimension two f0 finite input betaFull) state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon := by
  obtain ⟨epsilon0, positive, assembly⟩ :=
    Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assemblyB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound
  obtain ⟨Cf, finiteCf, capped⟩ := perOutput output select noTwo separated tau_same tauRange
    q ell before highest T horizon Bq BqNonnegative solutionBound
  refine ⟨Cf, finiteCf, ?_⟩
  intro sourceSchedule
  exact full_le_dyadic_capped_sum p dimension two f0 finite input Cv beta betaFull reserve q ell
    before highest reservePositive reserveUpper reserveRoom
    (sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor
      d source.molecule.data.incidence p.epsilon))
    (fun leaf : Leaf output.word => ENNReal.ofReal B * Cf leaf)
    (fun leaf : Leaf output.word =>
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
        input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)))
    (fun leaf : Leaf output.word =>
      (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
        collisionSphereMeasure d)) Set.univ)
    (fun leaf : Leaf output.word =>
      ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
        |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
          ((Finset.univ \ selectedTerminalComponentsB
            (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)))
    (fun leaf => by positivity)
    (fun X one => capped sourceSchedule X one)

end Assembly

end

end Boltzmann.Estimates.Section92ActualCoveredWordFullAssemblyB
