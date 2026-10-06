module

public import Boltzmann.Estimates.Section92TruncationMemberFacts
public import Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB
public import Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius

/-!
# The four readings of the source facts in the per-leaf (9.81) engine

Locked arXiv:2408.07818v3: Definition 3.20(1c) (printed p. 31), the radius of the
PLUS line tube, Proposition 9.8 (pp. 90–94) and the remark of Section 15 that the
Section 9.2 analysis applies to `F^trc.err` "with slightly worse constants".

The per-leaf (9.81) engine of Section 9.2 reads its source membership
`ExactIsFRepresentative ∨ ExactIsFErrorRepresentativeBounded` at four places. Each
reading is restated here on `PerLeafSourceFacts`
(`Section92TruncationMemberFacts`), which also holds for the truncation-error family:

* C1 `canonicalUnpaid_bounds_of_facts`: the bottom initial-link forest excludes
  diagonal links, so twice the canonical deficit is at most the good count and `ρ`
  (`Section92ActualLinkEmptyMatchingB.canonicalUnpaid_bounds_of_member`);
* C2 `ellHi_le_of_facts`: the highest layer is at most the layer count
  (`Section92ActualLinkInputsB.ellHi_le_of_memberB`);
* C3 `exists_uniform_original_plus_log_tube_radius_facts`: the logarithmic radius of
  the original PLUS line tube, with the UNCHANGED exponent
  `originalPlusLogTubeExponent d L Cv`
  (`Section92ActualOriginalPlusLogTubeRadius.exists_uniform_original_plus_log_tube_radius`);
* C4 `wideFamily_fixedWidth_common_prefactor`: the common Gaussian/projected-clock
  prefactor of Proposition 9.8 for the wide envelope
  (`Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor`). The
  envelope recollision cap is `2 Γ`, so the constant `A = c (1 + 8 Γ)` becomes
  `c (1 + 8 (2 Γ))` (in `C = exp (64 A^3) c` and in the threshold, whose first
  entry becomes `2 Γ + 2`); the log exponent `K = 2 ((10 d)^2)^L (10 d) + 3` is
  UNCHANGED (`wide_local_cap_le_log_power`: `(3 Λ + 1)^2 (1 + 2 Γ) + 3 Λ + 1 ≤ q^K`
  once `q = |log ε| ≥ 6`, which the threshold forces).

## Nonclaims

No per-leaf, leaf-sum or rate statement is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92TruncationMemberFacts

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Kinetic
open scoped ENNReal BigOperators

open private radius_le_log_power from Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius

noncomputable section

/-! ## C1: the canonical deficit -/

section Unpaid

open Boltzmann.Combinatorics Boltzmann.Molecule.RawIncidence
open Proposition97Qualified
open Section92ActualLinkEmptyLedgerB Section92ActualLinkDeficitAbsorptionB
open Section92ActualLinkEmptyMatchingB
open MixedFixedRootComposition.Blocks

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **C1: the canonical deficit bounds from the facts**: the bottom initial-link
forest excludes diagonal links, so twice the canonical deficit of every leaf is at
most the good count and at most `ρ`. -/
theorem canonicalUnpaid_bounds_of_facts (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {parameters : MoleculeData.Definition320Parameters}
    (facts : PerLeafSourceFacts parameters source) :
    2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf ∧
      2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho := by
  have noDiagonal := target_not_isDiag output leaf
    (fun link => not_isDiag_of_isForest_bottom _ _ facts.clauseC.2 link)
  exact ⟨two_mul_canonicalUnpaid_le_goodCount output leaf noDiagonal,
    two_mul_canonicalUnpaid_le_rho output leaf noDiagonal⟩

end Unpaid

/-! ## C2: the highest layer -/

/-- **C2: the top layer of a source with the facts is at most the layer count.** -/
theorem ellHi_le_of_facts (p : Proposition325Parameters)
    (capLayer : PositiveCumulantLayerIndex p.L) (source : InitialGainMolecule)
    (facts : PerLeafSourceFacts (p.fParameters capLayer) source) :
    source.molecule.data.layers.bounds.ellHi ≤ p.L := by
  rw [facts.highest]
  exact (Finset.mem_Icc.mp capLayer.2).2

/-! ## C3: the logarithmic radius of the original PLUS line tube -/

section Radius

open ActualOriginalClockHorizon Section6InitialGainSourceSize
open Section92ActualOriginalPlusLogTubeRadius

/-- **C3: one original-parameter threshold supplies the log radius of the original
PLUS line tube for every source with the facts**, uniformly over every physical tau
and every line, with the unchanged exponent `originalPlusLogTubeExponent d L Cv`.
The proof of `exists_uniform_original_plus_log_tube_radius`, the carrier caps being
read from the facts. -/
theorem exists_uniform_original_plus_log_tube_radius_facts
    (d L Gamma : ℕ) (T Cv : ℝ) (dimension : 1 ≤ d) :
    ∃ threshold : ℝ, 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ threshold → (parameters.finalTime : ℝ) ≤ T →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule),
          PerLeafSourceFacts (parameters.fParameters ell) decorated →
          ∀ (hpath : decorated.molecule.data.incidence.LinePathWellFormed)
            (line : decorated.molecule.data.incidence.Line),
            originalLineTubeRadius d decorated.molecule.data hpath parameters.tau
              (|Real.log parameters.epsilon| ^ Cv) line ≤
                |Real.log parameters.epsilon| ^ originalPlusLogTubeExponent d L Cv := by
  let bound : ℝ := max ((Gamma : ℝ) + 2) (Real.sqrt (d : ℝ) + 3 * T)
  have boundNonneg : 0 ≤ bound :=
    (by positivity : (0 : ℝ) ≤ (Gamma : ℝ) + 2).trans (le_max_left _ _)
  refine ⟨Real.exp (-bound), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr boundNonneg), ?_⟩
  intro parameters dimensionEq layersEq gammaEq epsilonSmall finalTime ell decorated facts hpath
    line
  let q := |Real.log parameters.epsilon|
  let data := decorated.molecule.data
  have logarithm : bound ≤ q := by
    have upper : Real.log parameters.epsilon ≤ -bound :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr epsilonSmall
    exact (by linarith : bound ≤ -Real.log parameters.epsilon).trans (neg_le_abs _)
  have gammaLarge : (Gamma : ℝ) + 2 ≤ q := (le_max_left _ _).trans logarithm
  have one : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| := by
    simpa only [gammaEq, q] using gammaLarge
  have raw : data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound ∧
      data.layers.bounds.ellHi = ell.1 :=
    ⟨facts.atoms, facts.highest⟩
  have caps := naturalCaps_logBounds parameters
    (by simpa only [dimensionEq] using dimension) small ell
  have atomBound : (data.incidence.atomCount : ℝ) ≤
      q ^ parameters.proposition104SizeExponent := (Nat.cast_le.mpr raw.1).trans caps.2
  have horizon : originalClockHorizon data parameters.tau ≤ T := by
    unfold originalClockHorizon
    rw [raw.2]
    exact (mul_le_mul_of_nonneg_right
      (show (ell.1 : ℝ) ≤ (parameters.L : ℝ) by
        exact_mod_cast (Finset.mem_Icc.mp ell.2).2)
      (NNReal.coe_nonneg parameters.tau.1)).trans (by
        simpa only [Proposition325Parameters.finalTime, Proposition325Parameters.layerTime,
          NNReal.coe_mul, NNReal.coe_natCast] using finalTime)
  have sizeEq : parameters.proposition104SizeExponent =
      L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 := by
    simp only [Proposition325Parameters.proposition104SizeExponent,
      Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent,
      dimensionEq, layersEq]
  have radius := radius_le_log_power d data hpath parameters.tau line q T Cv
    parameters.proposition104SizeExponent one ((le_max_right _ _).trans logarithm)
    (by simpa only [Real.rpow_natCast] using atomBound) horizon
  simpa only [q, sizeEq, originalPlusLogTubeExponent] using radius

end Radius

/-! ## C4: the common prefactor of Proposition 9.8 for the wide envelope -/

/-- The wide local cap costs three additional fixed log powers:
`(3 Λ_k + 1)^2 (1 + 2 Γ) + (3 Λ_k + 1) ≤ |log ε|^(2 n + 3)` with
`n = ((10 d)^2)^L (10 d)`, once `Γ + 2 ≤ |log ε|` and `6 ≤ |log ε|`. -/
theorem wide_local_cap_le_log_power
    (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (six : 6 ≤ |Real.log parameters.epsilon|)
    {k : ℕ} (index : k ≤ parameters.L) :
    (((3 * parameters.Lambda k + 1) ^ 2 * (1 + 2 * parameters.Gamma) +
      (3 * parameters.Lambda k + 1) : ℕ) : ℝ) ≤
      |Real.log parameters.epsilon| ^
        (2 * (parameters.maximalLayerExponent * (10 * parameters.scaleDimension)) + 3) := by
  set q := |Real.log parameters.epsilon| with qDef
  set n := parameters.maximalLayerExponent * (10 * parameters.scaleDimension) with nDef
  have one : 1 ≤ q := by linarith
  have qNonneg : 0 ≤ q := by linarith
  have cap : (parameters.Lambda k : ℝ) ≤ q ^ n := by
    calc
      _ ≤ (parameters.A parameters.L : ℝ) ^ n := by
        exact_mod_cast parameters.Lambda_le_terminal_pow_maximalLayerExponent dimension index
      _ ≤ q ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _)
        parameters.A_terminal_cast_le_log n
  set Q := q ^ n with QDef
  have powerOne : 1 ≤ Q := one_le_pow₀ one
  have lambdaNonneg : (0 : ℝ) ≤ (parameters.Lambda k : ℝ) := Nat.cast_nonneg _
  have gammaNonneg : (0 : ℝ) ≤ (parameters.Gamma : ℝ) := Nat.cast_nonneg _
  have cluster : 3 * (parameters.Lambda k : ℝ) + 1 ≤ 4 * Q := by linarith
  have clusterNonneg : 0 ≤ 3 * (parameters.Lambda k : ℝ) + 1 := by linarith
  have gammaBound : 1 + 2 * (parameters.Gamma : ℝ) ≤ 2 * q := by linarith
  have square : (3 * (parameters.Lambda k : ℝ) + 1) ^ 2 ≤ (4 * Q) ^ 2 :=
    pow_le_pow_left₀ clusterNonneg cluster 2
  have product : (3 * (parameters.Lambda k : ℝ) + 1) ^ 2 * (1 + 2 * (parameters.Gamma : ℝ)) ≤
      (4 * Q) ^ 2 * (2 * q) :=
    mul_le_mul square gammaBound (by positivity) (by positivity)
  have QLeSquare : Q ≤ Q ^ 2 * q := by nlinarith
  have linear : 3 * (parameters.Lambda k : ℝ) + 1 ≤ 4 * (Q ^ 2 * q) := by nlinarith
  have qSquare : 36 ≤ q ^ 2 := by nlinarith
  have QSquareNonneg : 0 ≤ Q ^ 2 * q := by positivity
  calc
    _ = (3 * (parameters.Lambda k : ℝ) + 1) ^ 2 * (1 + 2 * (parameters.Gamma : ℝ)) +
        (3 * (parameters.Lambda k : ℝ) + 1) := by push_cast; ring
    _ ≤ (4 * Q) ^ 2 * (2 * q) + 4 * (Q ^ 2 * q) := add_le_add product linear
    _ = 36 * (Q ^ 2 * q) := by ring
    _ ≤ q ^ 2 * (Q ^ 2 * q) := mul_le_mul_of_nonneg_right qSquare QSquareNonneg
    _ = q ^ (2 * n + 3) := by
      rw [QDef]
      ring

/-- **C4: one common Gaussian/projected-clock prefactor on every source with the
facts**, with constants and a fixed-tau threshold preceding that source, epsilon,
velocities, gamma and omitted atom set. The proof of
`Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor` with the wide
envelope in place of the strict one: the constant is `A = c (1 + 8 (2 Γ))`, the
threshold's first entry is `2 Γ + 2`, and the log exponent `K` is unchanged. -/
theorem wideFamily_fixedWidth_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max (((2 * Gamma : ℕ) : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          PerLeafSourceFacts (parameters.fParameters ell) source →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ velocity : source.molecule.data.incidence.Edge → Velocity d,
                (∀ edge, ‖velocity edge‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                    ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                    ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                      ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
                (∀ atom : source.molecule.data.incidence.Atom,
                  source.molecule.data.incidence.atomKind atom = .O →
                  ∀ slot : Fin 2, velocity ((presentations atom).bottomEdgeAtSlot slot) =
                    velocity ((presentations atom).topEdgeAtSlot slot)) →
                (∏ atom : source.molecule.data.incidence.Atom,
                  (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
                  B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                    ‖velocity edge‖ ^ 2)) ∧
              ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have cFour : 4 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := mul_nonneg (zero_le_one.trans cOne) (by positivity)
  have aFour : 4 ≤ A := by
    have gammaPart : (1 : ℝ) ≤ 1 + 8 * ((2 * Gamma : ℕ) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (2 * Gamma)
      linarith
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ)) :=
        mul_le_mul cFour gammaPart zero_le_one (zero_le_one.trans cOne)
  have expOne : 1 ≤ Real.exp (64 * A ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _))
  have kNonnegative : 0 ≤ K := Nat.cast_nonneg _
  dsimp only
  refine ⟨one_le_mul_of_one_le_of_one_le expOne cOne,
    (by have := le_max_right (max 0 Cv + 2) (K + 1); linarith), Real.exp_pos _, ?_⟩
  intro parameters dimensionEq layersEq gammaEq epsilonSmall ell source facts
    presentations gamma gammaLower gammaUpper
  have lowest : source.molecule.data.layers.bounds.ellLo = 1 := facts.lowest
  have highest : source.molecule.data.layers.bounds.ellHi = ell.1 := facts.highest
  have clauseC : source.molecule.data.ExactDefinition320ClauseC source.molecule.wellFormed :=
    facts.clauseC
  let L := |Real.log parameters.epsilon|
  let auxiliary := wideEnvelope (parameters.fParameters ell)
  have epsilonPositive := parameters.epsilon_positive
  have logarithm : Real.log parameters.epsilon ≤
      -max (((2 * Gamma : ℕ) : ℝ) + 2)
        (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹)) :=
    (Real.log_le_iff_le_exp epsilonPositive).mpr epsilonSmall
  have smallTwice : ((2 * Gamma : ℕ) : ℝ) + 2 ≤ L := by
    have lower := le_max_left (((2 * Gamma : ℕ) : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹))
    exact (by linarith : ((2 * Gamma : ℕ) : ℝ) + 2 ≤ -Real.log parameters.epsilon).trans
      (neg_le_abs _)
  have small : (Gamma : ℝ) + 2 ≤ L := by
    have cast : ((2 * Gamma : ℕ) : ℝ) = 2 * (Gamma : ℝ) := by push_cast; ring
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have coefficientLog : Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2) ≤ L := by
    have lower := (le_max_left (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
      (tau.1 : ℝ)⁻¹).trans ((le_max_right 3 _).trans (le_max_right
        (((2 * Gamma : ℕ) : ℝ) + 2) _))
    exact (by linarith : Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2) ≤
      -Real.log parameters.epsilon).trans (neg_le_abs _)
  have six : 6 ≤ L := by
    have layersOne : (1 : ℝ) ≤ (layers : ℝ) := by
      rw [← layersEq]
      exact_mod_cast parameters.L_positive
    have cube : (512 : ℝ) ≤ (2 * A) ^ 3 := by
      have : (8 : ℝ) ≤ 2 * A := by linarith
      calc (512 : ℝ) = 8 ^ 3 := by norm_num
        _ ≤ (2 * A) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
    have sq : (4 : ℝ) ≤ (2 * (layers : ℝ)) ^ 2 := by nlinarith
    have exponent : (5 : ℝ) ≤ (2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2 := by nlinarith
    have expBound := Real.add_one_le_exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)
    linarith
  have clockSmall : parameters.epsilon ≤ Real.exp
      (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹)) := by
    apply (Real.log_le_iff_le_exp epsilonPositive).mp
    have lower := le_max_right (((2 * Gamma : ℕ) : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹))
    linarith
  have layerCount : Fintype.card (AtomLayer source.molecule.data.layers.bounds) ≤ layers := by
    change Fintype.card {n : ℕ // n ∈ Finset.Icc source.molecule.data.layers.bounds.ellLo
      source.molecule.data.layers.bounds.ellHi} ≤ layers
    rw [Fintype.card_coe, Nat.card_Icc, lowest, highest]
    have ellBound := (Finset.mem_Icc.mp ell.2).2
    change ell.1 + 1 - 1 ≤ layers
    omega
  have threshold := ActualCrossingLogThreshold.original_crossing_and_width_le_log_of_small
    A (tau.1 : ℝ) parameters.epsilon aNonnegative
      (Fintype.card (AtomLayer source.molecule.data.layers.bounds)) layers layerCount
        epsilonPositive clockSmall
  have large : 3 ≤ L := threshold.1
  have lPositive : 0 < L := by linarith
  have oneLeL : 1 ≤ L := by linarith
  have gammaPositive : 0 < gamma := (inv_pos.mpr lPositive).trans_le gammaLower
  have clauseA : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      MoleculeData.ExactDefinition320ClauseAAt auxiliary source.molecule.data
        source.molecule.wellFormed layer := facts.clauseA
  have localCap (layer : AtomLayer source.molecule.data.layers.bounds) :
      ((auxiliary.clusterCap layer.1 ^ 2 * (1 + auxiliary.recollisionCap) +
        auxiliary.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K := by
    have layerBound : layer.1 ≤ parameters.L := by
      have upper := layer.le_upper
      have ellBound := (Finset.mem_Icc.mp ell.2).2
      omega
    have scalar := wide_local_cap_le_log_power parameters
      (by rw [dimensionEq]; omega) (by simpa only [gammaEq] using small)
      six layerBound
    simpa only [auxiliary, wideEnvelope, Proposition325Parameters.fParameters,
      Proposition325Parameters.maximalLayerExponent, dimensionEq, layersEq, K, L,
      Real.rpow_natCast] using scalar
  obtain ⟨B, bOne, velocities, clocks⟩ :=
    ActualRhoGammaLocalCapClock.exists_rho_gamma_local_cap_clock_prefactor
      source.molecule auxiliary clauseA clauseC presentations tau (L ^ Cv)
        (Real.rpow_nonneg lPositive.le Cv) gamma gammaPositive gammaUpper
  refine ⟨B, bOne, velocities d, ?_⟩
  intro omitted
  have estimate := clocks L K oneLeL kNonnegative localCap threshold.2.2 omitted
  let G := Real.exp ((2 * A) ^ 3 /
    (1 / (2 * (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ))) ^ 2)
  let scale := (Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)
  have scaleNonnegative : 0 ≤ scale := by
    dsimp only [scale]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg gamma)) (Real.exp_pos _).le)
        (zero_le_one.trans cOne)) (NNReal.coe_nonneg tau.1)
  have rhoBound : source.molecule.definition71Rho ≤ source.definition71Rho := by
    rw [source.definition71Rho_eq]
    omega
  have absorbed := ActualRhoLogAbsorption.residual_product_le_rho_omission_rpow
    L Cv K G source.molecule.definition71Rho source.molecule.definition71Rho
      source.definition71Rho omitted.card large (Real.exp_pos _).le threshold.2.1 rhoBound rhoBound
  have recollisionEq : auxiliary.recollisionCap = 2 * Gamma := by
    dsimp only [auxiliary, wideEnvelope, Proposition325Parameters.fParameters]
    rw [gammaEq]
  simp only [recollisionEq] at estimate
  calc
    _ ≤ ENNReal.ofReal ((1 + 2 * L ^ Cv) ^ source.molecule.definition71Rho *
        G ^ source.molecule.definition71Rho * scale ^ source.molecule.data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) := estimate
    _ = ENNReal.ofReal (scale ^ source.molecule.data.incidence.atomCount *
        ((1 + 2 * L ^ Cv) ^ source.molecule.definition71Rho *
          G ^ source.molecule.definition71Rho * L ^ ((K + 1) * (omitted.card : ℝ)))) := by
      congr 1
      ring
    _ ≤ ENNReal.ofReal (scale ^ source.molecule.data.incidence.atomCount *
        L ^ (max (max 0 Cv + 2) (K + 1) *
          ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left absorbed
        (pow_nonneg scaleNonnegative _))
    _ = _ := by
      dsimp only [scale, c, A, K, L]
      congr 3
      ring

end

end Boltzmann.Estimates.Section92TruncationMemberFacts
