module

public import Boltzmann.Estimates.ActualProposition98RealScale
public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Molecule.InitialGainErrorRepresentative

/-!
# The common P9.8 prefactor on the actual bounded error family

The exceptional top has a component with exactly Lambda clusters. A strict
auxiliary envelope adds one to the existing cluster cap; it changes neither
the original molecule nor its F-error qualification. Both original estimates
use one common B and the corrected physical rho, including isolated gains.

The constants precede the actual parameter record and its epsilon. The
threshold here is for a fixed positive tau and contains inverse tau. This
local result does not assert the uniform-in-final-time I1 or I4 contract.
The natural-cap source is kept explicitly; it is not identified with the
paper's real recurrence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ErrorProposition98

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

/-- A numerical envelope used only by the already proved local P9.8 factory.
Original particle and recollision caps are unchanged. -/
def strictClusterEnvelope (parameters : MoleculeData.Definition320Parameters) :
    MoleculeData.Definition320Parameters :=
  { parameters with clusterCap := fun k => parameters.clusterCap k + 1 }

/-- The actual error source supplies strict clause A for this auxiliary
envelope, including its saturated top component and all retained top caps. -/
theorem boundedError_strictClusterEnvelope_clauseA
    (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule)
    (member : source.ExactIsFErrorRepresentativeBounded parameters)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    MoleculeData.ExactDefinition320ClauseAAt (strictClusterEnvelope parameters)
      source.molecule.data source.molecule.wellFormed layer := by
  by_cases below : layer.1 < parameters.ell
  · obtain ⟨crossings, components, clusters⟩ := member.1.2.2.2.1 layer below
    refine ⟨crossings, ?_, ?_⟩
    · intro component
      change source.molecule.data.exactLayerComponentClusterNumber layer component <
        parameters.clusterCap layer.1 + 1
      exact (components component).trans (Nat.lt_succ_self _)
    · intro cluster
      obtain ⟨particles, recollisions⟩ := clusters cluster
      exact ⟨particles.trans (Nat.le_succ _), recollisions⟩
  · have upper := (Finset.mem_Icc.mp layer.2).2
    have highest : source.molecule.data.layers.bounds.ellHi = parameters.ell := member.1.2.1
    have value : layer.1 = parameters.ell := by omega
    have top : layer = source.molecule.data.layers.bounds.top :=
      Subtype.ext (show layer.1 = source.molecule.data.layers.bounds.ellHi by omega)
    change (source.molecule.data.layers.linesCrossingAt layer).card ≤
        parameters.particleCap layer.1 ∧
      (∀ component : source.molecule.data.ExactLayerComponent layer,
        source.molecule.data.exactLayerComponentClusterNumber layer component <
          parameters.clusterCap layer.1 + 1) ∧
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterParticleNumber layer cluster ≤
            parameters.clusterCap layer.1 + 1 ∧
          source.molecule.data.exactLayerClusterRecollisionNumber
            source.molecule.wellFormed layer cluster ≤ (parameters.recollisionCap : ℤ)
    rw [value, top]
    refine ⟨member.2.1, ?_, ?_⟩
    · intro component
      exact Nat.lt_succ_of_le (member.1.2.2.2.2.1.1 component)
    · intro cluster
      obtain ⟨particles, recollisions⟩ := member.2.2 cluster
      exact ⟨particles.trans (Nat.le_succ _), recollisions⟩

/-- The successor cap costs two additional fixed log powers. This is a
numerical source-cap bound, with no integral or velocity estimate assumed. -/
theorem natural_successor_local_cap_le_log_power
    (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    {k : ℕ} (index : k ≤ parameters.L) :
    (((parameters.Lambda k + 1) ^ 2 * (1 + parameters.Gamma) +
      (parameters.Lambda k + 1) : ℕ) : ℝ) ≤
      |Real.log parameters.epsilon| ^
        (2 * (parameters.maximalLayerExponent * (10 * parameters.scaleDimension)) + 3) := by
  let q := |Real.log parameters.epsilon|
  let n := parameters.maximalLayerExponent * (10 * parameters.scaleDimension)
  have large : 2 ≤ q := by
    dsimp only [q]
    have gammaNonnegative : 0 ≤ (parameters.Gamma : ℝ) := Nat.cast_nonneg _
    linarith
  have nonnegative : 0 ≤ q := by linarith
  have one : 1 ≤ q := by linarith
  have cap : (parameters.Lambda k : ℝ) ≤ q ^ n := by
    calc
      _ ≤ (parameters.A parameters.L : ℝ) ^ n := by
        exact_mod_cast parameters.Lambda_le_terminal_pow_maximalLayerExponent dimension index
      _ ≤ q ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _)
        parameters.A_terminal_cast_le_log n
  have powerOne : 1 ≤ q ^ n := one_le_pow₀ one
  have successorCap : ((parameters.Lambda k + 1 : ℕ) : ℝ) ≤ q ^ (n + 1) := by
    push_cast
    calc
      (parameters.Lambda k : ℝ) + 1 ≤ 2 * q ^ n := by linarith
      _ ≤ q ^ n * q := by nlinarith
      _ = q ^ (n + 1) := (pow_succ q n).symm
  have enlargedOne : 1 ≤ q ^ (n + 1) := one_le_pow₀ one
  have squareBound : ((parameters.Lambda k + 1 : ℕ) : ℝ) ^ 2 ≤
      (q ^ (n + 1)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) successorCap 2
  have linearBound : ((parameters.Lambda k + 1 : ℕ) : ℝ) ≤
      (q ^ (n + 1)) ^ 2 := successorCap.trans (by nlinarith)
  have multiplied := mul_le_mul_of_nonneg_right squareBound
    (by positivity : 0 ≤ 1 + (parameters.Gamma : ℝ))
  calc
    _ = ((parameters.Lambda k + 1 : ℕ) : ℝ) ^ 2 * (1 + (parameters.Gamma : ℝ)) +
        ((parameters.Lambda k + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (q ^ (n + 1)) ^ 2 * ((parameters.Gamma : ℝ) + 2) := by nlinarith
    _ ≤ (q ^ (n + 1)) ^ 2 * q :=
      mul_le_mul_of_nonneg_left small (sq_nonneg _)
    _ = q ^ (2 * n + 3) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega

/-- The same unchanged source uses the successor envelope in either actual
family. Regular strict caps and bounded saturated error caps both suffice. -/
theorem naturalFamily_strictClusterEnvelope_clauseA
    (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule)
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    MoleculeData.ExactDefinition320ClauseAAt (strictClusterEnvelope parameters)
      source.molecule.data source.molecule.wellFormed layer := by
  rcases member with regular | error
  · obtain ⟨crossings, components, clusters⟩ := regular.2.2.2.1 layer
    refine ⟨crossings, ?_, ?_⟩
    · intro component
      exact (components component).trans (Nat.lt_succ_self _)
    · intro cluster
      obtain ⟨particles, recollisions⟩ := clusters cluster
      exact ⟨particles.trans (Nat.le_succ _), recollisions⟩
  · exact boundedError_strictClusterEnvelope_clauseA parameters source error layer

/-- One common Gaussian/projected-clock prefactor on the genuine bounded
F-error source, with constants and a fixed-tau threshold preceding that
source, epsilon, velocities, gamma and omitted atom set. -/
theorem naturalFamily_fixedWidth_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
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
  let A := c * (1 + 8 * (Gamma : ℝ))
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := mul_nonneg (zero_le_one.trans cOne) (by positivity)
  have expOne : 1 ≤ Real.exp (64 * A ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _))
  have kNonnegative : 0 ≤ K := Nat.cast_nonneg _
  dsimp only
  refine ⟨one_le_mul_of_one_le_of_one_le expOne cOne,
    (by have := le_max_right (max 0 Cv + 2) (K + 1); linarith), Real.exp_pos _, ?_⟩
  intro parameters dimensionEq layersEq gammaEq epsilonSmall ell source member
    presentations gamma gammaLower gammaUpper
  have lowest : source.molecule.data.layers.bounds.ellLo = 1 := by
    rcases member with regular | error
    · exact regular.1
    · exact error.1.1
  have highest : source.molecule.data.layers.bounds.ellHi = ell.1 := by
    rcases member with regular | error
    · exact regular.2.1
    · exact error.1.2.1
  have clauseC : source.molecule.data.ExactDefinition320ClauseC source.molecule.wellFormed := by
    rcases member with regular | error
    · exact regular.2.2.2.2.2.1
    · exact error.1.2.2.2.2.2.2.1
  let L := |Real.log parameters.epsilon|
  let auxiliary := strictClusterEnvelope (parameters.fParameters ell)
  have epsilonPositive := parameters.epsilon_positive
  have logarithm : Real.log parameters.epsilon ≤
      -max ((Gamma : ℝ) + 2)
        (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹)) :=
    (Real.log_le_iff_le_exp epsilonPositive).mpr epsilonSmall
  have small : (Gamma : ℝ) + 2 ≤ L := by
    have lower := le_max_left ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹))
    exact (by linarith : (Gamma : ℝ) + 2 ≤ -Real.log parameters.epsilon).trans (neg_le_abs _)
  have clockSmall : parameters.epsilon ≤ Real.exp
      (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2)) (tau.1 : ℝ)⁻¹)) := by
    apply (Real.log_le_iff_le_exp epsilonPositive).mp
    have lower := le_max_right ((Gamma : ℝ) + 2)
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
  have clauseA := naturalFamily_strictClusterEnvelope_clauseA
    (parameters.fParameters ell) source member
  have localCap (layer : AtomLayer source.molecule.data.layers.bounds) :
      ((auxiliary.clusterCap layer.1 ^ 2 * (1 + auxiliary.recollisionCap) +
        auxiliary.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K := by
    have layerBound : layer.1 ≤ parameters.L := by
      have upper := layer.le_upper
      have ellBound := (Finset.mem_Icc.mp ell.2).2
      omega
    have scalar := natural_successor_local_cap_le_log_power parameters
      (by rw [dimensionEq]; omega) (by simpa only [gammaEq] using small) layerBound
    simpa only [auxiliary, strictClusterEnvelope, Proposition325Parameters.fParameters,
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
  have recollisionEq : auxiliary.recollisionCap = Gamma := by
    dsimp only [auxiliary, strictClusterEnvelope, Proposition325Parameters.fParameters]
    exact gammaEq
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

/-- One common Gaussian/projected-clock prefactor on the genuine bounded
F-error source, with constants and a fixed-tau threshold preceding that
source, epsilon, velocities, gamma and omitted atom set. -/
theorem boundedError_fixedWidth_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell) →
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
  have family := naturalFamily_fixedWidth_common_prefactor d layers Gamma dimension tau Cv
  dsimp only at family ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := family
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  exact prefactors parameters dimensionEq layersEq gammaEq small ell source (Or.inr member)
    presentations gamma gammaLower gammaUpper

end

end Boltzmann.Estimates.Section92ErrorProposition98
