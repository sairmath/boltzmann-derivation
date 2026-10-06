module

public import Boltzmann.Estimates.ActualRhoGammaLocalCapClock
public import Boltzmann.Estimates.ActualRealScaleLocalCap
public import Boltzmann.Estimates.ActualRhoLogAbsorption
public import Boltzmann.Estimates.ActualCrossingLogThreshold

/-!
# Original real-scale simultaneous estimates (9.84)--(9.85)

Locked arXiv:2408.07818v3, printed14,31,90--94. The constants and positive
epsilon threshold below precede the real scale sequence and the actual
molecule. The atom constant depends only on Gamma; the logarithmic exponent
depends only on dimension, the fixed layer cap and the cutoff exponent.
The threshold absorbs the fixed crossing Gaussian, inverse physical width
and the local component cap. All real recurrences are evaluated before the
auxiliary cardinality ceilings. No full-F, (1b), (1d), global atom-count,
or supplied clock/Gaussian estimate is required.

The same constructed B controls the original incoming product and every
literal projected original clock domain. Its Gaussian uses all original
bottom ends, its loss uses the original Definition7.1 rho and the original
omitted set, and its gamma range is the printed logarithmic range.
This is the scalar/clock endpoint of Proposition9.8, not the actual Q_M
operator application, Proposition9.9 or Section6 closure.

The dimension hypothesis is exactly the paper's d >= 2. The proof only
uses its consequence 1 <= d for the previously proved real-scale local cap.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProposition98RealScale

open Classical MeasureTheory Section10
open scoped ENNReal BigOperators

noncomputable section

/-- The two original estimates with uniform fixed-parameter constants,
literal real source scales and only original clauses (1a) and (1c). -/
theorem original_real_scale_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ velocity : M.data.incidence.Edge → Velocity d,
                (∀ edge, ‖velocity edge‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                (∀ atom : M.data.incidence.Atom,
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                    ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                    ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                      ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
                (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
                  ∀ slot : Fin 2, velocity ((presentations atom).bottomEdgeAtSlot slot) =
                    velocity ((presentations atom).topEdgeAtSlot slot)) →
                (∏ atom : M.data.incidence.Atom,
                  (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
                  B * Real.exp (gamma *
                    ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
              ∀ omitted : Finset M.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := mul_nonneg (zero_le_one.trans cOne) (by positivity)
  have expOne : 1 ≤ Real.exp (64 * A ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _))
  have uniform := ActualRealScaleLocalCap.uniform_real_scale_local_cap
    d layers Gamma (by omega)
  have kNonnegative : 0 ≤ K := uniform.1
  dsimp only
  refine ⟨one_le_mul_of_one_le_of_one_le expOne cOne,
    (by have := le_max_right (max 0 Cv + 2) (K + 1); linarith),
    lt_min uniform.2.1 (Real.exp_pos _), ?_⟩
  intro scales dimensionEq layersEq epsilonPositive epsilonSmall ell M lowest highest
    crossings componentClusters clusterParticles clusterRecollisions clauseC
    presentations gamma gammaLower gammaUpper
  let L := |Real.log scales.epsilon|
  let parameters := scales.ceilParameters Gamma ell
  have localSmall : scales.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) :=
    epsilonSmall.trans (min_le_left _ _)
  have clockSmall : scales.epsilon ≤ Real.exp
      (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)) := epsilonSmall.trans (min_le_right _ _)
  have layerCount : Fintype.card (AtomLayer M.data.layers.bounds) ≤ layers := by
    change Fintype.card {n : ℕ // n ∈ Finset.Icc M.data.layers.bounds.ellLo
      M.data.layers.bounds.ellHi} ≤ layers
    rw [Fintype.card_coe, Nat.card_Icc, lowest, highest]
    have ellBound := (Finset.mem_Icc.mp ell.2).2
    omega
  have threshold := ActualCrossingLogThreshold.original_crossing_and_width_le_log_of_small
    A (tau.1 : ℝ) scales.epsilon aNonnegative
      (Fintype.card (AtomLayer M.data.layers.bounds)) layers layerCount
        epsilonPositive clockSmall
  have large : 3 ≤ L := threshold.1
  have lPositive : 0 < L := by linarith
  have oneLeL : 1 ≤ L := by linarith
  have gammaPositive : 0 < gamma := (inv_pos.mpr lPositive).trans_le gammaLower
  have clauseA (layer : AtomLayer M.data.layers.bounds) :
      MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer :=
    ActualRealScaleLocalCap.exactClauseA_of_real_scale_inequalities
      scales Gamma ell M.data M.wellFormed layer (crossings layer)
        (componentClusters layer) (clusterParticles layer) (clusterRecollisions layer)
  have localCap (layer : AtomLayer M.data.layers.bounds) :
      ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
        parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K := by
    apply uniform.2.2 scales dimensionEq layersEq epsilonPositive localSmall ell layer.1
    have upper := layer.le_upper
    have ellBound := (Finset.mem_Icc.mp ell.2).2
    omega
  obtain ⟨B, bOne, velocities, clocks⟩ :=
    ActualRhoGammaLocalCapClock.exists_rho_gamma_local_cap_clock_prefactor
      M parameters clauseA clauseC presentations tau (L ^ Cv)
        (Real.rpow_nonneg lPositive.le Cv) gamma gammaPositive gammaUpper
  refine ⟨B, bOne, velocities d, ?_⟩
  intro omitted
  have estimate := clocks L K oneLeL kNonnegative localCap threshold.2.2 omitted
  let G := Real.exp ((2 * A) ^ 3 /
    (1 / (2 * (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ))) ^ 2)
  let scale := (Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)
  have scaleNonnegative : 0 ≤ scale := by
    dsimp only [scale]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg gamma)) (Real.exp_pos _).le)
        (zero_le_one.trans cOne)) (NNReal.coe_nonneg tau.1)
  have absorbed := ActualRhoLogAbsorption.residual_product_le_rho_omission_rpow
    L Cv K G M.definition71Rho M.definition71Rho M.definition71Rho omitted.card
      large (Real.exp_pos _).le threshold.2.1 le_rfl le_rfl
  calc
    _ ≤ ENNReal.ofReal ((1 + 2 * L ^ Cv) ^ M.definition71Rho *
        G ^ M.definition71Rho * scale ^ M.data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) := estimate
    _ = ENNReal.ofReal (scale ^ M.data.incidence.atomCount *
        ((1 + 2 * L ^ Cv) ^ M.definition71Rho * G ^ M.definition71Rho *
          L ^ ((K + 1) * (omitted.card : ℝ)))) := by congr 1; ring
    _ ≤ ENNReal.ofReal (scale ^ M.data.incidence.atomCount *
        L ^ (max (max 0 Cv + 2) (K + 1) *
          ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left absorbed
        (pow_nonneg scaleNonnegative _))
    _ = _ := by
      dsimp only [scale, c, A, K, L]
      congr 3
      ring

end

end Boltzmann.Molecule.ActualProposition98RealScale
