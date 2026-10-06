module

public import Boltzmann.Estimates.Section14GeneralTreePieceBound
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateOuter
public import Boltzmann.Estimates.Section14SpatialDyadicPolynomial

/-!
# Section 14: the `Bol^{beta_ell}` bound of a general `rho = 0` tree class mass

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Point 1 (the
split `g = f((ell-1)tau) + g_rem`, (14.29)), Point 2 (the localized pieces and
the polynomial lattice count) and the `rho = 0` sub-leading trees, whose
pieces are paid by the time factor alone.

For an exact `T` representative `M` with `rho(M) = 0` of a physical layer
`ell` and an input `g = f + g_rem` with the two (14.29) bounds, the
`Bol^{beta_ell}` norm of the single-root class mass is at most the explicit
real rate `generalTreeClassBound` (`section14GeneralTree_class_bol_bound`):

* the outer reduction over `V ⊆ E^-` and the localization into Gaussian pieces
  are the published-in-workbench node B5 lemmas
  `singleRootClassMass_bolNorm_le_sum` and
  `subleading_density_bolNorm_le_localized`;
* every piece is paid by the every-phase weighted bound of the general tree
  (`generalTree_piece_weighted_bound`), with the localization loss
  `gamma = beta / (100 L)`, the output weight `beta_ell` and the free weight
  `beta / 4`;
* the dyadic-velocity / lattice-count sum is the explicit spatial Gaussian
  coefficient, polynomial in the slope (`dyadic_coefficient_le`); the
  coefficients `eps^{theta |V|} R^{|E^- \ V|}` are at most `(R + 1)^{n + 1}`.

The rate is `2^{n+1} K_L (2^d)^n (R+1)^{n+1} e^{10^5 L/beta} e^{32 A^3}
(e^{64 A^3} c sqrt(10^5 T/beta) sqrt tau)^n m^n` with `m` the native mass at
`beta / 4`; only `K_L` and `e^{10^5 L / beta}` depend on `L`, as single factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory Kinetic
open RetainedFixedTopDisintegration
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
open scoped ENNReal BigOperators

noncomputable section

/-! ## Summation helpers -/

/-- Collapsing the localization sums against a uniform piece bound and a
uniform coefficient bound. -/
theorem tsum_localized_le {κ : Type*} {e c : ℕ → ℝ≥0∞} {A S : ℕ → κ → ℝ≥0∞} {X Rp : ℝ≥0∞}
    (pieces : ∀ k cells, S k cells ≤ X) (coefficients : ∀ k, (∑' cells, A k cells) ≤ Rp) :
    (∑' k, e k * ∑' cells, A k cells * (c k * S k cells)) ≤ (∑' k, e k * c k) * (Rp * X) := by
  calc
    (∑' k, e k * ∑' cells, A k cells * (c k * S k cells)) ≤
        ∑' k, e k * ∑' cells, A k cells * (c k * X) := by
      gcongr with k cells
      exact pieces k cells
    _ = ∑' k, e k * ((∑' cells, A k cells) * (c k * X)) := by
      congr 1
      funext k
      rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' k, e k * (Rp * (c k * X)) := by
      gcongr with k
      exact coefficients k
    _ = ∑' k, (e k * c k) * (Rp * X) := by
      congr 1
      funext k
      ring
    _ = _ := ENNReal.tsum_mul_right

/-- The lattice count of the dyadic velocity scales is monotone in its
displacement. -/
theorem tsum_dyadic_count_le {d : ℕ} (theta slope : ℝ) (a : ℕ → ℝ)
    (bound : ∀ index, a index ≤ slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1)) :
    (∑' index : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ index) ^ 2)) *
        (((2 * (Int.ceil (a index)).toNat + 1) ^ d : ℕ) : ℝ≥0∞)) ≤
      Estimates.section14SpatialDyadicCoefficient theta slope d := by
  unfold Estimates.section14SpatialDyadicCoefficient
  apply ENNReal.tsum_le_tsum
  intro index
  apply mul_le_mul_right _ _
  have ceil : (Int.ceil (a index)).toNat ≤
      (Int.ceil (slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1))).toNat :=
    Int.toNat_le_toNat (Int.ceil_mono (bound index))
  have key : 2 * (Int.ceil (a index)).toNat + 1 ≤
      2 * (Int.ceil (slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1))).toNat + 1 := by omega
  exact Nat.mono_cast (Nat.pow_le_pow_left key d)

/-- The spatial Gaussian coefficient at a slope `≤ 8 T n + 2 T` is at most an
`n`-independent constant times `(2^d)^n`. -/
theorem dyadic_coefficient_le {d n : ℕ} {theta T slope : ℝ} (positive : 0 < theta) (nonnegativeT : 0 ≤ T)
    (nonnegativeSlope : 0 ≤ slope) (slopeBound : slope ≤ 8 * T * n + 2 * T) :
    Estimates.section14SpatialDyadicCoefficient theta slope d ≤
      ENNReal.ofReal (2 * (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
        (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1) * ((2 : ℝ) ^ d) ^ n) := by
  have nonnegativeD : 0 ≤ 20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 := by positivity
  have geometric : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
  have affine : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤
      (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) * (2 : ℝ) ^ n := by
    have first : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤
        (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) * ((n : ℝ) + 1) := by
      nlinarith [mul_nonneg nonnegativeT (Nat.cast_nonneg n),
        mul_nonneg (show 0 ≤ 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 by positivity) (Nat.cast_nonneg n)]
    exact first.trans (mul_le_mul_of_nonneg_left geometric nonnegativeD)
  refine (Estimates.section14SpatialDyadicCoefficient_le_polynomial positive nonnegativeSlope d).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    2 * (2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d * (Nat.factorial (d + 1) : ℝ) /
        theta ^ (d + 1) ≤
      2 * ((20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) * (2 : ℝ) ^ n) ^ d *
        (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1) := by
      gcongr
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n d]
      ring

/-- Bottom Gaussians of weights at least `weight` are dominated by the whole
bottom Gaussian of weight `weight`. -/
theorem bottom_gaussian_product_le {N : RawIncidence} {d : ℕ} (V : Finset N.Edge) {a b weight : ℝ}
    (ha : weight ≤ a) (hb : weight ≤ b) (state : Definition73AllEdgeRealAssociatedVariables d N) :
    (∏ edge : N.BottomEnd, ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then a else b) *
        ‖(state.1 edge.1).2‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-weight * ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
  have energy : (∑ edge : N.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) =
      ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
    let index : N.BottomEnd ≃ ↥N.bottomEndEdges := Equiv.refl _
    exact (Fintype.sum_equiv index (fun edge => ‖(state.1 edge.1).2‖ ^ 2)
      (fun edge => ‖(state.1 edge.1).2‖ ^ 2) (fun _ => rfl)).trans
        (Finset.sum_coe_sort N.bottomEndEdges (fun edge => ‖(state.1 edge).2‖ ^ 2))
  have gaussian : (∏ edge : N.BottomEnd, ENNReal.ofReal (Real.exp (-weight * ‖(state.1 edge.1).2‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-weight * ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    rw [← energy, Finset.mul_sum, Real.exp_sum]
    exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm
  rw [← gaussian]
  apply Finset.prod_le_prod'
  intro edge _
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have square := sq_nonneg ‖(state.1 edge.1).2‖
  split_ifs
  · nlinarith
  · nlinarith

/-! ## The class bound -/

/-- The explicit real rate of the general-tree class bound. -/
def generalTreeClassBound (d L Gamma : ℕ) (T beta R tau : ℝ) (n : ℕ) : ℝ :=
  2 ^ (n + 1) * ((2 * (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
      (Nat.factorial (d + 1) : ℝ) / (beta / (100 * (L : ℝ)) / 8) ^ (d + 1) * ((2 : ℝ) ^ d) ^ n) *
    ((R + 1) ^ (n + 1) * (generalTreeClockFactor L Gamma T beta tau n *
      (Estimates.collisionLocalizationMass (beta / 4) d).toReal ^ n)))

section Class

variable (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

include member rhoZero in
/-- **The `Bol^{beta_ell}` bound of a general `rho = 0` tree.** For an exact
`T` representative with `rho = 0` of the layer `ell` of `p`, and an input
`f + g_rem` with the two (14.29) bounds, the `Bol^{beta_ell}` norm of the
single-root class mass is at most the explicit general-tree rate. -/
theorem section14GeneralTree_class_bol_bound {d : ℕ} (hd : 0 < d) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ (p.L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    {epsilon : ℝ} (he : 0 < epsilon) (smallEpsilon : epsilon ≤ 1)
    {R : ℝ} (nonnegativeR : 0 ≤ R) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta p.L beta (p.ell - 1)) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta p.L d (p.ell - 1))) :
    bolNorm (Boltzmann.layerBeta p.L beta p.ell)
        (singleRootClassMass M uniqueRoot connected hasAtom epsilon tau (fun z => f z + remainder z)) ≤
      ENNReal.ofReal (generalTreeClassBound d p.L p.recollisionCap T beta R tau.1
        M.data.incidence.atomCount) := by
  -- the root boundary and its data
  let schedule := (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.parentAcyclic.definition73AtomLinearization
  let original := (M.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations
  have singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = p.ell :=
    exactT_atomLayer member
  -- numerical facts
  have layersPositive : 0 < p.L := lt_of_lt_of_le p.ell_positive p.ell_le_L
  have layersReal : (1 : ℝ) ≤ p.L := by exact_mod_cast layersPositive
  have positiveLReal : (0 : ℝ) < p.L := by linarith
  have timeNonnegative : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).trans timeBudget
  obtain ⟨u, hu⟩ : ∃ u, u = beta / (p.L : ℝ) := ⟨_, rfl⟩
  have uPositive : 0 < u := hu ▸ div_pos betaPositive positiveLReal
  have uSmall : u ≤ beta := hu ▸ div_le_self betaPositive.le layersReal
  have uOne : u ≤ 1 := hu ▸ (div_le_one positiveLReal).mpr largeLayers
  have gammaEq : beta / (100 * (p.L : ℝ)) = u / 100 := by rw [hu]; field_simp
  have velocityEq : beta / (100000 * (p.L : ℝ)) = u / 100000 := by rw [hu]; field_simp
  have dropEq : Boltzmann.layerBeta p.L beta (p.ell - 1) - Boltzmann.layerBeta p.L beta p.ell = u / 20 := by
    have current : p.ell - 1 + 1 = p.ell := by have := p.ell_positive; omega
    have intermediate := section14IntermediateBeta_eq_previous_sub layersPositive beta (p.ell - 1)
    unfold section14IntermediateBeta at intermediate
    rw [current] at intermediate
    have split : beta / (40 * (p.L : ℝ)) = u / 40 := by rw [hu]; field_simp
    rw [split] at intermediate
    linarith
  have lowerPrevious : 9 * beta / 20 ≤ Boltzmann.layerBeta p.L beta (p.ell - 1) := by
    have bound := Boltzmann.layerBeta_anti (L := p.L)
      (show p.ell - 1 ≤ p.L by have := p.ell_le_L; omega) betaPositive.le
    rwa [Boltzmann.layerBeta_last] at bound
  have upperPrevious : Boltzmann.layerBeta p.L beta (p.ell - 1) ≤ beta := by
    have bound := Boltzmann.layerBeta_anti (L := p.L) (Nat.zero_le (p.ell - 1)) betaPositive.le
    rw [Boltzmann.layerBeta_zero layersPositive] at bound
    linarith
  have gammaPositive : 0 < beta / (100 * (p.L : ℝ)) := by rw [gammaEq]; positivity
  have gammaSmall : beta / (100 * (p.L : ℝ)) ≤ 1 := by rw [gammaEq]; linarith
  have betaUpper : beta ≤ 100000 * (p.L : ℝ) := by linarith
  have gapOut : Boltzmann.layerBeta p.L beta p.ell + 2 * (beta / (100000 * (p.L : ℝ))) ≤
      Boltzmann.layerBeta p.L beta (p.ell - 1) - beta / (100 * (p.L : ℝ)) / 2 := by
    rw [velocityEq, gammaEq]
    linarith
  have gapFree : beta / 4 + 2 * (beta / (100000 * (p.L : ℝ))) ≤
      Boltzmann.layerBeta p.L beta (p.ell - 1) - beta / (100 * (p.L : ℝ)) / 2 := by
    rw [velocityEq, gammaEq]
    linarith
  have weightOff : Boltzmann.layerBeta p.L beta (p.ell - 1) - beta / (100 * (p.L : ℝ)) / 2 ≤
      beta - beta / (100 * (p.L : ℝ)) / 2 := by linarith
  -- the line count and the coefficient bound
  have lines : M.data.incidence.lineCount = M.data.incidence.atomCount + 1 :=
    section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero
  have bottomCard : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges.card =
      M.data.incidence.atomCount + 1 := by
    rw [RawIncidence.card_bottomEndEdges _
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed, Identity.card]
    exact lines
  have coefficientBound (V : Finset (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge) :
      epsilon ^ (Boltzmann.layerTheta p.L d (p.ell - 1) * (V.card : ℝ)) *
          R ^ ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges \ V).card ≤
        (R + 1) ^ (M.data.incidence.atomCount + 1) := by
    have thetaNonneg : 0 ≤ Boltzmann.layerTheta p.L d (p.ell - 1) :=
      (Boltzmann.layerTheta_pos (show p.ell - 1 ≤ p.L by have := p.ell_le_L; omega) d).le
    have first : epsilon ^ (Boltzmann.layerTheta p.L d (p.ell - 1) * (V.card : ℝ)) ≤ 1 :=
      Real.rpow_le_one he.le smallEpsilon (mul_nonneg thetaNonneg (Nat.cast_nonneg _))
    have cardLe : ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges \ V).card ≤
        M.data.incidence.atomCount + 1 := (Finset.card_le_card Finset.sdiff_subset).trans_eq bottomCard
    have second : R ^ ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges \ V).card ≤
        (R + 1) ^ (M.data.incidence.atomCount + 1) :=
      (pow_le_pow_left₀ nonnegativeR (by linarith) _).trans (pow_le_pow_right₀ (by linarith) cardLe)
    calc
      _ ≤ 1 * (R + 1) ^ (M.data.incidence.atomCount + 1) :=
        mul_le_mul first second (pow_nonneg nonnegativeR _) zero_le_one
      _ = _ := one_mul _
  -- the layer facts used in the lattice count
  have lowBound : ((M.data.layers.bounds.ellLo : ℕ) : ℝ) = (p.ell : ℝ) := by exact_mod_cast member.1
  have highBound : ((M.data.layers.bounds.ellHi : ℕ) : ℝ) = (p.ell : ℝ) := by exact_mod_cast member.2.1
  have ellOne : (1 : ℝ) ≤ p.ell := by exact_mod_cast p.ell_positive
  have ellLe : (p.ell : ℝ) ≤ p.L := by exact_mod_cast p.ell_le_L
  have tauNonneg : (0 : ℝ) ≤ tau.1 := NNReal.coe_nonneg _
  have tauLe : (tau.1 : ℝ) ≤ T := by
    refine le_trans ?_ timeBudget
    simpa only [one_mul] using mul_le_mul_of_nonneg_right layersReal tauNonneg
  have clock : ((p.ell : ℝ) + 1) * (tau.1 : ℝ) ≤ 2 * T := by
    have current := mul_le_mul_of_nonneg_right ellLe tauNonneg
    nlinarith
  have queryBound : |(M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)| ≤ T := by
    rw [highBound, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ellLe tauNonneg]
  have lowShiftBound : |((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)| ≤ T := by
    rw [lowBound, abs_of_nonneg (mul_nonneg (by linarith) tauNonneg)]
    nlinarith [mul_le_mul_of_nonneg_right ellLe tauNonneg]
  -- the uniform piece bound
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = ENNReal.ofReal (generalTreeClockFactor p.L p.recollisionCap T beta tau.1
      M.data.incidence.atomCount) *
    Estimates.collisionLocalizationMass (beta / 4) d ^ M.data.incidence.atomCount := ⟨_, rfl⟩
  obtain ⟨Kpoly, hKpoly⟩ : ∃ K : ℝ, K = 2 * (20 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
    (Nat.factorial (d + 1) : ℝ) / (beta / (100 * (p.L : ℝ)) / 8) ^ (d + 1) *
      ((2 : ℝ) ^ d) ^ M.data.incidence.atomCount := ⟨_, rfl⟩
  have perSubset : ∀ V ∈ (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges.powerset,
      bolNorm (Boltzmann.layerBeta p.L beta p.ell)
          (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
            ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
            (fun state => ENNReal.ofReal
              |(M.section14RootBoundary uniqueRoot connected hasAtom).data.section14SubleadingInputQ
                tau f remainder V state|)) ≤
        ENNReal.ofReal Kpoly * (ENNReal.ofReal ((R + 1) ^ (M.data.incidence.atomCount + 1)) * X) := by
    intro V inPowerset
    have subset := Finset.mem_powerset.mp inPowerset
    obtain ⟨A, q, coefficient, pieces, bound⟩ := subleading_density_bolNorm_le_localized M uniqueRoot
      connected hasAtom schedule original tau he gammaPositive gammaSmall nonnegativeR (p.ell - 1) f remainder
      measurableF measurableR solutionBound remainderBound V subset
      ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) (Boltzmann.layerBeta p.L beta p.ell) p.ell singleLayer
    refine bound.trans ?_
    refine (tsum_localized_le (X := X) (Rp := ENNReal.ofReal ((R + 1) ^ (M.data.incidence.atomCount + 1)))
      ?_ ?_).trans ?_
    · intro k cells
      apply iSup_le
      intro phase
      rw [hX]
      exact generalTree_piece_weighted_bound p M member uniqueRoot connected hasAtom rhoZero schedule original hd
        betaPositive betaUpper tau timeBudget he gapOut gapFree _ (q k cells) (pieces k cells).2.1
        (fun state => ((pieces k cells).2.2.1 state).trans
          (bottom_gaussian_product_le V le_rfl weightOff state))
        (fun state nonzero => ((pieces k cells).2.2.2 state nonzero).1) phase
    · intro k
      exact (coefficient k).trans (ENNReal.ofReal_le_ofReal (coefficientBound V))
    · gcongr
      rw [hKpoly]
      refine (tsum_dyadic_count_le (beta / (100 * (p.L : ℝ)) / 8)
        (8 * T * M.data.incidence.atomCount + 2 * T) _ ?_).trans
          (dyadic_coefficient_le (by positivity) timeNonnegative (by positivity) le_rfl)
      intro k
      have twoPow : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      have atoms : (0 : ℝ) ≤ M.data.incidence.atomCount := Nat.cast_nonneg _
      have clockAtoms := mul_le_mul_of_nonneg_right clock atoms
      have first : (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount +
          |(M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)|) * (2 : ℝ) ^ k ≤
          (4 * T * M.data.incidence.atomCount + T) * (2 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ twoPow
        linarith
      have clockScaled := mul_le_mul_of_nonneg_left
        (show 2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) ≤ 4 * T by linarith) (mul_nonneg atoms twoPow)
      have second : (M.data.incidence.atomCount : ℝ) * (2 * (((p.ell : ℝ) + 1) * (tau.1 : ℝ)) * (2 : ℝ) ^ k) ≤
          4 * T * M.data.incidence.atomCount * (2 : ℝ) ^ k := by
        linarith
      have third : |((((M.section14RootBoundary uniqueRoot connected hasAtom).data.layers.bounds.ellLo : ℕ) : ℝ) - 1) *
          (tau.1 : ℝ)| * (2 : ℝ) ^ k ≤ T * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right lowShiftBound twoPow
      beta_reduce
      linarith
  -- the sum over the subsets of the bottom ends
  refine (singleRootClassMass_bolNorm_le_sum M uniqueRoot connected hasAtom schedule original he tau
    measurableF measurableR (Boltzmann.layerBeta p.L beta p.ell)).trans ?_
  refine (Finset.sum_le_sum perSubset).trans ?_
  rw [Finset.sum_const, Finset.card_powerset, bottomCard, nsmul_eq_mul]
  have massFinite : Estimates.collisionLocalizationMass (beta / 4) d ≠ ⊤ :=
    Estimates.collisionLocalizationMass_ne_top (by positivity)
  have kpolyNonneg : 0 ≤ Kpoly := by rw [hKpoly]; positivity
  have clockNonneg := generalTreeClockFactor_nonneg p.L p.recollisionCap T beta tau.1 M.data.incidence.atomCount
  have massNonneg : 0 ≤ (Estimates.collisionLocalizationMass (beta / 4) d).toReal := ENNReal.toReal_nonneg
  have rNonneg : 0 ≤ (R + 1) ^ (M.data.incidence.atomCount + 1) := by positivity
  have twoCast : ((2 ^ (M.data.incidence.atomCount + 1) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((2 : ℝ) ^ (M.data.incidence.atomCount + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have convert : ((2 ^ (M.data.incidence.atomCount + 1) : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal Kpoly * (ENNReal.ofReal ((R + 1) ^ (M.data.incidence.atomCount + 1)) * X)) =
      ENNReal.ofReal ((2 : ℝ) ^ (M.data.incidence.atomCount + 1) * (Kpoly *
        ((R + 1) ^ (M.data.incidence.atomCount + 1) *
          (generalTreeClockFactor p.L p.recollisionCap T beta tau.1 M.data.incidence.atomCount *
            (Estimates.collisionLocalizationMass (beta / 4) d).toReal ^ M.data.incidence.atomCount)))) := by
    rw [hX, twoCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul kpolyNonneg,
      ENNReal.ofReal_mul rNonneg, ENNReal.ofReal_mul clockNonneg, ENNReal.ofReal_pow massNonneg,
      ENNReal.ofReal_toReal massFinite]
  rw [convert]
  apply le_of_eq
  unfold generalTreeClassBound
  rw [hKpoly]

end Class

end

end Boltzmann.Molecule.Section14GeneralTree
