module

public import Boltzmann.Estimates.Section14TErrorZeroClassRate
public import Boltzmann.Estimates.Section14AllEdgeVelocityLocalization
public import Boltzmann.Estimates.Section14RegularizedDensityIdentity
public import Boltzmann.Kinetic.BolNormTsum
public import Boltzmann.Molecule.Section14RootBoundaryInput
public import Boltzmann.Molecule.Section14PhysicalPrefactor
public import Boltzmann.Molecule.Section14SubleadingInputExpansion
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw

/-!
# The outer reduction of the single-root class mass to localized pieces (node B5)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Point 1 (the
split `g = f((ell-1)tau) + g_rem` of the input over the subsets `V` of the
bottom ends, (14.29)) and Point 2 (the decomposition of `Q` into localized
pieces with `|v_e| ≲ 2^k` and every `x_e` in a ball, and the reduction of the
`Bol` norm to an `L^∞` bound at a polynomial lattice cost).

For ANY single-root molecule `M` (root certificates `uniqueRoot`, `connected`,
`hasAtom`) the single-root class mass
`Section14TErrorZeroClassRate.singleRootClassMass` (the literal own-root mass of
the class sums of Proposition 6.1, at the root chart
`freeTransport (-(ellHi tau))`) is reduced, at EVERY root phase and in the
`Bol^{beta}` norm, to the actual regularized densities of localized Gaussian
pieces:

* `singleRootClassMass_le_sum_density`: at every phase, the mass of
  `g = f + g_rem` is at most the sum over `V ⊆ E^-` of the regularized
  densities of `|Q_V|` (the literal `section14SubleadingInputQ`), with the
  epsilon factor of `M` and the kernel `K_B` identified with the root-boundary
  factor and the retained fixed-top kernel;
* `singleRootClassMass_bolNorm_le_sum`: the same in the `Bol^{beta}` norm;
* `subleading_density_bolNorm_le_localized`: for each `V`, the `Bol^{beta}`
  norm of the density is at most the dyadic-velocity / lattice-cell sum of the
  coefficients `A` times a polynomial lattice count times the ALL-PHASE
  supremum of `maxwellianWeight beta * density(q)` of each localized piece `q`;
  the pieces keep the Gaussian domination (with `gamma/2` deducted), the
  original strict clocks, the velocity cap `2^k` on every edge and the
  all-edge spatial balls; the coefficients keep `eps^{theta |V|} R^{|E^- \ V|}`.

Nothing about the localized pieces' densities is estimated here: their
all-phase weighted bound is the per-piece (14.28) estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open scoped ENNReal BigOperators

noncomputable section

/-! ## Elementary facts -/

/-- The `Bol_beta` norm of a finite sum is at most the sum of the norms. -/
theorem bolNorm_finset_sum_le {d : ℕ} {I : Type*} (beta : ℝ) (s : Finset I)
    (f : I → Boltzmann.PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑ i ∈ s, f i phase) ≤ ∑ i ∈ s, bolNorm beta (f i) := by
  calc
    bolNorm beta (fun phase => ∑ i ∈ s, f i phase) =
        bolNorm beta (fun phase => ∑' i : ↥s, f i.1 phase) := by
      congr 1
      funext phase
      exact (Finset.tsum_subtype s (fun i => f i phase)).symm
    _ ≤ ∑' i : ↥s, bolNorm beta (f i.1) := bolNorm_tsum_le beta _
    _ = ∑ i ∈ s, bolNorm beta (f i) := Finset.tsum_subtype s (fun i => bolNorm beta (f i))

/-- The literal (14.29) input piece is measurable when `f` and `g_rem` are. -/
theorem measurable_section14SubleadingInputQ {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    {f remainder : Boltzmann.PhasePoint d → ℝ} (measurableF : Measurable f)
    (measurableR : Measurable remainder) (V : Finset data.incidence.Edge) :
    Measurable (data.section14SubleadingInputQ tau f remainder V) := by
  have edgeMap (edge : data.incidence.Edge) :
      Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
          (state.1 edge).2)) := by
    have read : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        state.1 edge) := (measurable_pi_apply edge).comp measurable_fst
    exact (read.fst.add (read.snd.const_smul
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)))).prodMk read.snd
  unfold MoleculeData.section14SubleadingInputQ
  refine Measurable.ite
    ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd) ?_
    measurable_const
  exact (Finset.measurable_prod V fun edge _ => measurableR.comp (edgeMap edge)).mul
    (Finset.measurable_prod _ fun edge _ => measurableF.comp (edgeMap edge))

section Mass

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- **Point 1 at every root phase.** The single-root class mass of
`g = f + g_rem` is at most the sum over `V ⊆ E^-` of the regularized densities
of the literal pieces `|Q_V|`, at the class sums' root chart
`freeTransport (-(ellHi tau))`. The epsilon factor of `M` is the root-boundary
factor and `K_B` is the retained fixed-top kernel of the root boundary for the
supplied schedule and presentations. -/
theorem singleRootClassMass_le_sum_density {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {f remainder : Boltzmann.PhasePoint d → ℝ} (measurableF : Measurable f)
    (measurableR : Measurable remainder) (phase : Boltzmann.PhasePoint d) :
    singleRootClassMass M uniqueRoot connected hasAtom epsilon tau (fun z => f z + remainder z) phase ≤
      ∑ V ∈ (B).data.incidence.bottomEndEdges.powerset,
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
          ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
          (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|) phase := by
  have measurablePiece (V : Finset (B).data.incidence.Edge) :
      Measurable (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|) :=
    ENNReal.measurable_ofReal.comp
      (measurable_section14SubleadingInputQ (B).data tau measurableF measurableR V).abs
  have densities (V : Finset (B).data.incidence.Edge) :
      M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
        ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|) phase =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
        ∫⁻ state, ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed original epsilon
            (fun _ => freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase) :=
    M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom schedule original
      positive _ _ (measurablePiece V) phase
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      ENNReal.ofReal |M.data.section14InputQ tau (fun z => f z + remainder z) state| ≤
        ∑ V ∈ (B).data.incidence.bottomEndEdges.powerset,
          ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state| := by
    rw [← M.section14RootBoundary_inputQ uniqueRoot connected hasAtom tau _ state,
      ← ENNReal.ofReal_sum_of_nonneg (fun V _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (MoleculeData.section14InputQ_abs_le_subleadingInputQ_sum (B).data tau f remainder state)
  rw [Finset.sum_congr rfl (fun V _ => densities V), ← Finset.mul_sum]
  unfold singleRootClassMass
  rw [section14TopFixedKernel_eq M uniqueRoot connected hasAtom d positive schedule original,
    ← M.section14RootBoundary_epsilonFactor uniqueRoot connected hasAtom d epsilon]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ∫⁻ state, ∑ V ∈ (B).data.incidence.bottomEndEdges.powerset,
          ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed original epsilon
            (fun _ => freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase) :=
      lintegral_mono (fun state => pointwise state)
    _ = _ := lintegral_finsetSum _ (fun V _ => measurablePiece V)

/-- **Point 1 in the `Bol^{beta}` norm.** -/
theorem singleRootClassMass_bolNorm_le_sum {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {f remainder : Boltzmann.PhasePoint d → ℝ} (measurableF : Measurable f)
    (measurableR : Measurable remainder) (beta : ℝ) :
    bolNorm beta (singleRootClassMass M uniqueRoot connected hasAtom epsilon tau (fun z => f z + remainder z)) ≤
      ∑ V ∈ (B).data.incidence.bottomEndEdges.powerset,
        bolNorm beta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
          ((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
          (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|)) :=
  (bolNorm_mono (singleRootClassMass_le_sum_density M uniqueRoot connected hasAtom schedule original
    positive tau measurableF measurableR)).trans (bolNorm_finset_sum_le beta _ _)

/-- **Point 2, the `Bol^{beta}` norm of one localized density.** A test with
the original strict clocks, a velocity cap `R` and the root bottom end in a
ball of radius `spatialRadius` around a lattice point has a regularized
density whose `Bol^{beta}` norm is at most the polynomial lattice count times
the all-phase supremum of the Maxwellian-weighted density. -/
theorem density_bolNorm_le_weighted_sup {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {R : ℝ} (nonnegativeR : 0 ≤ R) (query : ℝ) {spatialRadius : ℝ}
    (nonnegativeSpatial : 0 ≤ spatialRadius) (center : Fin d → ℤ)
    (Q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
      ‖(state.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf
        (M.section14RootLine uniqueRoot)).1).1 - latticePosition center‖ ≤ spatialRadius) (beta : ℝ) :
    let density := M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
      schedule original epsilon query Q
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R +
      spatialRadius
    bolNorm beta density ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) *
        ⨆ phase : Boltzmann.PhasePoint d, maxwellianWeight beta phase * density phase := by
  intro density radius
  let weighted := fun phase => maxwellianWeight beta phase * density phase
  have reweight : bolNorm beta density = bolNorm 0 weighted := by
    simp only [bolNorm, bolLocalSup, bolIntegrand, maxwellianWeight, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, weighted]
  rw [reweight]
  apply section14_bolNorm_zero_supported_ball_le weighted center (by positivity)
  · intro phase
    exact le_iSup weighted phase
  · intro phase outside
    have transported : freeTransport query (freeTransport (-query) phase) = phase :=
      (freeTransportEquiv query).apply_symm_apply phase
    have zero := M.section14_regularized_zero_outside_spatial_ball uniqueRoot connected hasAtom
      schedule original positive (freeTransport (-query) phase) tau layer singleLayer nonnegativeR
      query spatialRadius (latticePosition center) Q measurableQ supported (by rw [transported]; exact outside)
    have densityZero : density phase = 0 :=
      (congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) * value) zero).trans
        (mul_zero _)
    change maxwellianWeight beta phase * density phase = 0
    rw [densityZero, mul_zero]

/-- **Point 2 for one input subset `V`.** The `Bol^{beta}` norm of the
regularized density of `|Q_V|` is at most the dyadic-velocity / lattice-cell
sum of the localization coefficients times the polynomial lattice count of the
scale times the all-phase supremum of the Maxwellian-weighted density of each
localized piece. Each piece keeps the Gaussian domination with `gamma/2`
deducted, the original strict clocks, the cap `2^k` on every edge and the
all-edge spatial balls centered at its line's bottom cell; the coefficient
budget is the original `eps^{theta |V|} R^{|E^- \ V|}` at every scale. -/
theorem subleading_density_bolNorm_le_localized {d L : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R gamma : ℝ} (positive : 0 < epsilon)
    (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : Boltzmann.PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges)
    (query outputBeta : ℝ)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) :
    let spatialRadius := fun index : ℕ =>
      (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * (2 : ℝ) ^ index) +
        (Real.sqrt (d : ℝ) + |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * (2 : ℝ) ^ index)
    let count := fun index : ℕ =>
      (((2 * (Int.ceil ((2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) *
        (2 : ℝ) ^ index + spatialRadius index + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞)
    ∃ (A : ℕ → ((B).data.incidence.BottomEnd → (Fin d → ℤ)) → ℝ≥0∞)
      (q : ℕ → ((B).data.incidence.BottomEnd → (Fin d → ℤ)) →
        Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞),
      (∀ index, (∑' cells, A index cells) ≤ ENNReal.ofReal
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ ((B).data.incidence.bottomEndEdges \ V).card)) ∧
      (∀ index cells, A index cells ≠ ⊤ ∧ Measurable (q index cells) ∧
        (∀ state, q index cells state ≤ ∏ edge : (B).data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - gamma / 2
            else beta - gamma / 2) * ‖(state.1 edge.1).2‖ ^ 2))) ∧
        (∀ state, q index cells state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
          (∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index) ∧
          ∀ edge : (B).data.incidence.Edge,
            ‖(state.1 edge).1 - latticePosition (cells ((B).wellFormed.lineEndWellFormed.bottomEndOf
              ((B).data.incidence.lineOfEdge edge)))‖ ≤ spatialRadius index)) ∧
      bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query
        (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|)) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        ∑' cells, A index cells * (count index * ⨆ phase : Boltzmann.PhasePoint d,
          maxwellianWeight outputBeta phase *
            M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon
              query (q index cells) phase) := by
  intro spatialRadius count
  obtain ⟨A, q, coefficient, pieces, bound⟩ := M.section14_regularized_all_edge_velocity_localization
    uniqueRoot connected hasAtom schedule original tau positive gammaPositive gammaSmall nonnegativeR
    previous f remainder measurableF measurableR solutionBound remainderBound V subset query outputBeta
    layer singleLayer
  refine ⟨A, q, coefficient, pieces, bound.trans ?_⟩
  apply ENNReal.tsum_le_tsum
  intro index
  refine mul_le_mul_right ?_ _
  apply ENNReal.tsum_le_tsum
  intro cells
  refine mul_le_mul_right ?_ _
  let rootBottom := (B).wellFormed.lineEndWellFormed.bottomEndOf (M.section14RootLine uniqueRoot)
  have lineRead : (B).wellFormed.lineEndWellFormed.bottomEndOf ((B).data.incidence.lineOfEdge rootBottom.1) =
      rootBottom := (B).wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge rootBottom
  have spatialNonnegative : 0 ≤ spatialRadius index := by
    dsimp only [spatialRadius]
    positivity
  apply density_bolNorm_le_weighted_sup M uniqueRoot connected hasAtom schedule original positive tau
    layer singleLayer (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ index) query spatialNonnegative
    (cells rootBottom) (q index cells) (pieces index cells).2.1
  intro state nonzero
  have support := (pieces index cells).2.2.2 state nonzero
  refine ⟨support.1, support.2.1, ?_⟩
  have rootBall := support.2.2 rootBottom.1
  rw [lineRead] at rootBall
  exact rootBall

end Mass

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
