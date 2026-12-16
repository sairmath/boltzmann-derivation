module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranchFold
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateClock
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateSpine
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateAssembly
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKindsProof
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProof
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarPairProof
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNumericsProof
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateBranchDominationProof
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateOmittedCountProof
public import Boltzmann.Molecule.Section14FixedTopOSiteLaw
public import Boltzmann.Molecule.Section14FixedTopSpineFlatProof

/-!
# The per-piece (14.28) bound (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Points 1--5, (14.28) and (14.30)
(printed pp. 175--177), Proposition 9.8 ((9.84)--(9.85)), Definition 9.4(3).

`section14PieceBound_of_spine` proves `Section14PieceBoundStatement` for
`d ≥ 2` and `beta > 0`. For one piece:

* the output-weighted regularized density is the sum over the `2^|I|`
  near/far branches of the ordered integrals along the tally sided spine
  (`maxwell_density_eq_branch_ordered`, with the O-site step law
  `fixedTopOSitePeel` and the flat form `sidedSpineFlat`);
* on each branch the weighted test is dominated by the Proposition 9.8 constant
  `B` times the branch factors and the projected clock test
  (`branchDomination`), the gain indicators being `1` on the branch region
  (`tallyBranchInd_one`);
* the reverse integration of the branch (`tally_branch_le`) pays each gain
  block `eps^upsilon |log eps|^{(d+1) Cv + 4}` (near: `tallyNear`, far:
  `tallyFarPair`), each retained `{3}` leaf the localization mass and the
  projected clock domain;
* the clock domain is paid by the prefactor at the width `T/L`
  (`clockPrefactor_budget`), with at most `nonThree + |I|` omitted clocks
  (`tallyOmittedCount`), and the sum over the branches fits `pieceRate`
  (`pieceRateNumericsStatement_holds`), the speed cap `S` being
  `|log eps|^{Cv}` with `Cv = log S / log |log eps|`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality ActualTerminalLocalLaws Section14SelectedNativeIntegration
open Section14FixedTopCutStepLaw RawIncidence MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-! ## Numerical helpers -/

/-- The O near-event threshold coefficient is monotone in the width. -/
theorem oThresholdCoefficient_mono (d : ℕ) (tau width : PositiveLayerWidth)
    (hwidth : (tau.1 : ℝ) ≤ (width.1 : ℝ)) :
    ActualOCompositeWeakEventGain.thresholdCoefficient d tau ≤
      ActualOCompositeWeakEventGain.thresholdCoefficient d width := by
  have sphereNonnegative : 0 ≤ (HardSphere.collisionSphereMeasure d Set.univ).toReal :=
    ENNReal.toReal_nonneg
  have ballNonnegative : 0 ≤ (Estimates.euclideanBallVolumeConstant d).toReal :=
    ENNReal.toReal_nonneg
  have twoNonnegative : (0 : ℝ) ≤ 2 := by norm_num
  have doubleWidth : 2 * (tau.1 : ℝ) ≤ 2 * (width.1 : ℝ) :=
    mul_le_mul_of_nonneg_left hwidth twoNonnegative
  dsimp only [ActualOCompositeWeakEventGain.thresholdCoefficient]
  apply max_le_max le_rfl
  apply max_le_max
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwidth sphereNonnegative) ballNonnegative
  apply max_le_max le_rfl
  apply max_le_max
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl doubleWidth) (pow_nonneg twoNonnegative d)))
      (mul_nonneg sphereNonnegative ballNonnegative)
  · apply max_le_max
    · exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hwidth) (pow_nonneg twoNonnegative (d + 1))))
        sphereNonnegative
    · exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl doubleWidth)
            (pow_nonneg twoNonnegative (2 * d - 1))))
        sphereNonnegative

/-- The speed cap as a power of the log scale: `S = |log eps|^{log S / log |log eps|}`. -/
theorem speed_le_log_rpow {epsilon S : ℝ} (positive : 0 < epsilon) (small : epsilon < Real.exp (-1))
    (one : 1 ≤ S) : S ≤ |Real.log epsilon| ^ (Real.log S / Real.log |Real.log epsilon|) := by
  have logLt : Real.log epsilon < -1 := by
    have lt := Real.log_lt_log positive small
    rwa [Real.log_exp] at lt
  have absGt : 1 < |Real.log epsilon| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have logPositive : 0 < Real.log |Real.log epsilon| := Real.log_pos absGt
  have cancel : Real.log |Real.log epsilon| * (Real.log S / Real.log |Real.log epsilon|) = Real.log S := by
    field_simp
  rw [Real.rpow_def_of_pos (by linarith), cancel, Real.exp_log (by linarith)]

/-- A nonnegative-or-not real factor times a power of a scale `≥ 1` is monotone
in the exponent after `ofReal`. -/
theorem ofReal_mul_rpow_le {X s a b : ℝ} (sOne : 1 ≤ s) (ab : a ≤ b) :
    ENNReal.ofReal (X * s ^ a) ≤ ENNReal.ofReal (X * s ^ b) := by
  rcases le_or_gt 0 X with nonnegative | negative
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le sOne ab) nonnegative)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_iff.mpr (Or.inr ⟨negative.le,
      Real.rpow_nonneg (by linarith) _⟩))]
    exact bot_le

/-- The sum over the `2^|I|` branches of a uniform bound. -/
theorem sum_branches_le {I : Type} [Fintype I] (f : (I → Fin 2) → ℝ≥0∞) (gain Z : ℝ≥0∞)
    (each : ∀ branch, f branch ≤ gain ^ Fintype.card I * Z) :
    ∑ branch, f branch ≤ (2 : ℝ≥0∞) ^ Fintype.card I * (gain ^ Fintype.card I * Z) := by
  calc
    ∑ branch, f branch ≤ ∑ _branch : I → Fin 2, gain ^ Fintype.card I * Z :=
      Finset.sum_le_sum fun branch _ => each branch
    _ = (2 : ℝ≥0∞) ^ Fintype.card I * (gain ^ Fintype.card I * Z) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]

/-- The rearrangement of one branch bound: the localization masses of the
retained clocks by `max(1, mass)^n`, the clock constant and domain by the clock
budget. -/
theorem branch_rearrange {integral B gain mass vol budget : ℝ≥0∞} {k n card : ℕ}
    (first : integral ≤ B * (gain ^ card * (mass ^ k * vol))) (kLe : k ≤ n) (clock : B * vol ≤ budget) :
    integral ≤ gain ^ card * (max 1 mass ^ n * budget) := by
  have massLe : mass ^ k ≤ max 1 mass ^ n :=
    calc
      mass ^ k ≤ max 1 mass ^ k := by gcongr; exact le_max_right _ _
      _ ≤ max 1 mass ^ n := pow_le_pow_right₀ (le_max_left _ _) kLe
  calc
    integral ≤ B * (gain ^ card * (mass ^ k * vol)) := first
    _ = gain ^ card * (mass ^ k * (B * vol)) := by ring
    _ ≤ gain ^ card * (max 1 mass ^ n * budget) := mul_le_mul_right (mul_le_mul' massLe clock) _

/-! ## One branch of one piece -/

section Branch

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
  (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ} {epsilon : ℝ} {I : Type} [Fintype I]
  (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks) epsilon
    (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d) epsilon) I)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "Reg" => M.section14RegularizedData uniqueRoot connected hasAtom noLinks
local notation "regWf" => M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer
local notation "regNoEmpty" => M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks
local notation "regTop" =>
  Section14ChoiceTwoSpineComposition.section14RegularizedData_fixedEndsAreTop M uniqueRoot connected hasAtom noLinks
local notation "regRegular" => M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
local notation "leavesP" => Section14ChoiceTwoClassBolRateLeafKindsProof.tallyLeaf
local notation "farP" => HardSphere.tallyFarPair
set_option quotPrecheck false in
local notation "RTr" => Sigma.fst (sidedSpine_of_tally pkg.tally pkg.start pkg.peel regWf)
set_option quotPrecheck false in
local notation "RSp" => Sigma.snd (sidedSpine_of_tally pkg.tally pkg.start pkg.peel regWf)

/-- **One branch of one piece:** the ordered integral of the output-weighted
branch test is at most `B` times `gain^|I|`, the localization masses of the
retained clocks and the projected clock domain of the original layers. -/
theorem branch_piece_le (hd : 2 ≤ d) (he : 0 < epsilon) {L : ℕ} (LPositive : 0 < L) {beta : ℝ}
    (betaPositive : 0 < beta) {ell : ℕ} (ellOne : 1 ≤ ell) (ellLe : ell - 1 ≤ L)
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd,
      ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then
          Boltzmann.layerBeta L beta (ell - 1) - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2)))
    {B S : ℝ} (BOne : 1 ≤ B)
    (velocity : ∀ v : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖v edge‖ ≤ S) →
      (∀ atom : M.data.incidence.Atom,
        ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2))
    (tau : PositiveLayerWidth)
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau ∧ ∀ edge, ‖(state.1 edge).2‖ ≤ S)
    (centers : (Bd).data.incidence.Edge → Position d) (radius : ℝ)
    (localized : ∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius)
    (qCase : (I → Fin 2) → Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞)
    (branch : I → Fin 2)
    (caseLe : ∀ state, qCase branch state ≤ q (Section14RootSegment.stateRecover (Root) state))
    (caseSupport : ∀ state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch)
    {T : ℝ} (smallLog : epsilon < Real.exp (-1))
    (smallNear : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    (smallTube : epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T)
    (window : max 1 ((Reg).layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (Cv : ℝ) (cap : S ≤ |Real.log epsilon| ^ Cv)
    (phase : Boltzmann.PhasePoint d) (query : ℝ) (inputs : Inputs (RTr) d) :
    orderedIntegral (RTr) d id epsilon (sidedSpineTerminalKernel (RSp) d epsilon)
        (fun _ => freeTransport (-query) phase) (ActualTerminalExecutionOrder.terminalExecutionOrder (RTr))
        (fun state => maxwellianWeight (Boltzmann.layerBeta L beta ell) phase * qCase branch state) inputs ≤
      ENNReal.ofReal B * (ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) ^ Fintype.card I *
        (collisionLocalizationMass (beta / 8) d ^
          (genericThree (RSp) (tallyGainTerminal (regWf) (regNoEmpty) (regTop) (regRegular) pkg leavesP
            tallyNear branch)).card *
          volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau
            ((Finset.univ \ genericThree (RSp) (tallyGainTerminal (regWf) (regNoEmpty) (regTop) (regRegular) pkg
                leavesP tallyNear branch)).image
              (originalAtomEquiv (RTr) (tally_terminal_one (regWf) pkg.tally pkg.start pkg.peel (regNoEmpty))))))) := by
  have contactSupport : ∀ z ∈ copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d)
      epsilon, ∀ atom, z ∈ (Section14RootSegment.presentations (Root)
        (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
          (presentations atom)) atom).definition73RegularContactStateSet epsilon := by
    rintro z ⟨original, contact, rfl⟩
    exact Section14RootSegment.stateCopy_regularContact (Root) _ epsilon original contact
  exact tally_branch_le (regWf) (regNoEmpty) (regTop) (regRegular) pkg leavesP tallyNear farP branch hd he tau
    smallLog smallNear smallTube window betaPositive Cv S cap
    (fun t => terminalPresentations (RTr) (Section14RootSegment.presentations (Root)
      (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
        (presentations atom))) t)
    (fun t edge => centers (Section14RootSegment.originalEdge (Root)
      ((Section14RootSegment.edgeNaming (Root)).symm (ActualTerminalAllEdgeOrigin.terminalOriginalEdge (RTr) t edge))))
    radius (fun _ => freeTransport (-query) phase)
    (ActualProjectedClockDomain.projectedDomain M.data.layers tau _)
    (ActualProjectedClockDomain.measurableSet_projectedDomain _ _ _)
    (fun state => maxwellianWeight (Boltzmann.layerBeta L beta ell) phase * qCase branch state)
    (ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (fun x => branchDomination M uniqueRoot connected hasAtom noLinks singleLayer presentations LPositive
      betaPositive.le ellOne ellLe V subset q gaussian BOne velocity tau he support centers radius localized pkg
      qCase branch caseLe caseSupport (tallyBranchBlocks (regWf) pkg branch)
      (tallyBranchBlocks_steps (regWf) (regNoEmpty) pkg branch)
      (tallyGainTerminal (regWf) (regNoEmpty) (regTop) (regRegular) pkg leavesP tallyNear branch)
      (tallyBranchInd (regWf) (regNoEmpty) (regTop) (regRegular) pkg leavesP tallyNear farP branch hd he
        (fun _ => freeTransport (-query) phase)) phase query
      (fun i x' region => tallyBranchInd_one (regWf) (regNoEmpty) (regTop) (regRegular) pkg leavesP tallyNear farP
        branch hd he _ contactSupport (fun _ => freeTransport (-query) phase) i x' region) x)
    inputs

end Branch

/-! ## The per-piece bound -/

/-- **The per-piece (14.28) bound** (`Section14PieceBoundStatement`) for
`d ≥ 2` and `beta > 0`. -/
theorem section14PieceBound_of_spine (d Gamma : ℕ) (hd : 2 ≤ d) (T beta : ℝ) (positiveBeta : 0 < beta) :
    Section14PieceBoundStatement d Gamma T beta := by
  obtain ⟨C, CPositive, c, L1, L1One, K, KNonneg, eps1, eps1Positive, numerics⟩ :=
    pieceRateNumericsStatement_holds d Gamma (by omega) T beta positiveBeta
  refine ⟨C, CPositive, c, L1, L1One, K, KNonneg, eps1, eps1Positive, ?_⟩
  intro L p compatible layers sameGamma small horizon ell positive bounded M uniqueRoot connected hasAtom noLinks
    boundsEq atoms _ presentations width widthEq prefactor I _ pkg budget rhoBudget cardBudget nonThreeBudget
    V subset S one q measurableQ gaussian support centers radius localized phase
  obtain ⟨⟨smallLog, smallNearWidth, smallTube⟩, rate⟩ :=
    numerics L p compatible layers sameGamma small horizon width widthEq
  -- the layer and the width
  have epsPositive : 0 < p.epsilon := p.epsilon_positive
  have hi : M.data.layers.bounds.ellHi = ell := by rw [boundsEq]; rfl
  have lo : M.data.layers.bounds.ellLo = ell := by rw [boundsEq]; rfl
  have singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = ell := by
    intro atom
    have member := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).2
    omega
  have singleBounds : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi := by rw [hi, lo]
  have LOne : 1 ≤ L.1 := L1One.trans L.2
  have LPositive : 0 < p.L := by rw [layers]; omega
  have LReal : (0 : ℝ) < (L.1 : ℝ) := by exact_mod_cast LOne
  have tauPositive : (0 : ℝ) < (p.tau.1 : ℝ) := p.tau.2
  have tauLe : (p.tau.1 : ℝ) ≤ (width.1 : ℝ) := by
    rw [widthEq, le_div_iff₀ LReal, mul_comm]
    exact horizon
  have smallNear : p.epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d p.tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d p.tau))) :=
    smallNearWidth.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max
      (ActualCompositeWeakEventGain.thresholdCoefficient_mono d p.tau width tauLe)
      (oThresholdCoefficient_mono d p.tau width tauLe))))
  have ellReal : (ell : ℝ) ≤ (L.1 : ℝ) := by rw [← layers]; exact_mod_cast bounded
  have ellOneReal : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast positive
  have regHi : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).layers.bounds.ellHi = ell := hi
  have window : max 1 ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).layers.bounds.ellHi : ℝ) *
      (p.tau.1 : ℝ) ≤ T := by
    rw [regHi, max_eq_right ellOneReal]
    exact (mul_le_mul_of_nonneg_right ellReal tauPositive.le).trans horizon
  have cap := speed_le_log_rpow epsPositive smallLog one
  -- the Proposition 9.8 prefactor at the width
  obtain ⟨B, BOne, velocity, clock⟩ := clockPrefactor_budget M presentations p.tau width tauLe ell singleLayer
    prefactor (by linarith : (0 : ℝ) ≤ S)
  rw [widthEq] at clock
  -- the branches
  obtain ⟨qCase, _, caseLe, caseSupport, identity⟩ := maxwell_density_eq_branch_ordered M uniqueRoot connected
    hasAtom noLinks singleBounds Section14FixedTopOSite.fixedTopOSitePeel Section14FixedTopCutStepLaw.sidedSpineFlat
    (sidedSpine_of_tally pkg.tally pkg.start pkg.peel
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleBounds)).2
    (baseSmall_sidedSpine_of_tally pkg.tally pkg.start pkg.peel _) (by omega) epsPositive presentations pkg q
    measurableQ
  have rateBound := rate ell positive bounded M.data.incidence.atomCount atoms M.definition71Rho (Fintype.card I)
    (nonThreeAtoms pkg) budget rhoBudget cardBudget nonThreeBudget S one
  refine (identity _ _ phase 0).trans_le ((sum_branches_le _ _ _ ?_).trans rateBound)
  intro branch
  have one' := tally_terminal_one (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks
    singleBounds) pkg.tally pkg.start pkg.peel (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks)
  refine branch_rearrange (branch_piece_le M uniqueRoot connected hasAtom noLinks singleBounds presentations pkg hd
    epsPositive LPositive positiveBeta positive (by omega) V subset q gaussian BOne (velocity d) p.tau support centers
    radius localized qCase branch (caseLe branch) (caseSupport branch) smallLog smallNear smallTube window _ cap phase
    _ 0) ?_ ?_
  · exact (Finset.card_le_univ _).trans (le_of_eq ((Fintype.card_congr (originalAtomEquiv _ one')).trans
      Identity.card))
  · refine (clock _).trans (ofReal_mul_rpow_le ((le_max_left _ _).trans (le_max_left _ _)) ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_image_le.trans
      (tallyOmittedCount _ (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks)
        (Section14ChoiceTwoSpineComposition.section14RegularizedData_fixedEndsAreTop M uniqueRoot connected hasAtom
          noLinks) (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks) pkg _))) (by norm_num)

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
