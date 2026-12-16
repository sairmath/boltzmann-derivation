module

public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBound
public import Boltzmann.Estimates.Prop1213ActualHalfWitnessBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCost
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Paying the actual sparse classifier and its free continuation

The same original qualified member supplies its atom cap.  Every actual
tally on its literal free output has the published bounded-slot classifier
cost.  The original rho/C12 threshold is rounded only once; its polynomial
rounding factor costs at most 262144 to the original atom count.  The factor
8 already pays the certified free refinement and its final port profile.

All constants and the logarithmic threshold precede the epsilon-bearing
record.  The atom-empty source has a genuine one-case classifier.  This
pays one sparse/free/profile stage, not an entire operation word, an E
pre-split, a gain lower bound, or an analytic estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree.P818 MoleculeData.GeneralCutComponents

noncomputable section

private theorem sparse_rounding_polynomial_le (m : ℕ) (positive : 1 ≤ m) :
    1920 * (m : ℝ) ^ 7 + 1 ≤ (262144 : ℝ) ^ m := by
  have seventh : m ^ 7 ≤ 128 ^ m := by
    calc
      m ^ 7 ≤ (2 ^ m) ^ 7 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 7
      _ = 128 ^ m := by
        rw [← pow_mul, Nat.mul_comm m 7, pow_mul]
        norm_num
  have one : 1 ≤ m ^ 7 := Nat.one_le_pow _ _ (by omega)
  have factor : 1921 ≤ 2048 ^ m := by
    calc
      1921 ≤ 2048 := by norm_num
      _ ≤ 2048 ^ m := by
        simpa only [pow_one] using
          (Nat.pow_le_pow_right (show 0 < 2048 by norm_num) positive)
  have bound : 1920 * m ^ 7 + 1 ≤ 262144 ^ m := by
    calc
      1920 * m ^ 7 + 1 ≤ 1921 * m ^ 7 := by omega
      _ ≤ 1921 * 128 ^ m := Nat.mul_le_mul_left 1921 seventh
      _ ≤ 2048 ^ m * 128 ^ m := Nat.mul_le_mul_right _ factor
      _ = 262144 ^ m := by rw [← mul_pow]; norm_num
  exact_mod_cast bound

private theorem scalar_sparse_cost_le (m B : ℕ) (r t : ℝ)
    (positive : 1 ≤ m) (nonnegative : 0 ≤ r) (one : 1 ≤ t)
    (baseBound : 1920 * (m : ℝ) ^ 7 + 1 ≤ t ^ (7 * B + 1)) :
    (1920 * (m : ℝ) ^ 7 + 1) ^ (⌊r⌋₊ + 1) ≤
      (262144 : ℝ) ^ m * t ^ ((7 * (B : ℝ) + 1) * r) := by
  let a : ℝ := 1920 * (m : ℝ) ^ 7 + 1
  let k : ℕ := ⌊r⌋₊ + 1
  let H : ℝ := t ^ ((7 * (B : ℝ) + 1) * r)
  have aOne : 1 ≤ a := by
    have power : 0 ≤ (m : ℝ) ^ 7 := pow_nonneg (Nat.cast_nonneg m) _
    dsimp only [a]
    linarith
  have aPositive : 0 < a := lt_of_lt_of_le zero_lt_one aOne
  have tNonnegative : 0 ≤ t := zero_le_one.trans one
  have rounding : (k : ℝ) ≤ r + 1 := by
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_one]
    simpa only [add_comm] using add_le_add_right (Nat.floor_le nonnegative) 1
  have growth : a ^ r ≤ H := by
    calc
      a ^ r ≤ (t ^ (7 * B + 1)) ^ r :=
        Real.rpow_le_rpow aPositive.le baseBound nonnegative
      _ = H := by
        dsimp only [H]
        rw [← Real.rpow_natCast t (7 * B + 1), ← Real.rpow_mul tNonnegative]
        congr 1
        push_cast
        ring
  have rounded : a ^ k ≤ a * H := by
    calc
      a ^ k ≤ a ^ (r + 1) := by
        rw [← Real.rpow_natCast a k]
        exact Real.rpow_le_rpow_of_exponent_le aOne rounding
      _ = a * a ^ r := by
        rw [Real.rpow_add aPositive, Real.rpow_one]
        ring
      _ ≤ a * H := mul_le_mul_of_nonneg_left growth aPositive.le
  exact rounded.trans
    (mul_le_mul_of_nonneg_right (sparse_rounding_polynomial_le m positive)
      (Real.rpow_nonneg tNonnegative _))

/-- The single actual sparse/free/profile cost body. Scalar threshold
payment is discharged by the two concrete public consumers below. -/
private theorem actual_sparse_classifier_case_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (coefficient : ℝ) (coefficientNonnegative : 0 ≤ coefficient) :
    let K : ℕ := L * (Gamma + 2)
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let _T : ℝ := max 2 (1921 * (K : ℝ) ^ 7)
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (target : MoleculeData) (trace : ODeletionPrefix source.molecule.data target)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (A : Finset target.incidence.Atom),
        let wf : target.WellFormed := trace.target_wellFormed
        let F := generalCutOutputData target wf A true
        let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
        let nativeD := q1218_actual_prefix_splittingData trace sourceD
        let freeD := p1218_actual_output_splittingData target wf A true nativeD
        ∀ (r : ℝ) (_nonnegative : 0 ≤ r)
          (_exponentPaid : (7 * (B : ℝ) + 1) * r ≤
            coefficient * (source.definition71Rho : ℝ))
          (tally : F.incidence.proposition1217Tally),
          let k := Nat.succ ⌊r⌋₊
          let splitting := q1217ActualSparseWitnessSplitting freeD tally k
          ((splitting.numCases * 8 ^ source.molecule.data.incidence.atomCount : ℕ) : ℝ) ≤
            (2097152 : ℝ) ^ source.molecule.data.incidence.atomCount *
              |Real.log parameters.epsilon| ^ (coefficient * (source.definition71Rho : ℝ)) := by
  intro K B T
  have tTwo : 2 ≤ T := le_max_left _ _
  have tOne : 1 ≤ T := by linarith
  have tNonnegative : 0 ≤ T := zero_le_one.trans tOne
  refine ⟨Real.exp (-T), Real.exp_pos _, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (neg_nonpos.mpr tNonnegative)).trans_eq Real.exp_zero
  · intro parameters compatible sameL sameGamma small ell source _lowest _highest _lifespans _carrier _clauseB
      _forests target trace originalD _originalEpsilon A wf F sourceD nativeD freeD
      r rNonnegative exponentPaid tally k splitting
    let m := source.molecule.data.incidence.atomCount
    let t := |Real.log parameters.epsilon|
    have logNonpositive : Real.log parameters.epsilon ≤ 0 :=
      (Real.log_nonpos_iff parameters.epsilon_positive.le).mpr parameters.epsilon_lt_one.le
    have logBound : Real.log parameters.epsilon ≤ -T :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr small.le
    have threshold : T ≤ t := by
      dsimp only [t]
      rw [abs_of_nonpos logNonpositive]
      linarith
    have logOne : 1 ≤ t := tOne.trans threshold
    have logPolynomial : 1921 * (K : ℝ) ^ 7 ≤ t :=
      (le_max_right _ _).trans threshold
    have cap : (m : ℝ) ≤ (K : ℝ) * t ^ B := by
      simpa only [m, K, B, t] using
        (q97_actual_atom_count_log_bound_of_source_clauses d L Gamma dimension parameters
          compatible sameL sameGamma ell source _lowest _highest _lifespans _carrier _clauseB _forests)
    let embedding := (outputAtomEmbedding target wf A true).trans
      trace.retainedAtomEmbedding
    have atomBound : F.incidence.atomCount ≤ m := by
      simpa only [Identity.card, m] using
        (Fintype.card_le_of_injective embedding embedding.injective)
    have startBound : tally.start.card ≤ F.incidence.atomCount := by
      simpa only [Finset.card_univ, Identity.card] using
        (Finset.card_le_card (Finset.subset_univ tally.start))
    have cases : splitting.numCases ≤ (1920 * m ^ 7 + 1) ^ k := by
      have originalCost := q1217_actual_sparse_witness_splitting_cost freeD tally k
      have wfF := generalCutOutputData_wellFormed target wf A true
      rw [F.incidence.portCount_eq_four_mul_atomCount
        wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts] at originalCost
      have polynomial :
          tally.start.card * (30 * F.incidence.atomCount ^ 3 *
            (4 * F.incidence.atomCount) ^ 3) + 1 ≤ 1920 * m ^ 7 + 1 := by
        calc
          tally.start.card * (30 * F.incidence.atomCount ^ 3 *
              (4 * F.incidence.atomCount) ^ 3) + 1
              ≤ F.incidence.atomCount * (30 * F.incidence.atomCount ^ 3 *
                  (4 * F.incidence.atomCount) ^ 3) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ startBound) 1
          _ = 1920 * F.incidence.atomCount ^ 7 + 1 := by ring
          _ ≤ 1920 * m ^ 7 + 1 := Nat.add_le_add_right
            (Nat.mul_le_mul_left 1920 (Nat.pow_le_pow_left atomBound 7)) 1
      exact originalCost.trans (Nat.pow_le_pow_left polynomial k)
    have countPaid : (splitting.numCases : ℝ) ≤ (262144 : ℝ) ^ m *
        t ^ (coefficient * (source.definition71Rho : ℝ)) := by
      by_cases zero : m = 0
      · have oneCase : splitting.numCases ≤ 1 := by
          simpa only [zero, zero_pow (by norm_num : 7 ≠ 0), mul_zero,
            zero_add, one_pow] using cases
        have logarithmPaid : 1 ≤ t ^ (coefficient * (source.definition71Rho : ℝ)) :=
          Real.one_le_rpow logOne (mul_nonneg coefficientNonnegative (Nat.cast_nonneg _))
        calc
          (splitting.numCases : ℝ) ≤ 1 := by exact_mod_cast oneCase
          _ ≤ (262144 : ℝ) ^ m * t ^ (coefficient * (source.definition71Rho : ℝ)) := by
            simpa only [zero, pow_zero, one_mul] using logarithmPaid
      · have positiveM : 1 ≤ m := by omega
        have onePower : (1 : ℝ) ≤ (m : ℝ) ^ 7 :=
          one_le_pow₀ (by exact_mod_cast positiveM)
        have baseBound : 1920 * (m : ℝ) ^ 7 + 1 ≤ t ^ (7 * B + 1) := by
          calc
            1920 * (m : ℝ) ^ 7 + 1 ≤ 1921 * (m : ℝ) ^ 7 := by linarith
            _ ≤ 1921 * ((K : ℝ) * t ^ B) ^ 7 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) cap 7)
                (by norm_num)
            _ = (1921 * (K : ℝ) ^ 7) * (t ^ B) ^ 7 := by ring
            _ ≤ t * (t ^ B) ^ 7 := mul_le_mul_of_nonneg_right logPolynomial
              (pow_nonneg (pow_nonneg (zero_le_one.trans logOne) _) _)
            _ = t ^ (7 * B + 1) := by
              rw [← pow_mul, pow_succ, Nat.mul_comm B 7]
              ring
        have realCases : (splitting.numCases : ℝ) ≤
            (1920 * (m : ℝ) ^ 7 + 1) ^ k := by exact_mod_cast cases
        have exactThreshold : k = ⌊r⌋₊ + 1 := rfl
        rw [exactThreshold] at realCases
        have paid := scalar_sparse_cost_le m B r t positiveM rNonnegative logOne baseBound
        have exponentBound : t ^ ((7 * (B : ℝ) + 1) * r) ≤
            t ^ (coefficient * (source.definition71Rho : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le logOne exponentPaid
        exact realCases.trans (paid.trans
          (mul_le_mul_of_nonneg_left exponentBound (pow_nonneg (by norm_num) m)))
    change ((splitting.numCases * 8 ^ m : ℕ) : ℝ) ≤
      (2097152 : ℝ) ^ m * t ^ (coefficient * (source.definition71Rho : ℝ))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (splitting.numCases : ℝ) * (8 : ℝ) ^ m ≤
          ((262144 : ℝ) ^ m * t ^ (coefficient * (source.definition71Rho : ℝ))) * (8 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right countPaid (pow_nonneg (by norm_num) _)
      _ = (2097152 : ℝ) ^ m * t ^ (coefficient * (source.definition71Rho : ℝ)) := by
        rw [mul_right_comm, ← mul_pow]
        norm_num

/-- Pay the SAME actual selected-half sparse threshold from the original
source clauses. The canonical selector itself supplies s ≤ original rho;
no desired atom, classifier or charge budget is an input. -/
theorem actual_half_sparse_classifier_uniform_case_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (Kselect : LayerSelectionConstants) (sixTwo : 2 ≤ Kselect.cSix) :
    let _K : ℕ := L * (Gamma + 2)
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let Cstar : ℝ := (7 * (B : ℝ) + 1) / 160
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
        (R : N.data.layers.Refinement)
        (upper : q1213OriginalHalfUpper N R parameters.Gamma Kselect)
        (lower : q1213OriginalHalfLower upper)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon),
        let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
        let F := generalCutOutputData N.data N.wellFormed A true
        let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
        let nativeD := q1218_actual_prefix_splittingData trace sourceD
        let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true nativeD
        let s := lower.rhoThird
        let k := ⌊(s : ℝ) / 160⌋₊ + 1
        ∀ tally : F.incidence.proposition1217Tally,
          let splitting := q1217ActualSparseWitnessSplitting freeD tally k
          ((splitting.numCases * 8 ^ source.molecule.data.incidence.atomCount : ℕ) : ℝ) ≤
            (2097152 : ℝ) ^ source.molecule.data.incidence.atomCount *
              |Real.log parameters.epsilon| ^ (Cstar * (source.definition71Rho : ℝ)) := by
  intro _K B Cstar
  have coefficientNonnegative : 0 ≤ Cstar := by
    dsimp only [Cstar]
    positivity
  have packet := actual_sparse_classifier_case_cost_of_source_clauses
    d L Gamma dimension Cstar coefficientNonnegative
  dsimp only at packet
  obtain ⟨epsilon0, positive, atMostOne, paid⟩ := packet
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source _lowest _highest _lifespans _carrier _clauseB
    _forests N trace R upper lower originalD originalEpsilon A F sourceD nativeD freeD s k tally splitting
  have nativeBudget := q1213_half_witness_budget_le_rho N R upper lower sixTwo
  have rhoRead := q1213_actual_prefix_original_rho source.molecule N trace _forests
  rw [rhoRead] at nativeBudget
  have corrected : source.molecule.definition71Rho ≤ source.definition71Rho := by
    rw [source.definition71Rho_eq]
    omega
  have sourceBudget : s ≤ source.definition71Rho := nativeBudget.trans corrected
  have nonnegative : 0 ≤ (s : ℝ) / 160 := div_nonneg (Nat.cast_nonneg s) (by norm_num)
  have exponentPaid : (7 * (B : ℝ) + 1) * ((s : ℝ) / 160) ≤
      Cstar * (source.definition71Rho : ℝ) := by
    calc
      (7 * (B : ℝ) + 1) * ((s : ℝ) / 160) = Cstar * (s : ℝ) := by
        dsimp only [Cstar]
        ring
      _ ≤ Cstar * (source.definition71Rho : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sourceBudget) coefficientNonnegative
  have actual := paid parameters compatible sameL sameGamma small ell source
    _lowest _highest _lifespans _carrier _clauseB _forests N.data trace originalD originalEpsilon A
    ((s : ℝ) / 160) nonnegative exponentPaid tally
  exact actual


/-- Pay the same actual sparse classifier on the supplied atom selection.
The original half-witness budget supplies the exponent payment independently
of this selection; no desired classifier or corrected-rho budget is assumed. -/
theorem actual_some_band_sparse_classifier_uniform_case_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (Kselect : LayerSelectionConstants) (sixTwo : 2 ≤ Kselect.cSix) :
    let _K : ℕ := L * (Gamma + 2)
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let Cstar : ℝ := (7 * (B : ℝ) + 1) / 160
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
        (R : N.data.layers.Refinement)
        (upper : q1213OriginalHalfUpper N R parameters.Gamma Kselect)
        (lower : q1213OriginalHalfLower upper)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (A : Finset N.data.incidence.Atom),
        let F := generalCutOutputData N.data N.wellFormed A true
        let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
        let nativeD := q1218_actual_prefix_splittingData trace sourceD
        let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true nativeD
        let s := lower.rhoThird
        let k := ⌊(s : ℝ) / 160⌋₊ + 1
        ∀ tally : F.incidence.proposition1217Tally,
          let splitting := q1217ActualSparseWitnessSplitting freeD tally k
          ((splitting.numCases * 8 ^ source.molecule.data.incidence.atomCount : ℕ) : ℝ) ≤
            (2097152 : ℝ) ^ source.molecule.data.incidence.atomCount *
              |Real.log parameters.epsilon| ^ (Cstar * (source.definition71Rho : ℝ)) := by
  intro _K B Cstar
  have coefficientNonnegative : 0 ≤ Cstar := by
    dsimp only [Cstar]
    positivity
  have packet := actual_sparse_classifier_case_cost_of_source_clauses
    d L Gamma dimension Cstar coefficientNonnegative
  dsimp only at packet
  obtain ⟨epsilon0, positive, atMostOne, paid⟩ := packet
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source _lowest _highest _lifespans _carrier _clauseB
    _forests N trace R upper lower originalD originalEpsilon A F sourceD nativeD freeD s k tally splitting
  have nativeBudget := q1213_half_witness_budget_le_rho N R upper lower sixTwo
  have rhoRead := q1213_actual_prefix_original_rho source.molecule N trace _forests
  rw [rhoRead] at nativeBudget
  have corrected : source.molecule.definition71Rho ≤ source.definition71Rho := by
    rw [source.definition71Rho_eq]
    omega
  have sourceBudget : s ≤ source.definition71Rho := nativeBudget.trans corrected
  have nonnegative : 0 ≤ (s : ℝ) / 160 := div_nonneg (Nat.cast_nonneg s) (by norm_num)
  have exponentPaid : (7 * (B : ℝ) + 1) * ((s : ℝ) / 160) ≤
      Cstar * (source.definition71Rho : ℝ) := by
    calc
      (7 * (B : ℝ) + 1) * ((s : ℝ) / 160) = Cstar * (s : ℝ) := by
        dsimp only [Cstar]
        ring
      _ ≤ Cstar * (source.definition71Rho : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sourceBudget) coefficientNonnegative
  have actual := paid parameters compatible sameL sameGamma small ell source
    _lowest _highest _lifespans _carrier _clauseB _forests N.data trace originalD originalEpsilon A
    ((s : ℝ) / 160) nonnegative exponentPaid tally
  exact actual


end
end Boltzmann.HardSphere.Proposition97Qualified
