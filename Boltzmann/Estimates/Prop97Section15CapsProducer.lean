module

public import Boltzmann.Estimates.Prop97C12ReductionOneExport
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface
public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales

/-!
# Proposition 9.7 at the Chapter 15 caps (cc)

Locked arXiv:2408.07818v3, proof of Proposition 6.3 assuming Proposition
15.1, Case 2 (printed p. 178), Definition 3.20 (printed pp. 31-32),
Proposition 3.25 (printed p. 35) and Proposition 9.7 (printed pp. 84-85).

Page 178 applies Proposition 9.7 to the artificial-root carrier with the
caps `artificialParameters parameters ℓ`: at the top layer `ℓ` particle cap
`3Λ_ℓ + 2` and cluster cap `3Λ_ℓ + 1`, recollision cap `2Γ`, and the
original caps `A_k`, `Λ_k` below `ℓ`.

The scale record of Proposition 3.25 is rigid for a fixed number of layers
(`A_L = ⌊|log ε|⌋`, `Λ_k = A_k^{10d}`, `A_{k-1} = Λ_k^{10d}`), so these caps
are not the `fParameters` of a record with `L` layers and the same `ε`.  They
are dominated by those of a record with `L + 1` layers:
`section15ShiftParameters` keeps the dimension, `τ`, `ε` and `C*`, puts
`A'_k = A_{k-1}` for `k ≥ 1` (so `A'_{L+1} = A_L` and the terminal rule is
unchanged) and takes the recollision cap `2Γ`.  For `1 ≤ k ≤ ℓ`,
`A_k ≤ Λ_k ≤ A_{k-1}`, and once `A_L ≥ 2` (that is `|log ε| ≥ 2`) also
`3Λ_ℓ + 2 ≤ Λ_ℓ^{10d} = A_{ℓ-1}`.  So the shared small-root clause package
of the Chapter 15 caps is a package of the shifted record at the same layer
`ℓ` (`section15_smallRootClauses_shift`).

Hence, with the published constants of `(L + 1, 2Γ)` and one threshold:
* `c12_prop97_section15Caps_export`: every regular qualified member of the
  Chapter 15 caps and every aligned input get an Output with the lower
  no-weak export, from the large-root Output for any caps
  (`c12_largeRoot_output_export`) and the small-root producer of the shifted
  record (`c12_small_root_export`);
* `c12_section15CapsStatement`: the tree's `Section15CapsStatement`, with
  explicit roots.

Nonclaims: the error family at the Chapter 15 caps is not treated; nothing
about the Section 9.2 rate, Proposition 6.3 or (3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule
open Boltzmann.HardSphere.Proposition97ErrorFinale
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

noncomputable section

/-! ## The record with one more layer -/

/-- The particle caps of the record with one more layer below. -/
def section15ShiftA (parameters : Proposition325Parameters) (k : ℕ) : ℕ :=
  if k = 0 then
    (parameters.A 0 ^ (10 * parameters.scaleDimension)) ^ (10 * parameters.scaleDimension)
  else parameters.A (k - 1)

theorem section15ShiftA_of_pos (parameters : Proposition325Parameters) {k : ℕ}
    (positive : 1 ≤ k) : section15ShiftA parameters k = parameters.A (k - 1) := by
  unfold section15ShiftA
  rw [ite_eq_right (by omega)]

/-- **The scale record with one more layer below**: the same dimension, `τ`,
`ε` and `C*`; `A'_k = A_{k-1}` for `k ≥ 1`, hence `A'_{L+1} = A_L`;
recollision cap `Γ'`. -/
def section15ShiftParameters (parameters : Proposition325Parameters) (Gamma : ℕ)
    (positive : 1 ≤ Gamma) : Proposition325Parameters where
  scaleDimension := parameters.scaleDimension
  L := parameters.L + 1
  L_positive := Nat.succ_le_succ (Nat.zero_le _)
  tau := parameters.tau
  epsilon := parameters.epsilon
  epsilon_positive := parameters.epsilon_positive
  epsilon_lt_one := parameters.epsilon_lt_one
  A := section15ShiftA parameters
  A_positive := by
    intro k _
    by_cases zero : k = 0
    · subst zero
      unfold section15ShiftA
      rw [ite_eq_left rfl]
      exact Nat.one_le_pow _ _
        (Nat.one_le_pow _ _ (parameters.A_positive 0 (Nat.zero_le _)))
    · rw [section15ShiftA_of_pos parameters (Nat.one_le_iff_ne_zero.mpr zero)]
      exact parameters.A_positive (k - 1) (by omega)
  Lambda := fun k => section15ShiftA parameters k ^ (10 * parameters.scaleDimension)
  A_terminal_spec := by
    intro s
    rw [section15ShiftA_of_pos parameters (by omega : 1 ≤ parameters.L + 1), Nat.add_sub_cancel]
    exact parameters.A_terminal_spec s
  Lambda_eq := fun _ _ => rfl
  A_previous_eq := by
    intro k lower upper
    show section15ShiftA parameters (k - 1) =
      (section15ShiftA parameters k ^ (10 * parameters.scaleDimension)) ^
        (10 * parameters.scaleDimension)
    by_cases one : k = 1
    · subst one
      simp [section15ShiftA]
    · rw [section15ShiftA_of_pos parameters (by omega : 1 ≤ k - 1),
        section15ShiftA_of_pos parameters lower,
        parameters.A_previous_eq (k - 1) (by omega) (by omega),
        parameters.Lambda_eq (k - 1) (by omega)]
  Gamma := Gamma
  Gamma_positive := positive
  Cstar := parameters.Cstar
  Cstar_positive := parameters.Cstar_positive

/-- The layer `ℓ` of the record with one more layer. -/
def section15ShiftLayer (parameters : Proposition325Parameters) (Gamma : ℕ)
    (positive : 1 ≤ Gamma) (ell : PositiveCumulantLayerIndex parameters.L) :
    PositiveCumulantLayerIndex (section15ShiftParameters parameters Gamma positive).L :=
  ⟨ell.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ell.2).1,
    (Finset.mem_Icc.mp ell.2).2.trans (Nat.le_succ _)⟩⟩

/-! ## Domination of the Chapter 15 caps -/

/-- On the layers `1 ≤ k ≤ ℓ`, the Chapter 15 caps are at most `A_{k-1}` and
`A_{k-1}^{10d}`, once `A_L ≥ 2`. -/
private theorem section15_caps_le_shift (parameters : Proposition325Parameters)
    (positiveDimension : 1 ≤ parameters.scaleDimension)
    (terminalTwo : 2 ≤ parameters.A parameters.L)
    (ell : PositiveCumulantLayerIndex parameters.L) {k : ℕ} (lower : 1 ≤ k)
    (upper : k ≤ ell.1) :
    (artificialParameters parameters ell).particleCap k ≤ parameters.A (k - 1) ∧
      (artificialParameters parameters ell).clusterCap k ≤
        parameters.A (k - 1) ^ (10 * parameters.scaleDimension) := by
  have kL : k ≤ parameters.L := upper.trans (Finset.mem_Icc.mp ell.2).2
  have exponent : 10 * parameters.scaleDimension ≠ 0 := by omega
  have previous := parameters.A_previous_eq k lower kL
  have lam := parameters.Lambda_eq k kL
  have particleLambda : parameters.A k ≤ parameters.Lambda k := by
    rw [lam]
    exact Nat.le_self_pow exponent _
  have lambdaPrevious : parameters.Lambda k ≤ parameters.A (k - 1) := by
    rw [previous]
    exact Nat.le_self_pow exponent _
  have previousPower : parameters.A (k - 1) ≤
      parameters.A (k - 1) ^ (10 * parameters.scaleDimension) :=
    Nat.le_self_pow exponent _
  by_cases top : k = ell.1
  · have terminal : parameters.A parameters.L ≤ parameters.A k := by
      rw [Boltzmann.Estimates.proposition325_A_eq_terminal_pow parameters kL]
      exact Nat.le_self_pow (pow_ne_zero _ (pow_ne_zero _ (by omega))) _
    have lambdaTwo : 2 ≤ parameters.Lambda k := terminalTwo.trans (terminal.trans particleLambda)
    have square : 4 ≤ parameters.Lambda k * parameters.Lambda k :=
      Nat.mul_le_mul lambdaTwo lambdaTwo
    have small : 3 * parameters.Lambda k + 2 ≤ parameters.Lambda k ^ 3 :=
      calc
        3 * parameters.Lambda k + 2 ≤ 4 * parameters.Lambda k := by omega
        _ ≤ parameters.Lambda k * parameters.Lambda k * parameters.Lambda k :=
          Nat.mul_le_mul_right _ square
        _ = parameters.Lambda k ^ 3 := by ring
    have cube : parameters.Lambda k ^ 3 ≤
        parameters.Lambda k ^ (10 * parameters.scaleDimension) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have bound : 3 * parameters.Lambda k + 2 ≤ parameters.A (k - 1) := by
      rw [previous]
      exact small.trans cube
    have particle : (artificialParameters parameters ell).particleCap k =
        3 * parameters.Lambda k + 2 := by
      dsimp only [artificialParameters]
      rw [ite_eq_left top, ← top]
    have cluster : (artificialParameters parameters ell).clusterCap k =
        3 * parameters.Lambda k + 1 := by
      dsimp only [artificialParameters]
      rw [ite_eq_left top, ← top]
    rw [particle, cluster]
    exact ⟨bound, (by omega : 3 * parameters.Lambda k + 1 ≤ 3 * parameters.Lambda k + 2).trans
      (bound.trans previousPower)⟩
  · have particle : (artificialParameters parameters ell).particleCap k = parameters.A k := by
      dsimp only [artificialParameters]
      rw [ite_eq_right top]
    have cluster : (artificialParameters parameters ell).clusterCap k = parameters.Lambda k := by
      dsimp only [artificialParameters]
      rw [ite_eq_right top]
    rw [particle, cluster]
    exact ⟨particleLambda.trans lambdaPrevious, lambdaPrevious.trans previousPower⟩

private theorem carrier_mono {data : MoleculeData} {h : data.WellFormed}
    {layer : AtomLayer data.layers.bounds} {rootCap clusterCap recollisionCap rootCap'
      clusterCap' : ℕ}
    (bounded : ExactLayerCarrierBounded data h layer rootCap clusterCap recollisionCap)
    (rootLe : rootCap ≤ rootCap') (clusterLe : clusterCap ≤ clusterCap') :
    ExactLayerCarrierBounded data h layer rootCap' clusterCap' recollisionCap :=
  ⟨bounded.1.trans rootLe, fun component => (bounded.2.1 component).trans clusterLe,
    fun cluster => ⟨(bounded.2.2 cluster).1.trans clusterLe, (bounded.2.2 cluster).2⟩⟩

/-- **The small-root clause package of the Chapter 15 caps is a package of the
record with one more layer**, at the same layer `ℓ`, once `A_L ≥ 2`. -/
theorem section15_smallRootClauses_shift (parameters : Proposition325Parameters)
    (positiveDimension : 1 ≤ parameters.scaleDimension)
    (terminalTwo : 2 ≤ parameters.A parameters.L) (positive : 1 ≤ 2 * parameters.Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L) {source : InitialGainMolecule}
    (clauses : SmallRootClauses (artificialParameters parameters ell) source) :
    SmallRootClauses ((section15ShiftParameters parameters (2 * parameters.Gamma)
        positive).fParameters (section15ShiftLayer parameters (2 * parameters.Gamma)
          positive ell)) source := by
  refine
    { lowest := clauses.lowest
      highest := clauses.highest
      lifespans := clauses.lifespans
      carrier := fun layer => ?_
      clauseB := clauses.clauseB
      forests := clauses.forests
      lowerD := clauses.lowerD
      noTwo := clauses.noTwo
      atMostTwo := clauses.atMostTwo
      loopless := clauses.loopless }
  have range := Finset.mem_Icc.mp layer.2
  have lowest := clauses.lowest
  have highest : source.molecule.data.layers.bounds.ellHi = ell.1 := clauses.highest
  have lower : 1 ≤ layer.1 := by omega
  have upper : layer.1 ≤ ell.1 := by omega
  obtain ⟨particle, cluster⟩ :=
    section15_caps_le_shift parameters positiveDimension terminalTwo ell lower upper
  refine carrier_mono (clauses.carrier layer) ?_ ?_
  · show _ ≤ section15ShiftA parameters layer.1
    rw [section15ShiftA_of_pos parameters lower]
    exact particle
  · show _ ≤ section15ShiftA parameters layer.1 ^ (10 * parameters.scaleDimension)
    rw [section15ShiftA_of_pos parameters lower]
    exact cluster

/-! ## Proposition 9.7 at the Chapter 15 caps -/

/-- An `Output` is an `OutputAtRoots` for every explicit root set of the same
source: the root count is `rootCard` (`q97_qualified_rootCard_eq`). -/
theorem nonempty_outputAtRoots_of_output {constants : Constants}
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {input : QualifiedSourceInput source family d epsilon} (roots : ExplicitRoots source)
    (output : Output constants input) : Nonempty (OutputAtRoots constants roots input) := by
  have hroot := q97_qualified_rootCard_eq roots
  have hloss : errorLossAtRoots constants family roots = errorLoss constants family source := by
    cases family <;> simp [errorLossAtRoots, errorLoss, hroot]
  refine ⟨{
    word := output.word
    legal := output.legal
    leafCount := output.leafCount
    classified := output.classified
    paidOnce := output.paidOnce
    estimate := fun leaf => ?_ }⟩
  have hest := output.estimate leaf
  unfold NineFiftyOne at hest
  unfold NineFiftyOneAtRoots
  rw [hloss, ← hroot]
  exact hest

/-- **Proposition 9.7 at the Chapter 15 caps for the regular family, with the
lower no-weak export**, for the published constants of `(L + 1, 2Γ)` and one
threshold. -/
theorem c12_prop97_section15Caps_export (d Gamma L : ℕ) (dimension : 2 ≤ d) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (carrier : InitialGainMolecule),
            QualifiedMember (artificialParameters parameters ell) .regular carrier →
            ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              ∃ output : Output constants.toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  obtain ⟨constants, caseBase, thirteen, _relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary_export d (L + 1) (2 * Gamma) dimension
      (Nat.succ_pos L)
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := c12_small_root_export d (L + 1)
    (2 * Gamma) dimension constants thirteen epsilonZero positive complementary
  refine ⟨constants, caseBase, min epsilonOne (Real.exp (-2)),
    lt_min onePositive (Real.exp_pos _), (min_le_left _ _).trans (oneLe.trans small), ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell carrier member input aligned
  have logTwo : (2 : ℝ) ≤ |Real.log parameters.epsilon| := by
    have below : parameters.epsilon < Real.exp (-2) := epsilonSmall.trans_le (min_le_right _ _)
    have logBound : Real.log parameters.epsilon ≤ -2 :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr below.le
    rw [abs_of_nonpos (by linarith)]
    linarith
  by_cases range : (rootCard carrier : ℝ) < constants.cTwelve⁻¹ * (carrier.definition71Rho : ℝ)
  · have terminalTwo : 2 ≤ parameters.A parameters.L :=
      (parameters.A_terminal_spec 2).2 (by exact_mod_cast logTwo)
    have sameDimension : parameters.scaleDimension = d := compatible
    have positiveDimension : 1 ≤ parameters.scaleDimension := by omega
    have gammaPositive : 1 ≤ 2 * parameters.Gamma := by
      have one := parameters.Gamma_positive
      omega
    have clauses := section15_smallRootClauses_shift parameters positiveDimension terminalTwo
      gammaPositive ell (SmallRootClauses.of_regular member)
    exact smallRoot (section15ShiftParameters parameters (2 * parameters.Gamma) gammaPositive)
      compatible (by show parameters.L + 1 = L + 1; rw [sameL])
      (by show 2 * parameters.Gamma = 2 * Gamma; rw [sameGamma])
      (epsilonSmall.trans_le (min_le_left _ _))
      (section15ShiftLayer parameters (2 * parameters.Gamma) gammaPositive ell) carrier clauses
      range input aligned
  · exact c12_largeRoot_output_export constants hbase largeRootGain member (le_of_not_gt range)
      (by linarith) input

/-- **The Chapter 15 caps statement of the Section 15 tree** (`Section15CapsStatement`):
one case base, then per `L` constants and a threshold, and Proposition 9.7 with
explicit roots for every regular qualified member of the Chapter 15 caps.  For
`d < 2` there is no qualified input. -/
theorem c12_section15CapsStatement (d Gamma : ℕ) :
    Boltzmann.Estimates.Section15QuantitativeTree.Section15CapsStatement d Gamma := by
  refine ⟨68719476736, by norm_num, fun L => ?_⟩
  by_cases dimension : 2 ≤ d
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, producer⟩ :=
      c12_prop97_section15Caps_export d Gamma L dimension
    refine ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, ?_⟩
    intro parameters compatible sameL sameGamma small ell carrier member roots input aligned
    obtain ⟨output, _⟩ :=
      producer parameters compatible sameL sameGamma small ell carrier member input aligned
    exact nonempty_outputAtRoots_of_output roots output
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, _⟩ :=
      c12_prop97_section15Caps_export 2 Gamma L le_rfl
    refine ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, ?_⟩
    intro _ _ _ _ _ _ _ _ _ input _
    exact absurd input.dimension dimension

end

end Boltzmann.HardSphere.Proposition97Qualified
