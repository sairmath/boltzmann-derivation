module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource
public import Boltzmann.Estimates.Section92ActualWordGaussianAllocation

/-!
# The weighted Covered source on the same actual word graph

The literal native PLUS payload keeps its original support, clocks, links
and single initial gain. Compensating exactly one fifth of its original
bottom Gaussian leaves the actual word's Gaussian budget. On the SAME
parameterProjection theta graph branch of (9.75), the published allocation
reserves one twentieth of the original end energy and one tenth of the
complete signed terminal energy, including empty components.

The coefficient retains the original lineCount. This is the weighted-Q
amplitude for the actual primitive and whole-J integral consumer, not a
line-count payment, a whole word rate, or a new source measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitude

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open Section92ActualCoveredOriginalPlusSource Section92ActualWordGaussianAllocation
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The SAME original masked PLUS payload with its specified bottom-energy
compensation. No gain or physical clock factor is added. -/
def coveredWeightedPlusPayload (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  fun raw => coveredPlusPayload p hd two f0 finite input raw *
    ENNReal.ofReal (Real.exp ((beta / 5) *
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2))

/-- Actual strictly earlier Covered measurability supplies the weighted
source needed by the word reordering formula. -/
theorem measurable_coveredWeightedPlusPayload
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedPlusPayload p hd two f0 finite input beta) := by
  have energy : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  exact (measurable_coveredPlusPayload p hd two f0 finite input beta q ell before highest).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.mul energy).exp)

private theorem coveredWeightedPlusPayload_le_bottomGaussian
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 5) *
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) := by
  let M := source.molecule.data.incidence
  let E : ℝ := ∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
  let C : ℝ := source.gain.factor d p.epsilon * (Bq + 1) ^ M.lineCount
  have carrier : (∑ edge : M.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) = E := by
    change (∑ edge : M.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) =
      ∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
    refine Finset.sum_bij (fun edge _ => edge.val) ?_ ?_ ?_ ?_
    · intro edge _
      exact edge.property
    · intro first _ second _ same
      exact Subtype.ext same
    · intro edge member
      exact ⟨⟨edge, member⟩, Finset.mem_univ _, rfl⟩
    · intro edge _
      rfl
  have amplitude := coveredPlusPayload_le_original_gaussian
    p hd two f0 finite input tau_same beta betaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound raw
  rw [carrier] at amplitude
  have coefficientNonnegative : 0 ≤ C :=
    mul_nonneg (source.gain.factor_pos d p.epsilon_positive).le
      (pow_nonneg (by linarith) _)
  have weighted : coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(beta / 5) * E)) := by
    calc
      _ ≤ ENNReal.ofReal (source.gain.factor d p.epsilon *
            ((Bq + 1) ^ M.lineCount * Real.exp (-(2 * beta / 5) * E))) *
            ENNReal.ofReal (Real.exp ((beta / 5) * E)) :=
        mul_le_mul' amplitude le_rfl
      _ = ENNReal.ofReal (C * Real.exp (-(beta / 5) * E)) := by
        rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
        congr 1
        calc
          _ = C * (Real.exp (-(2 * beta / 5) * E) *
              Real.exp ((beta / 5) * E)) := by dsimp only [C]; ring
          _ = C * Real.exp (-(beta / 5) * E) := by
            rw [← Real.exp_add]
            congr 2
            ring
      _ = _ := ENNReal.ofReal_mul coefficientNonnegative
  exact weighted

private theorem realGaussianAllocation_toENNReal {ι : Type*} [Fintype ι]
    (beta bottomEnergy endEnergy : ℝ) (signedEnergy : ι → ℝ)
    (allocation : Real.exp (-(beta / 5) * bottomEnergy) ≤
      Real.exp (-((beta / 5) / 4) * endEnergy) *
        ∏ terminal, Real.exp (-((beta / 5) / 2) * signedEnergy terminal)) :
    ENNReal.ofReal (Real.exp (-(beta / 5) * bottomEnergy)) ≤
      ENNReal.ofReal (Real.exp (-(beta / 20) * endEnergy)) *
        ∏ terminal, ENNReal.ofReal (Real.exp (-(beta / 10) * signedEnergy terminal)) := by
  have quarter : (beta / 5) / 4 = beta / 20 := by ring
  have half : (beta / 5) / 2 = beta / 10 := by ring
  rw [quarter, half] at allocation
  have allocationNN := ENNReal.ofReal_le_ofReal allocation
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)] at allocationNN
  exact allocationNN

private theorem coefficient_allocation {payload coefficient bottom reserve terminals : ℝ≥0∞}
    (weighted : payload ≤ coefficient * bottom)
    (allocation : bottom ≤ reserve * terminals) :
    payload ≤ coefficient * reserve * terminals := by
  rw [mul_assoc]
  exact weighted.trans (mul_le_mul_right allocation coefficient)

theorem bottomGaussian_le_wordTerminalGaussian
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta)
    {constants : Constants} (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations) :
    let trace := output.word.trace leaf.1
    let tree := (wordSpine output leaf no33B).1
    let target := output.word.target leaf.1
    let transported := trace.stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    ENNReal.ofReal (Real.exp (-(beta / 5) *
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-(beta / 20) *
        ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent tree,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) := by
  intro trace tree target transported fixed star
  with_reducible exact (@realGaussianAllocation_toENNReal (TerminalComponent tree)
    (terminalComponentFintype tree) beta
    (∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)
    (∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)
    (fun terminal : TerminalComponent tree =>
      (∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2)
    (word_terminal_gaussian_with_original_end_reserve
      output leaf no33B choices orientations input.presentations
        (parameterProjection (wordSpine output leaf no33B).2 d theta) raw graph
          (beta / 5) (div_nonneg betaNonnegative (by norm_num))))

/-- The actual (9.75) graph branch of the weighted original source has
the original-end reserve and the complete SAME-tree terminal allocation.
The parameter is the literal projection of theta throughout the proof. -/
theorem coveredWeightedPlusPayload_graph_le_gaussian
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    {constants : Constants} (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let trace := output.word.trace leaf.1
    let tree := (wordSpine output leaf no33B).1
    let target := output.word.target leaf.1
    let transported := trace.stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    (if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0) ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 20) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent tree,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) := by
  intro trace tree target transported fixed star
  by_cases graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations
  · rw [ite_eq_left graph]
    let M := source.molecule.data.incidence
    let E : ℝ := ∑ edge ∈ M.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
    let C : ℝ := source.gain.factor d p.epsilon * (Bq + 1) ^ M.lineCount
    have weighted : coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(beta / 5) * E)) :=
      coveredWeightedPlusPayload_le_bottomGaussian p hd two f0 finite input tau_same
        beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound raw
    have allocationNN := bottomGaussian_le_wordTerminalGaussian p input beta betaPositive.le
      output leaf no33B choices orientations theta raw graph
    with_reducible exact (@coefficient_allocation
      (coveredWeightedPlusPayload p hd two f0 finite input beta raw) (ENNReal.ofReal C)
      (ENNReal.ofReal (Real.exp (-(beta / 5) * E)))
      (ENNReal.ofReal (Real.exp (-(beta / 20) *
        ∑ edge ∈ M.endEdges, ‖(raw.1 edge).2‖ ^ 2)))
      (∏ terminal : TerminalComponent tree,
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
            ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
            ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))))
      weighted allocationNN)
  · rw [ite_eq_right graph]
    exact bot_le

end

end Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitude
