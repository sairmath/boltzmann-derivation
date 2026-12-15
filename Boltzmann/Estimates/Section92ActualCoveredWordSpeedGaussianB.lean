module

public import Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussian
public import Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitudeB
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB
public import Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtomsB
public import Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeedB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# One original speed budget in the actual weighted extended word

`Section92ActualCoveredWordSpeedGaussian`, for words whose leaves may carry
`{33B}` components: every object reading the co-spine is read on the
extended refined co-spine `outputCoSpineBCore output leaf select noTwo`
(`sourceSelectedAtomsB`, `parameterProjectionB`, `wordReadbackGraphB`,
`wordPairingB`, the terminals of the extended tree), and the original
weighted Covered payload, its lattice modulation `latticeModulation`
(`lattice_modulation_spec`), the capped original sector and the reference
constants are the original ones (none of them reads the co-spine).

The original selected flux remains in the second (9.75) integrand. Its
positive unselected speed product remains as a denominator in the SAME
word pairing. The numerical reference width is fixed before epsilon and
every physical time.

Mirrored: `remainingSpeedB`, `reservedGaussianB`, `sectorOriginalTestB`,
`sectorSpeedGaussianTestB`, `measurable_sector_testsB`,
`measurable_sector_speed_gaussian_jointB`,
`actual_sector_gaussian_prefix_unpaid_boundB` and
`exists_sector_word_lattice_radius_speed_gaussian_paymentB`.

The prefix Gaussian bound is mirrored ONLY at the zero prefix. Along a
`{33B}` word the bottom energy is not monotone through the prefix (a `{33B}`
node carries energy through its fixed top and fixed bottom ends), so the
original prefix energy comparison
`Section92ActualOriginalPrefixBottomEnergy.actual_build_prefix_bottom_energy_le`
has no extended analog; at the zero prefix the actual reader is the
identity (`actual_build_prefix_zeroB`) and no energy comparison is needed.

Nonclaims: no finite mass of the remaining CPS kernels, no high-velocity
tail, no lattice summability beyond the original `lattice_modulation_spec`,
no full word rate, and no `NoThirtyThreeB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussianB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB)
open ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin
open Section92ActualCoveredWordGaussianAmplitude
open Section92ActualCoveredOriginalPlusSpatialBox
open Section92ActualCoveredWordSpeedGaussian
open Section92ActualCoveredWordGaussianAmplitudeB Section92ActualWordReadbackB
open Section92ActualWordPairingB Section92ActualSelectedAtomsB
open MixedFixedRootCompositionReorderWordB Section92ActualWordBuildPrefixB
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

-- copy of the private originalSpeed in Section92ActualCoveredWordSpeedGaussian
private def originalSpeed {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) : ℝ :=
  1 + ‖(raw.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
    (raw.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖

-- copy of the private originalSpeed_one in Section92ActualCoveredWordSpeedGaussian
private theorem originalSpeed_one {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
    1 ≤ originalSpeed presentations raw atom :=
  le_add_of_nonneg_right (norm_nonneg _)

-- copy of the private measurable_originalSpeed in Section92ActualCoveredWordSpeedGaussian
private theorem measurable_originalSpeed {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom) :
    Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d M =>
      originalSpeed presentations raw atom) := by
  unfold originalSpeed
  fun_prop

-- copy of the private incomingFlux_le_originalSpeed in Section92ActualCoveredWordSpeedGaussian
private theorem incomingFlux_le_originalSpeed {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon) (atom : M.Atom) :
    definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1) ≤
        ENNReal.ofReal (originalSpeed presentations raw atom) := by
  let pair : ℝ × (PhasePoint d × PhasePoint d) :=
    (raw.2 atom, (presentations atom).incomingPhasePair raw.1)
  have radius : ‖pair.2.1.1 - pair.2.2.1 +
      pair.1 • (pair.2.1.2 - pair.2.2.2)‖ = epsilon := (regular atom).2.1
  have unit := norm_definition73ContactNormal positive pair radius
  have innerBound :
      |⟪pair.2.1.2 - pair.2.2.2, definition73ContactNormal epsilon pair⟫_ℝ| ≤
        ‖pair.2.1.2 - pair.2.2.2‖ := by
    simpa only [unit, mul_one] using abs_real_inner_le_norm
      (pair.2.1.2 - pair.2.2.2) (definition73ContactNormal epsilon pair)
  have negativeBound :
      -min (⟪pair.2.1.2 - pair.2.2.2, definition73ContactNormal epsilon pair⟫_ℝ) 0 ≤
        ‖pair.2.1.2 - pair.2.2.2‖ := by
    rw [← max_neg_neg, neg_zero]
    exact max_le ((neg_le_abs _).trans innerBound) (norm_nonneg _)
  change ENNReal.ofReal (-min (⟪pair.2.1.2 - pair.2.2.2,
      definition73ContactNormal epsilon pair⟫_ℝ) 0) ≤
    ENNReal.ofReal (1 + ‖pair.2.1.2 - pair.2.2.2‖)
  exact ENNReal.ofReal_le_ofReal
    (negativeBound.trans (le_add_of_nonneg_left zero_le_one))

-- copy of the private selected_flux_times_complement_speed in
-- Section92ActualCoveredWordSpeedGaussian
private theorem selected_flux_times_complement_speed {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (selected : Finset M.Atom) :
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1)) *
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selected,
          originalSpeed presentations raw atom) ≤
      ENNReal.ofReal (∏ atom : M.Atom, originalSpeed presentations raw atom) := by
  have selectedBound : (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1)) ≤
        ENNReal.ofReal (∏ atom ∈ selected, originalSpeed presentations raw atom) := by
    calc
      _ ≤ ∏ atom ∈ selected, ENNReal.ofReal (originalSpeed presentations raw atom) :=
        Finset.prod_le_prod fun atom _ =>
          incomingFlux_le_originalSpeed presentations epsilon positive raw regular atom
      _ = _ := (ENNReal.ofReal_prod_of_nonneg
        (fun atom _ => zero_le_one.trans (originalSpeed_one presentations raw atom))).symm
  calc
    _ ≤ ENNReal.ofReal (∏ atom ∈ selected, originalSpeed presentations raw atom) *
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selected,
          originalSpeed presentations raw atom) := mul_le_mul' selectedBound le_rfl
    _ = ENNReal.ofReal ((∏ atom ∈ selected, originalSpeed presentations raw atom) *
        ∏ atom ∈ Finset.univ \ selected, originalSpeed presentations raw atom) :=
      (ENNReal.ofReal_mul (Finset.prod_nonneg fun atom _ =>
        zero_le_one.trans (originalSpeed_one presentations raw atom))).symm
    _ = _ := by rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]

-- copy of the private referenceConstant in Section92ActualCoveredWordSpeedGaussian
private def referenceConstant (Gamma : ℕ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (64 * A ^ 3) * c

-- copy of the private referenceLogExponent in Section92ActualCoveredWordSpeedGaussian
private def referenceLogExponent (d layers : ℕ) (Cv : ℝ) : ℝ :=
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
  max (max 0 Cv + 2) (K + 1)

-- copy of the private referenceEpsilon in Section92ActualCoveredWordSpeedGaussian
private def referenceEpsilon (layers Gamma : ℕ) (Delta : PositiveLayerWidth) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (-max ((Gamma : ℝ) + 2)
    (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
      (Delta.1 : ℝ)⁻¹)))

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The positive original speed factors not paid by selected flux, on the
extended co-spine. -/
def remainingSpeedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ :=
  ∏ atom ∈ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo,
    originalSpeed input.presentations raw atom

private theorem remainingSpeed_oneB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    1 ≤ remainingSpeedB p output leaf select noTwo raw :=
  Finset.one_le_prod₀ fun atom _ => originalSpeed_one input.presentations raw atom

private theorem remainingSpeed_positiveB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    0 < ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) :=
  ENNReal.ofReal_pos.mpr
    (zero_lt_one.trans_le (remainingSpeed_oneB p output leaf select noTwo raw))

private theorem measurable_remainingSpeedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Measurable (remainingSpeedB p output leaf select noTwo) :=
  Finset.measurable_prod _ fun atom _ => measurable_originalSpeed input.presentations atom

-- copy of the private cappedSector in Section92ActualCoveredWordSpeedGaussian
private def cappedSector
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | raw ∈ plusBottomCellSector input alpha ∧
    ∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

-- copy of the private measurableSet_cappedSector in Section92ActualCoveredWordSpeedGaussian
private theorem measurableSet_cappedSector
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    MeasurableSet (cappedSector (input := input) p alpha Cv) := by
  have cap : MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | ∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro edge
    apply measurableSet_le _ measurable_const
    fun_prop
  exact (measurableSet_plusBottomCellSector input alpha).inter cap

private def terminalVelocityB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1)
    (edge : (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.Edge)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    Velocity d :=
  let tree := (outputCoSpineBCore output leaf select noTwo).1
  let target := output.word.target leaf.1
  let transported := (output.word.trace leaf.1).stateTransport raw
  let fixed := definition73RestrictFixedPhase d target.incidence transported.1
  let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
  ((terminalState tree d fixed star terminal).1 edge).2

private def terminalSignedEnergyB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ :=
  (∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.bottomEndEdges,
    ‖terminalVelocityB p output leaf select noTwo terminal edge raw‖ ^ 2) -
    ∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.fixedEndEdges,
      ‖terminalVelocityB p output leaf select noTwo terminal edge raw‖ ^ 2

/-- The same extended word Gaussian with one fortieth original end energy
reserved. -/
def reservedGaussianB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ≥0∞ :=
  ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
    ENNReal.ofReal (Real.exp (-(beta / 40) *
      ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
    ∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
      ENNReal.ofReal (Real.exp (-(beta / 10) *
        terminalSignedEnergyB p output leaf select noTwo terminal raw))

/-- The actual second (9.75) test on the original spatial/velocity sector,
on the extended co-spine. -/
def sectorOriginalTestB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
    (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        (cappedSector (input := input) p alpha Cv).indicator
          (coveredWeightedPlusPayload p hd two f0 finite input beta) obs.2
      else 0

/-- Its same-support Gaussian majorant retains the unpaid speed denominator,
on the extended co-spine. -/
def sectorSpeedGaussianTestB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations ∧
      obs.2 ∈ cappedSector (input := input) p alpha Cv ∧
      coveredWeightedPlusPayload p hd two f0 finite input beta obs.2 ≠ 0 then
    reservedGaussianB p output leaf select noTwo beta Bq obs.2 /
      ENNReal.ofReal (remainingSpeedB p output leaf select noTwo obs.2)
  else 0

-- The full signed word budget bounds the zero prefix with the SAME gamma.
-- This is source amplitude only, not finite CPS or a normal rate.
private theorem terminalSignedEnergy_expandedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let tree := (outputCoSpineBCore output leaf select noTwo).1
    let target := output.word.target leaf.1
    let transported := (output.word.trace leaf.1).stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    terminalSignedEnergyB p output leaf select noTwo terminal raw =
      ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
          ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) := by
  intro tree target transported fixed star
  dsimp only [terminalSignedEnergyB, terminalVelocityB]

private theorem terminal_signed_gaussian_target_exactB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (gamma : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations) :
    (∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
      ENNReal.ofReal (Real.exp (-gamma *
        terminalSignedEnergyB p output leaf select noTwo terminal raw))) =
      ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (output.word.target leaf.1).incidence.bottomEndEdges,
          ‖(((output.word.trace leaf.1).stateTransport raw).1 edge).2‖ ^ 2)) := by
  let trace := output.word.trace leaf.1
  let tree := (outputCoSpineBCore output leaf select noTwo).1
  let target := output.word.target leaf.1
  let transported := trace.stateTransport raw
  let presentations := ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed
  let fixed := definition73RestrictFixedPhase d target.incidence transported.1
  let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
  have regular : ∀ atom, transported ∈
      (presentations atom).definition73RegularContactStateSet p.epsilon :=
    regular_stateTransport trace input.presentations presentations p.epsilon raw graph.1
  have contacts := terminal_regularContact_of_allEdge tree d presentations p.epsilon
    transported regular
  have budget := Section14TerminalGaussianAllocation.terminal_endGaussian_product
    tree d presentations p.epsilon gamma fixed star contacts
  have glued : definition73GlueFixedPhase d target.incidence fixed star.1 = transported.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d target.incidence fixed).apply_symm_apply
        ⟨transported.1, fun _ => rfl⟩)
  rw [glued, targetFullCore output leaf, Finset.sum_empty, sub_zero] at budget
  calc
    _ = ENNReal.ofReal (∏ terminal : TerminalComponent tree,
        Real.exp (-gamma * terminalSignedEnergyB p output leaf select noTwo terminal raw)) :=
      (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ target.incidence.bottomEndEdges, ‖(transported.1 edge).2‖ ^ 2)) := by
      apply congrArg ENNReal.ofReal
      calc
        _ = ∏ terminal : TerminalComponent tree,
            Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
                ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                  ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2)) := by
          apply Finset.prod_congr rfl
          intro terminal _
          rw [terminalSignedEnergy_expandedB p output leaf select noTwo terminal raw]
        _ = _ := budget

-- The ZERO prefix of the extended build: its reader is the identity
-- (`actual_build_prefix_zeroB`), so the prefix bottom energy is the target
-- bottom energy itself. No energy comparison through a `{33B}` node is used.
private theorem terminal_gaussian_actual_prefix_zero_leB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (gamma : ℝ)
    (nonnegative : 0 ≤ gamma)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d
      ((output.word.trace leaf.1).stateTransport raw)
    (∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
      ENNReal.ofReal (Real.exp (-gamma *
        terminalSignedEnergyB p output leaf select noTwo terminal raw))) ≤
      ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2)) := by
  intro R read
  have energy : (∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ (output.word.target leaf.1).incidence.bottomEndEdges,
        ‖(((output.word.trace leaf.1).stateTransport raw).1 edge).2‖ ^ 2 := by
    dsimp only [read]
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d]
    exact le_rfl
  calc
    _ = ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (output.word.target leaf.1).incidence.bottomEndEdges,
          ‖(((output.word.trace leaf.1).stateTransport raw).1 edge).2‖ ^ 2)) :=
      terminal_signed_gaussian_target_exactB p output leaf select noTwo choices orientations
        theta gamma raw graph
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left energy (neg_nonpos.mpr nonnegative)))

private theorem sector_gaussian_actual_prefix_zero_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d
      ((output.word.trace leaf.1).stateTransport obs.2)
    sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv obs ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (remainingSpeedB p output leaf select noTwo obs.2) := by
  intro R read
  unfold sectorSpeedGaussianTestB
  split_ifs with inside
  · have budget := terminal_gaussian_actual_prefix_zero_leB p output leaf select noTwo choices
      orientations theta (beta / 10) (div_nonneg nonnegative (by norm_num)) obs.2 inside.1
    unfold reservedGaussianB
    exact ENNReal.div_le_div_right (mul_le_mul' le_rfl budget) _
  · exact bot_le

-- copy of the private genuine_full_speed_and_clocks in Section92ActualCoveredWordSpeedGaussian
private theorem genuine_full_speed_and_clocks
    (dimension : 2 ≤ d) (dimensionEq : p.scaleDimension = d) (Delta : PositiveLayerWidth)
    (Cv gamma : ℝ)
    (small : p.epsilon ≤ referenceEpsilon p.L p.Gamma Delta)
    (gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma) (gammaUpper : gamma ≤ 1)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
        (∀ atom, raw ∈
          (input.presentations atom).definition73RegularContactStateSet p.epsilon) →
        (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
        (∏ atom : source.molecule.data.incidence.Atom,
          originalSpeed input.presentations raw atom) ≤
          B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
            ‖(raw.1 edge).2‖ ^ 2)) ∧
      ∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
        ∀ omitted : Finset source.molecule.data.incidence.Atom,
          ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
            source.molecule.data.layers tau omitted) ≤
            ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * referenceConstant p.Gamma * (Delta.1 : ℝ)) ^
              source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                (referenceLogExponent d p.L Cv *
                  ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have factory := Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor
    d p.L p.Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨_constantOne, _exponentNonnegative, _epsilonPositive, prefactors⟩ := factory
  obtain ⟨B, bOne, velocities, referenceClocks⟩ := prefactors p dimensionEq rfl rfl
    small capLayer source member input.presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, ?_⟩
  · intro raw regular cutoff
    apply velocities (fun edge => (raw.1 edge).2) cutoff
    · intro atom
      exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact
        (input.presentations atom) p.epsilon raw (regular atom)
    · intro atom kind slot
      have copies : (input.presentations atom).outgoingPhasePair raw.1 =
          (input.presentations atom).incomingPhasePair raw.1 := by
        simpa only [kind, definition73SerialOutput] using (regular atom).2.2
      fin_cases slot
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm
  · intro tau widthBound omitted
    exact (mul_le_mul' le_rfl
      (Section92OriginalPlusDeltaPayment.original_projected_clock_volume_le_reference
        source.molecule.data.layers tau Delta widthBound omitted)).trans (referenceClocks omitted)

-- copy of the private bottom_energy_le_end in Section92ActualCoveredWordSpeedGaussian
private theorem bottom_energy_le_end
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · rw [← source.molecule.data.incidence.bottomEndEdges_union_topEndEdges
      source.molecule.wellFormed.linePathWellFormed]
    exact Finset.subset_union_left
  · intro edge _ _
    exact sq_nonneg _

-- copy of the private speed_gaussian_allocation in Section92ActualCoveredWordSpeedGaussian
private theorem speed_gaussian_allocation (S W U C T E G F : ℝ≥0∞) (B : ℝ)
    (speed : S * U ≤ ENNReal.ofReal B * E) (weighted : W ≤ C * G * T)
    (gaussian : E * G ≤ F) : (S * W) * U ≤ ENNReal.ofReal B * (C * F * T) := by
  calc
    _ = (S * U) * W := by ac_rfl
    _ ≤ (ENNReal.ofReal B * E) * (C * G * T) := mul_le_mul' speed weighted
    _ = ENNReal.ofReal B * C * (E * G) * T := by ac_rfl
    _ ≤ ENNReal.ofReal B * C * F * T :=
      mul_le_mul' (mul_le_mul' le_rfl gaussian) le_rfl
    _ = _ := by ac_rfl

-- copy of the private gaussian_reserve_payment in Section92ActualCoveredWordSpeedGaussian
private theorem gaussian_reserve_payment (beta gamma Eb Ee : ℝ)
    (betaNonnegative : 0 ≤ beta) (gammaReserve : gamma ≤ beta / 40)
    (bottomNonnegative : 0 ≤ Eb) (endBound : Eb ≤ Ee) :
    ENNReal.ofReal (Real.exp (gamma * Eb)) *
      ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)) ≤
        ENNReal.ofReal (Real.exp (-(beta / 40) * Ee)) := by
  have reserve := mul_le_mul_of_nonneg_right gammaReserve bottomNonnegative
  have endReserve := mul_le_mul_of_nonneg_left endBound (by positivity : 0 ≤ beta / 40)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))

private theorem measurable_terminal_velocityB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1)
    (edge : (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.Edge) :
    Measurable (terminalVelocityB p output leaf select noTwo terminal edge) := by
  let tree := (outputCoSpineBCore output leaf select noTwo).1
  let target := output.word.target leaf.1
  have read : (fun raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
      let transported := (output.word.trace leaf.1).stateTransport raw
      let fixed := definition73RestrictFixedPhase d target.incidence transported.1
      let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
      ((terminalState tree d fixed star terminal).1 edge).2) =
      (fun raw => (((output.word.trace leaf.1).stateTransport raw).1
        (terminalOriginalEdge tree terminal edge)).2) := by
    funext raw
    let transported := (output.word.trace leaf.1).stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    have glue : definition73GlueFixedPhase d target.incidence fixed star.1 = transported.1 := by
      change definition73StarFixedPhaseMeasurableEquiv d target.incidence
        (definition73RestrictStarPhase d target.incidence transported.1,
          definition73RestrictFixedPhase d target.incidence transported.1) = transported.1
      have inverse :=
        (definition73StarFixedPhaseMeasurableEquiv d target.incidence).apply_symm_apply
          transported.1
      rw [NonfullFixedCoordinateTransfer.starFixedPhaseMeasurableEquiv_symm_apply] at inverse
      exact inverse
    change ((terminalState tree d fixed star terminal).1 edge).2 =
      (transported.1 (terminalOriginalEdge tree terminal edge)).2
    rw [terminalState_phase_eq_original tree terminal edge d fixed star, glue]
  change Measurable (fun raw =>
    let transported := (output.word.trace leaf.1).stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    ((terminalState tree d fixed star terminal).1 edge).2)
  rw [read]
  exact (((measurable_pi_apply (terminalOriginalEdge tree terminal edge)).comp
    (output.word.trace leaf.1).measurable_stateTransport.fst).snd)

private theorem measurable_terminalSignedEnergyB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1) :
    Measurable (terminalSignedEnergyB p output leaf select noTwo terminal) := by
  have bottom : Measurable (fun raw =>
      ∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1
        terminal).incidence.bottomEndEdges,
        ‖terminalVelocityB p output leaf select noTwo terminal edge raw‖ ^ 2) :=
    Finset.measurable_sum _ fun edge _ =>
      (measurable_terminal_velocityB p output leaf select noTwo terminal edge).norm.pow_const 2
  have fixed : Measurable (fun raw =>
      ∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1
        terminal).incidence.fixedEndEdges,
        ‖terminalVelocityB p output leaf select noTwo terminal edge raw‖ ^ 2) :=
    Finset.measurable_sum _ fun edge _ =>
      (measurable_terminal_velocityB p output leaf select noTwo terminal edge).norm.pow_const 2
  exact bottom.sub fixed

private theorem measurable_reservedGaussianB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ) :
    Measurable (reservedGaussianB p output leaf select noTwo beta Bq) := by
  have originalEnergy : Measurable (fun raw :
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
        ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have endGaussian := ENNReal.measurable_ofReal.comp
    ((originalEnergy.const_mul (-(beta / 40))).exp)
  have terminalGaussian (terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1) :
      Measurable (fun raw => ENNReal.ofReal (Real.exp (-(beta / 10) *
        terminalSignedEnergyB p output leaf select noTwo terminal raw))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_terminalSignedEnergyB p output leaf select noTwo terminal).const_mul
        (-(beta / 10))).exp)
  exact (endGaussian.const_mul
    (ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount))).mul
        (Finset.measurable_prod _ fun terminal _ => terminalGaussian terminal)

theorem measurable_sector_testsB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (sectorOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta alpha Cv) ∧
    Measurable (sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv) := by
  have payload := measurable_coveredWeightedPlusPayload p hd two f0 finite input
    beta q ell before highest
  have graph : MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | (parameterProjectionB
        (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  have cap := measurableSet_cappedSector (input := input) p alpha Cv
  have nonzero : MeasurableSet {raw | coveredWeightedPlusPayload p hd two f0 finite
      input beta raw ≠ 0} := (measurableSet_eq_fun payload measurable_const).compl
  constructor
  · have test : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence =>
        if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          (cappedSector (input := input) p alpha Cv).indicator
            (coveredWeightedPlusPayload p hd two f0 finite input beta) raw else 0) :=
      (payload.indicator cap).ite graph (measurable_const (a := (0 : ℝ≥0∞)))
    exact ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
      input.presentations p.epsilon).comp measurable_snd).mul (test.comp measurable_snd)
  · have denominator := ENNReal.measurable_ofReal.comp
      (measurable_remainingSpeedB p output leaf select noTwo)
    have paid : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence =>
        if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations ∧
            raw ∈ cappedSector (input := input) p alpha Cv ∧
            coveredWeightedPlusPayload p hd two f0 finite input beta raw ≠ 0 then
          reservedGaussianB p output leaf select noTwo beta Bq raw /
            ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) else 0) :=
      ((measurable_reservedGaussianB p output leaf select noTwo beta Bq).div denominator).ite
        (graph.inter (cap.inter nonzero)) (measurable_const (a := (0 : ℝ≥0∞)))
    exact paid.comp measurable_snd

/-- The same extended Gaussian test is jointly measurable in the selected
angles and original observable. This retains the original graph, sector and
payload-nonzero masks for the outer angular Tonelli consumer. -/
theorem measurable_sector_speed_gaussian_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices orientations
        point.1 beta Bq alpha Cv point.2) := by
  have payload := measurable_coveredWeightedPlusPayload p hd two f0 finite input
    beta q ell before highest
  have graph : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1, point.2.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage
        (((measurable_parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have cap : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      point.2.2 ∈ cappedSector (input := input) p alpha Cv} :=
    (measurableSet_cappedSector (input := input) p alpha Cv).preimage measurable_snd.snd
  have nonzero : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      coveredWeightedPlusPayload p hd two f0 finite input beta point.2.2 ≠ 0} :=
    (measurableSet_eq_fun payload measurable_const).compl.preimage measurable_snd.snd
  have value : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      reservedGaussianB p output leaf select noTwo beta Bq point.2.2 /
        ENNReal.ofReal (remainingSpeedB p output leaf select noTwo point.2.2)) :=
    ((measurable_reservedGaussianB p output leaf select noTwo beta Bq).div
      (ENNReal.measurable_ofReal.comp
        (measurable_remainingSpeedB p output leaf select noTwo))).comp measurable_snd.snd
  exact value.ite (graph.inter (cap.inter nonzero)) measurable_const

private def prefixUnpaidSpeedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence) : ℝ :=
  ∏ atom ∈ Finset.univ \ selectedAtomsB
      (actualBuildPrefixSpineB output leaf select noTwo n).2,
    originalSpeed (ActualNativeFreeSpine.canonicalFamily
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf) state atom

private theorem prefix_unpaid_speed_le_remainingB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations) :
    prefixUnpaidSpeedB p output leaf select noTwo n
      (actualBuildPrefixStateB output leaf select noTwo n d
        ((output.word.trace leaf.1).stateTransport raw)) ≤
      remainingSpeedB p output leaf select noTwo raw := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let S := actualBuildPrefixSpineB output leaf select noTwo n
  let e := R.atom.trans (output.word.trace leaf.1).retainedAtomEmbedding
  let kept := (Finset.univ \ selectedAtomsB S.2).map e
  have selected :=
    Section92ActualOriginalPrefixUnpaidSpeedAtomsB.actual_build_prefix_selected_readbackB
      output leaf select noTwo n guard
  have subset : kept ⊆ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo := by
    intro original member
    obtain ⟨atom, unpaid, rfl⟩ := Finset.mem_map.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro paid
    unfold sourceSelectedAtomsB at paid
    obtain ⟨other, rootPaid, same⟩ := Finset.mem_map.mp paid
    have decoded : other = R.atom atom :=
      (output.word.trace leaf.1).retainedAtomEmbedding.injective same
    rw [decoded] at rootPaid
    exact (Finset.mem_sdiff.mp unpaid).2 ((selected atom).mp rootPaid)
  have speeds :=
    Section92ActualCanonicalOriginalHeadSpeedB.actual_build_prefix_original_incoming_speedB
      output leaf select noTwo choices orientations theta n guard raw graph
  calc
    _ = ∏ atom ∈ kept, originalSpeed input.presentations raw atom := by
      dsimp only [prefixUnpaidSpeedB, kept]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro atom _
      exact congrArg (fun r : ℝ => 1 + r) (speeds atom)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ subset
      (fun atom _ => zero_le_one.trans (originalSpeed_one input.presentations raw atom))
      (fun atom _ _ => originalSpeed_one input.presentations raw atom)

private theorem sector_gaussian_actual_prefix_unpaid_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d
      ((output.word.trace leaf.1).stateTransport obs.2)
    sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv obs ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (prefixUnpaidSpeedB p output leaf select noTwo 0 read) := by
  intro R read
  by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations input.presentations
  · exact (sector_gaussian_actual_prefix_zero_boundB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq nonnegative alpha Cv obs).trans
        (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal
          (prefix_unpaid_speed_le_remainingB p output leaf select noTwo choices orientations theta
            0 (Or.inl rfl) obs.2 graph)) _)
  · unfold sectorSpeedGaussianTestB
    rw [ite_eq_right (fun paid => graph paid.1)]
    exact bot_le

/-- The ZERO prefix of the actual extended build retains every future unpaid
speed. The original trace and the selected inventory produce the
denominator; no caller supplies an exclusion, alignment, or integral bound.
Stated only at the zero prefix: the bottom energy is not monotone along a
prefix through a `{33B}` node, and at the zero prefix the actual reader is
the identity (`actual_build_prefix_zeroB`). -/
theorem actual_sector_gaussian_prefix_unpaid_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let S := actualBuildPrefixSpineB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d
      ((output.word.trace leaf.1).stateTransport obs.2)
    sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv obs ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selectedAtomsB S.2,
          (1 + ‖(((ActualNativeFreeSpine.canonicalFamily R.wf atom).incomingPhasePair
              read.1).1.2) -
            (((ActualNativeFreeSpine.canonicalFamily R.wf atom).incomingPhasePair
              read.1).2.2)‖)) := by
  exact sector_gaussian_actual_prefix_unpaid_boundB p hd two f0 finite output leaf select noTwo
    choices orientations theta beta Bq nonnegative alpha Cv obs

-- copy of the private lattice_denominator_ne_zero in Section92ActualCoveredWordSpeedGaussian
private theorem lattice_denominator_ne_zero (Bq : ℝ) (nonnegative : 0 ≤ Bq) :
    ENNReal.ofReal ((Bq + 1) ^ source.molecule.data.incidence.lineCount) ≠ 0 := by
  exact (ENNReal.ofReal_pos.mpr (pow_pos (by linarith : 0 < Bq + 1) _)).ne'

-- copy of the private lattice_coefficient_factor in Section92ActualCoveredWordSpeedGaussian
private theorem lattice_coefficient_factor (beta Bq : ℝ) (q : TimeDependentDensity d)
    (BqNonnegative : 0 ≤ Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
    ENNReal.ofReal (source.gain.factor d p.epsilon) *
      Section92ActualCoveredOriginalPlusSource.coveredBottomLatticeWeight
        p hd two f0 finite beta q alpha =
    latticeModulation p hd two f0 finite beta Bq q alpha *
      ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) := by
  rw [ENNReal.ofReal_mul (source.gain.factor_pos d p.epsilon_positive).le]
  let P := Section92ActualCoveredOriginalPlusSource.coveredBottomLatticeWeight
    p hd two f0 finite beta q alpha
  let D := ENNReal.ofReal ((Bq + 1) ^ source.molecule.data.incidence.lineCount)
  have nonzero : D ≠ 0 := lattice_denominator_ne_zero Bq BqNonnegative
  change ENNReal.ofReal (source.gain.factor d p.epsilon) * P =
    (P / D) * (ENNReal.ofReal (source.gain.factor d p.epsilon) * D)
  calc
    _ = (P / D * D) * ENNReal.ofReal (source.gain.factor d p.epsilon) := by
      rw [ENNReal.div_mul_cancel nonzero ENNReal.ofReal_ne_top]
      ac_rfl
    _ = _ := by ac_rfl

private theorem covered_graph_terminal_lattice_gaussianB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (cells : raw ∈ plusBottomCellSector input alpha)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations) :
    coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
      (latticeModulation p hd two f0 finite beta Bq q alpha *
        ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount)) *
        ENNReal.ofReal (Real.exp (-(beta / 20) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            terminalSignedEnergyB p output leaf select noTwo terminal raw)) := by
  let E := ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
  let P := Section92ActualCoveredOriginalPlusSource.coveredBottomLatticeWeight
    p hd two f0 finite beta q alpha
  let C := ENNReal.ofReal (source.gain.factor d p.epsilon) * P
  have carrier : (∑ edge : source.molecule.data.incidence.BottomEnd,
      ‖(raw.1 edge.val).2‖ ^ 2) = E := by
    refine Finset.sum_bij (fun edge _ => edge.val) ?_ ?_ ?_ ?_
    · intro edge _
      exact edge.property
    · intro first _ second _ same
      exact Subtype.ext same
    · intro edge member
      exact ⟨⟨edge, member⟩, Finset.mem_univ _, rfl⟩
    · intro edge _
      rfl
  have amplitude :=
    Section92ActualCoveredOriginalPlusSource.coveredPlusPayload_le_lattice_gaussian
      p hd two f0 finite input beta betaPositive q ell before highest T horizon Bq BqNonnegative
        solutionBound alpha raw cells
  rw [carrier] at amplitude
  have weighted : coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
      C * ENNReal.ofReal (Real.exp (-(beta / 5) * E)) := by
    calc
      _ ≤ (ENNReal.ofReal (source.gain.factor d p.epsilon) *
          (P * ENNReal.ofReal (Real.exp (-(2 * beta / 5) * E)))) *
            ENNReal.ofReal (Real.exp ((beta / 5) * E)) :=
        mul_le_mul' amplitude le_rfl
      _ = C * (ENNReal.ofReal (Real.exp (-(2 * beta / 5) * E)) *
          ENNReal.ofReal (Real.exp ((beta / 5) * E))) := by dsimp only [C]; ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply congrArg (fun exponent => C * ENNReal.ofReal (Real.exp exponent))
        ring
  have allocation := bottomGaussian_le_wordTerminalGaussian_coSpineB input beta
    betaPositive.le output leaf select noTwo raw graph.1
  have allocated := weighted.trans (mul_le_mul' le_rfl allocation)
  rw [← mul_assoc] at allocated
  rw [← lattice_coefficient_factor p hd two f0 finite beta Bq q BqNonnegative alpha]
  unfold terminalSignedEnergyB terminalVelocityB
  dsimp only
  with_reducible exact allocated

private theorem selected_lattice_payload_times_remaining_le_reservedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (B gamma : ℝ) (bOne : 1 ≤ B) (gammaReserve : gamma ≤ beta / 40)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (cells : raw ∈ plusBottomCellSector input alpha)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (fullSpeed : (∏ atom : source.molecule.data.incidence.Atom,
        originalSpeed input.presentations raw atom) ≤
      B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
        ‖(raw.1 edge).2‖ ^ 2)) :
    ((∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
      definition73IncomingFlux p.epsilon
        (raw.2 atom, (input.presentations atom).incomingPhasePair raw.1)) *
        coveredWeightedPlusPayload p hd two f0 finite input beta raw) *
      ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) ≤
        ENNReal.ofReal B * (latticeModulation p hd two f0 finite beta Bq q alpha *
          reservedGaussianB p output leaf select noTwo beta Bq raw) := by
  let C := latticeModulation p hd two f0 finite beta Bq q alpha *
    ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount)
  let Eb := ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
  let Ee := ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2
  let terminals := ∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
    ENNReal.ofReal (Real.exp (-(beta / 10) *
      terminalSignedEnergyB p output leaf select noTwo terminal raw))
  have speed := (selected_flux_times_complement_speed input.presentations p.epsilon
    p.epsilon_positive raw graph.1 (sourceSelectedAtomsB output leaf select noTwo)).trans
      (ENNReal.ofReal_le_ofReal fullSpeed)
  have weighted := covered_graph_terminal_lattice_gaussianB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha raw cells graph
  have gaussian := gaussian_reserve_payment beta gamma Eb Ee betaPositive.le gammaReserve
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (bottom_energy_le_end raw)
  rw [ENNReal.ofReal_mul (zero_le_one.trans bOne)] at speed
  have paid := (@speed_gaussian_allocation
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
      (raw.2 atom, (input.presentations atom).incomingPhasePair raw.1))
    (coveredWeightedPlusPayload p hd two f0 finite input beta raw)
    (ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw)) C terminals
    (ENNReal.ofReal (Real.exp (gamma * Eb)))
    (ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)))
    (ENNReal.ofReal (Real.exp (-(beta / 40) * Ee))) B speed weighted gaussian)
  refine paid.trans_eq ?_
  dsimp only [C, terminals, Ee, reservedGaussianB]
  ac_rfl

private theorem sector_original_le_lattice_paid_testB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (B gamma : ℝ) (bOne : 1 ≤ B) (gammaReserve : gamma ≤ beta / 40)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (speeds : ∀ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
      (∀ atom, raw ∈
        (input.presentations atom).definition73RegularContactStateSet p.epsilon) →
      (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
      (∏ atom : source.molecule.data.incidence.Atom, originalSpeed input.presentations raw atom) ≤
        B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
          ‖(raw.1 edge).2‖ ^ 2)) :
    ∀ obs, sectorOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta alpha Cv obs ≤
      (ENNReal.ofReal B * latticeModulation p hd two f0 finite beta Bq q alpha) *
        sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
        choices orientations theta beta Bq alpha Cv obs := by
  intro obs
  by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations input.presentations
  · by_cases cap : obs.2 ∈ cappedSector (input := input) p alpha Cv
    · by_cases nonzero : coveredWeightedPlusPayload p hd two f0 finite input beta obs.2 ≠ 0
      · unfold sectorOriginalTestB sectorSpeedGaussianTestB
        rw [ite_eq_left graph, Set.indicator_of_mem cap, ite_eq_left ⟨graph, cap, nonzero⟩]
        have paid := selected_lattice_payload_times_remaining_le_reservedB p hd two f0 finite
          output leaf select noTwo choices orientations theta beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound B gamma bOne gammaReserve alpha
              obs.2 cap.1 graph (speeds obs.2 graph.1 cap.2)
        have ratio := (ENNReal.le_div_iff_mul_le
          (Or.inl (remainingSpeed_positiveB p output leaf select noTwo obs.2).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr paid
        calc
          _ ≤ (ENNReal.ofReal B * (latticeModulation p hd two f0 finite beta Bq q alpha *
              reservedGaussianB p output leaf select noTwo beta Bq obs.2)) /
              ENNReal.ofReal (remainingSpeedB p output leaf select noTwo obs.2) := ratio
          _ = _ := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ac_rfl
      · unfold sectorOriginalTestB sectorSpeedGaussianTestB
        rw [ite_eq_left graph, Set.indicator_of_mem cap, not_ne_iff.mp nonzero, mul_zero]
        exact bot_le
    · unfold sectorOriginalTestB
      rw [ite_eq_left graph, Set.indicator_of_notMem cap, mul_zero]
      exact bot_le
  · unfold sectorOriginalTestB
    rw [ite_eq_right graph, mul_zero]
    exact bot_le

/-- The SAME complete original speed and projected-clock producer pays
both extended tests with the identical original end-radius mask. It is
obtained from the actual pointwise lattice payment before integration. -/
theorem exists_sector_word_lattice_radius_speed_gaussian_paymentB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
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
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * referenceConstant Gamma * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  (referenceLogExponent d layers Cv *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (leaf : Leaf output.word)
          (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
          (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
          (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
          (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
          (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
        input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
          (X : ↥source.molecule.data.incidence.endEdges → ℝ),
          wordPairingB output leaf select noTwo choices schedule input.presentations theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              sectorOriginalTestB p dimension two f0 finite output leaf select noTwo
                choices orientations theta beta alpha Cv obs else 0) ≤
          (ENNReal.ofReal B * latticeModulation p dimension two f0 finite beta Bq q alpha) *
            wordPairingB output leaf select noTwo choices schedule input.presentations theta
              (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                  ‖(obs.2.1 edge.1).2‖ ≤ X edge then
                sectorSpeedGaussianTestB p dimension two f0 finite output leaf select noTwo
                  choices orientations theta beta Bq alpha Cv obs else 0) := by
  let epsilon0 := min (referenceEpsilon layers Gamma Delta) (Real.exp (-gamma⁻¹))
  refine ⟨epsilon0, lt_min (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have epsilonSmall : p.epsilon ≤ referenceEpsilon p.L p.Gamma Delta := by
    rw [layersEq, GammaEq]
    exact small.trans (min_le_left _ _)
  have logSmall := Real.log_le_log p.epsilon_positive (small.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmall
  have gammaInvLog : gamma⁻¹ ≤ |Real.log p.epsilon| := by
    calc
      gamma⁻¹ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma :=
    inv_le_of_inv_le₀ gammaPositive gammaInvLog
  obtain ⟨B, bOne, speeds, clocks⟩ := genuine_full_speed_and_clocks (input := input) p dimension
    dimensionEq Delta Cv gamma epsilonSmall gammaLower gammaUpper capLayer member
  refine ⟨B, bOne, ?_, ?_⟩
  · simpa only [layersEq, GammaEq] using clocks
  · intro output leaf select noTwo choices orientations theta schedule _tau_same q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha X
    let original := sectorOriginalTestB p dimension two f0 finite output leaf select noTwo
      choices orientations theta beta alpha Cv
    let gaussian := sectorSpeedGaussianTestB p dimension two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv
    let sector : Set (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence) :=
      {obs | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge}
    have measurableSector : MeasurableSet sector := by
      dsimp only [sector]
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro edge
      apply measurableSet_le _ measurable_const
      fun_prop
    obtain ⟨hOriginal, hGaussian⟩ := measurable_sector_testsB p dimension two f0 finite
      output leaf select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
    have pointwise := sector_original_le_lattice_paid_testB p dimension two f0 finite output leaf
      select noTwo choices orientations theta beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound B gamma bOne gammaReserve alpha Cv speeds
    have masked : ∀ obs, sector.indicator original obs ≤
        (ENNReal.ofReal B * latticeModulation p dimension two f0 finite beta Bq q alpha) *
          sector.indicator gaussian obs := by
      intro obs
      by_cases inside : obs ∈ sector
      · simpa only [Set.indicator_of_mem inside, original, gaussian] using pointwise obs
      · simp only [Set.indicator_of_notMem inside, mul_zero, le_refl]
    have finiteMod := (lattice_modulation_spec p dimension two f0 finite input beta betaPositive
      q ell before highest T horizon Bq BqNonnegative solutionBound).2 alpha
    have pairing := (wordPairing_monoB output leaf select noTwo choices schedule
      input.presentations theta (hOriginal.indicator measurableSector)
      (measurable_const.mul (hGaussian.indicator measurableSector)) masked).trans_eq
        (wordPairing_const_mulB output leaf select noTwo choices schedule input.presentations
          theta (ENNReal.ofReal B * latticeModulation p dimension two f0 finite beta Bq q alpha)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteMod)
              (hGaussian.indicator measurableSector))
    have originalEq : sector.indicator original = fun obs =>
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          original obs else 0 := by
      funext obs
      simp only [Set.indicator_apply, sector, Set.mem_ofPred_eq]
    have gaussianEq : sector.indicator gaussian = fun obs =>
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          gaussian obs else 0 := by
      funext obs
      simp only [Set.indicator_apply, sector, Set.mem_ofPred_eq]
    rw [originalEq, gaussianEq] at pairing
    exact pairing

end
end Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussianB
