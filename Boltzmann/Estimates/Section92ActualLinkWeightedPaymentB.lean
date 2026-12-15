module

public import Boltzmann.Estimates.Section92ActualLinkWeightedFoldB
public import Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussianB

/-!
# The (9.75) payment keeping the initial-link majorants

Locked arXiv:2408.07818v3: the initial-link factor (3.9) (printed p. 33), the
input `Q` of (3.13) (p. 33), the payment (9.67)–(9.71) and the remark before
(9.78) (pp. 88–89), Proposition 9.2(3)–(4) (p. 77).

The published payment of the extended word
(`Section92ActualCoveredWordSpeedGaussianB`) bounds the original sector test
`sectorOriginalTestB` (selected flux times the Covered PLUS payload, whose
`Q` carries `1_L^ε`) by `ofReal B · latticeModulation` times the Gaussian test
`sectorSpeedGaussianTestB`; along the way the link factor is bounded by one
(`coveredPlusPayload_le_lattice_gaussian`), so the Gaussian test, and the fold
that integrates it, carry no link factor. This module performs the SAME payment
keeping, for any finite set `A` of link identities, the product of their link
majorants (`Section92ActualLinkMajorantB`):

* `sourceLinkWeightB input A raw = ∏ l ∈ A, linkMajorant (dist_l raw)`, with
  `linkValue ≤ sourceLinkWeightB` (both families) and its edge form
  `sourceLinkWeightB_eq_edges`;
* `coveredPlusPayload_le_link_lattice_gaussianB`: the lattice amplitude with the
  weight kept;
* `sector_original_le_link_weighted_testB`: pointwise
  `sectorOriginalTestB ≤ (ofReal B · latticeModulation) · (sourceLinkWeightB · sectorSpeedGaussianTestB)`
  for the SAME `B` and full-speed bound as the published payment (the
  full-speed producer of Proposition 9.8 is applied, with its `epsilon0`, in
  `Section92ActualLinkWeightedOuterB`);
* `wordPairing_sector_original_le_link_weightedB`: the same for the word pairing
  of the end-radius masked tests;
* `wordPairing_link_weighted_eq_unweightedB`: the word pairing of
  `sourceLinkWeightB · sectorSpeedGaussianTestB` is the remaining operator of
  the fold's Gaussian test times the weight read at the restored source state;
* `sourceLinkWeightB_restored_eq_targetB`: on the support of the fold's Gaussian
  test, that weight is the product of the target majorants
  `edgeLinkMajorantB` of the images of the linked bottom ends, which a link split
  of the weighted fold (`Section92ActualLinkWeightedFoldB`) consumes.

The terminal product of `reservedGaussianB` is read on its expansion
(`reservedGaussianB_eq_expandedB`, a definitional identity) with the co-spine
`outputCoSpineBCore` locally irreducible, so that the elaborator never
evaluates the actual co-spine while unfolding the terminal energies.

## Nonclaims

No outer (selected-angle) integral or lattice sum of the weighted test, no
assignment of links to nodes and no near-event mass is proved here; no (9.78)
product or Proposition 9.7 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedPaymentB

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
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordSpeedGaussianB
open Section92ActualCanonicalPrefixJointB2
open ActualODeletionPrefixClockBlock ActualODeletionContactReconstruction
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

/-! ## The original speed of an atom -/

/-- The original speed `1 + |v_{bottom 0} − v_{bottom 1}|` of an atom, the factor
of `remainingSpeedB` (a public copy of the private `originalSpeed` of
`Section92ActualCoveredWordSpeedGaussianB`, with the same body). -/
def atomOriginalSpeedB {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) : ℝ :=
  1 + ‖(raw.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
    (raw.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖

theorem atomOriginalSpeedB_one {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
    1 ≤ atomOriginalSpeedB presentations raw atom :=
  le_add_of_nonneg_right (norm_nonneg _)

-- copy of the private incomingFlux_le_originalSpeed in Section92ActualCoveredWordSpeedGaussianB
private theorem incomingFlux_le_atomOriginalSpeedB {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon) (atom : M.Atom) :
    definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1) ≤
        ENNReal.ofReal (atomOriginalSpeedB presentations raw atom) := by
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
-- Section92ActualCoveredWordSpeedGaussianB
private theorem selected_flux_times_complement_speedB {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (selected : Finset M.Atom) :
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1)) *
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selected,
          atomOriginalSpeedB presentations raw atom) ≤
      ENNReal.ofReal (∏ atom : M.Atom, atomOriginalSpeedB presentations raw atom) := by
  have selectedBound : (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (raw.2 atom, (presentations atom).incomingPhasePair raw.1)) ≤
        ENNReal.ofReal (∏ atom ∈ selected, atomOriginalSpeedB presentations raw atom) := by
    calc
      _ ≤ ∏ atom ∈ selected, ENNReal.ofReal (atomOriginalSpeedB presentations raw atom) :=
        Finset.prod_le_prod fun atom _ =>
          incomingFlux_le_atomOriginalSpeedB presentations epsilon positive raw regular atom
      _ = _ := (ENNReal.ofReal_prod_of_nonneg
        (fun atom _ => zero_le_one.trans (atomOriginalSpeedB_one presentations raw atom))).symm
  calc
    _ ≤ ENNReal.ofReal (∏ atom ∈ selected, atomOriginalSpeedB presentations raw atom) *
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selected,
          atomOriginalSpeedB presentations raw atom) := mul_le_mul' selectedBound le_rfl
    _ = ENNReal.ofReal ((∏ atom ∈ selected, atomOriginalSpeedB presentations raw atom) *
        ∏ atom ∈ Finset.univ \ selected, atomOriginalSpeedB presentations raw atom) :=
      (ENNReal.ofReal_mul (Finset.prod_nonneg fun atom _ =>
        zero_le_one.trans (atomOriginalSpeedB_one presentations raw atom))).symm
    _ = _ := by rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]

-- copy of the private speed_gaussian_allocation in Section92ActualCoveredWordSpeedGaussianB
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

-- copy of the private gaussian_reserve_payment in Section92ActualCoveredWordSpeedGaussianB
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

/-! ## The source link weight -/

section Weight

variable {d : ℕ} {source : InitialGainMolecule} {family : Family} {epsilon : ℝ}

/-- **The source link weight** of a finite set `A` of link identities: the
product of their link majorants in the literal bottom-end configuration of the
original state. -/
def sourceLinkWeightB (input : QualifiedSourceInput source family d epsilon)
    (A : Finset source.molecule.data.incidence.Link)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  ∏ link ∈ A, ENNReal.ofReal (linkMajorant d epsilon
    (initialLinkDistance source.molecule.wellFormed input.labels
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        source.molecule.wellFormed.lineEndWellFormed input.labels d
        (definition73BottomEndPhaseRestriction raw.1)) link))

theorem measurable_sourceLinkWeightB (input : QualifiedSourceInput source family d epsilon)
    (A : Finset source.molecule.data.incidence.Link) :
    Measurable (sourceLinkWeightB input A) := by
  apply Finset.measurable_prod
  intro link _
  exact ENNReal.measurable_ofReal.comp ((measurable_linkMajorant d epsilon).comp
    ((measurable_initialLinkDistance source.molecule.wellFormed input.labels link).comp
      ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        source.molecule.wellFormed.lineEndWellFormed input.labels d).measurable.comp
          (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst))))

theorem sourceLinkWeightB_le_one (input : QualifiedSourceInput source family d epsilon)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (A : Finset source.molecule.data.incidence.Link)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    sourceLinkWeightB input A raw ≤ 1 := by
  apply Finset.prod_le_one
  intro link _
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (linkMajorant_le_one positive small _)

/-- The link factor of the source is at most its link weight, for every set of
links. -/
theorem ofReal_linkValue_le_sourceLinkWeightB
    (input : QualifiedSourceInput source family d epsilon)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (A : Finset source.molecule.data.incidence.Link)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ENNReal.ofReal (input.linkValue
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          source.molecule.wellFormed.lineEndWellFormed input.labels d
          (definition73BottomEndPhaseRestriction raw.1))) ≤
      sourceLinkWeightB input A raw := by
  unfold sourceLinkWeightB
  rw [← ENNReal.ofReal_prod_of_nonneg (fun link _ => (linkMajorant_pos positive _).le)]
  exact ENNReal.ofReal_le_ofReal (linkValue_le_prod_linkMajorant input positive small A _)

/-- The edge form of the link weight: each link contributes the majorant of the
two bottom ends it links. -/
theorem sourceLinkWeightB_eq_edges (input : QualifiedSourceInput source family d epsilon)
    (A : Finset source.molecule.data.incidence.Link)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (first second : source.molecule.data.incidence.Link → source.molecule.data.incidence.BottomEnd)
    (ends : ∀ link, source.molecule.data.links.linkEnds link = Sym2.mk (first link) (second link)) :
    sourceLinkWeightB input A raw =
      ∏ link ∈ A, edgeLinkMajorantB d epsilon (first link).1 (second link).1 raw := by
  unfold sourceLinkWeightB edgeLinkMajorantB
  apply Finset.prod_congr rfl
  intro link _
  rw [initialLinkDistance_bottom_configuration input.labels raw link (first link) (second link)
    (ends link)]

end Weight

/-! ## The payment keeping the link weight -/

section Payment

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private lattice_denominator_ne_zero in Section92ActualCoveredWordSpeedGaussianB
private theorem lattice_denominator_ne_zero (Bq : ℝ) (nonnegative : 0 ≤ Bq) :
    ENNReal.ofReal ((Bq + 1) ^ source.molecule.data.incidence.lineCount) ≠ 0 := by
  exact (ENNReal.ofReal_pos.mpr (pow_pos (by linarith : 0 < Bq + 1) _)).ne'

-- copy of the private lattice_coefficient_factor in Section92ActualCoveredWordSpeedGaussianB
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
  have nonzero : D ≠ 0 := lattice_denominator_ne_zero (source := source) Bq BqNonnegative
  change ENNReal.ofReal (source.gain.factor d p.epsilon) * P =
    (P / D) * (ENNReal.ofReal (source.gain.factor d p.epsilon) * D)
  calc
    _ = (P / D * D) * ENNReal.ofReal (source.gain.factor d p.epsilon) := by
      rw [ENNReal.div_mul_cancel nonzero ENNReal.ofReal_ne_top]
      ac_rfl
    _ = _ := by ac_rfl

/-- **The lattice amplitude keeping the link weight**: the original masked PLUS
payload is at most the source link weight of any set of links times the gain,
the lattice coefficient and the bottom Gaussian (the published amplitude
`coveredPlusPayload_le_lattice_gaussian` bounds the link factor by one). -/
theorem coveredPlusPayload_le_link_lattice_gaussianB
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (A : Finset source.molecule.data.incidence.Link)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (cells : ∀ edge : source.molecule.data.incidence.BottomEnd,
      freeTransport (definition73BottomEndStartTime input.lowest input.tau edge)
        (raw.1 edge.val) ∈ latticeCell d (alpha edge)) :
    coveredPlusPayload p hd two f0 finite input raw ≤
      sourceLinkWeightB input A raw * (ENNReal.ofReal (source.gain.factor d p.epsilon) *
        (coveredBottomLatticeWeight p hd two f0 finite beta q alpha *
          ENNReal.ofReal (Real.exp (-(2 * beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)))) := by
  have product := covered_bottom_product_lattice_gaussian p hd two f0 finite input
    beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha raw cells
  have linkNonnegative := linkValue_nonneg input p.epsilon_positive
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d
      (definition73BottomEndPhaseRestriction raw.1))
  have links := ofReal_linkValue_le_sourceLinkWeightB input p.epsilon_positive
    p.epsilon_lt_one.le A raw
  unfold coveredPlusPayload
  by_cases member : raw ∈
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹' input.support
  · rw [Set.indicator_of_mem member]
    unfold coveredPlusQ
    split_ifs
    · rw [ENNReal.ofReal_mul (source.gain.factor_pos d p.epsilon_positive).le,
        ENNReal.ofReal_mul linkNonnegative]
      calc ENNReal.ofReal (source.gain.factor d p.epsilon) *
            (ENNReal.ofReal (input.linkValue
              (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
                source.molecule.wellFormed.lineEndWellFormed input.labels d
                (definition73BottomEndPhaseRestriction raw.1))) *
              ENNReal.ofReal (coveredBottomProduct p hd two f0 finite input raw))
          ≤ ENNReal.ofReal (source.gain.factor d p.epsilon) *
            (sourceLinkWeightB input A raw *
              (coveredBottomLatticeWeight p hd two f0 finite beta q alpha *
                ENNReal.ofReal (Real.exp (-(2 * beta / 5) *
                  ∑ edge : source.molecule.data.incidence.BottomEnd,
                    ‖(raw.1 edge.val).2‖ ^ 2)))) :=
          mul_le_mul' le_rfl (mul_le_mul' links product)
        _ = _ := by ring
    · simp only [mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  · rw [Set.indicator_of_notMem member]
    exact bot_le

-- copy of the private cappedSector in Section92ActualCoveredWordSpeedGaussianB
private def cappedSectorL
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | raw ∈ plusBottomCellSector input alpha ∧
    ∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

attribute [local irreducible] outputCoSpineBCore in
/-- The reserved Gaussian of the extended word with its terminal product
expanded on the terminal states of the extended tree (the published
allocation `bottomGaussian_le_wordTerminalGaussian_coSpineB` is stated on this
expansion). The co-spine is kept opaque during the unfolding: it is a
definitional identity of the private terminal energies, and evaluating the
actual co-spine is never needed. -/
theorem reservedGaussianB_eq_expandedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    reservedGaussianB p output leaf select noTwo beta Bq raw =
      ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            ((∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1
                terminal).incidence.bottomEndEdges,
              ‖((terminalState (outputCoSpineBCore output leaf select noTwo).1 d
                (definition73RestrictFixedPhase d (output.word.target leaf.1).incidence
                  ((output.word.trace leaf.1).stateTransport raw).1)
                (definition73RestrictStarPhase d (output.word.target leaf.1).incidence
                  ((output.word.trace leaf.1).stateTransport raw).1,
                  ((output.word.trace leaf.1).stateTransport raw).2) terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData (outputCoSpineBCore output leaf select noTwo).1
                terminal).incidence.fixedEndEdges,
                ‖((terminalState (outputCoSpineBCore output leaf select noTwo).1 d
                  (definition73RestrictFixedPhase d (output.word.target leaf.1).incidence
                    ((output.word.trace leaf.1).stateTransport raw).1)
                  (definition73RestrictStarPhase d (output.word.target leaf.1).incidence
                    ((output.word.trace leaf.1).stateTransport raw).1,
                    ((output.word.trace leaf.1).stateTransport raw).2) terminal).1 edge).2‖ ^ 2))) :=
  rfl


attribute [local irreducible] outputCoSpineBCore in
/-- **The pointwise (9.75) payment keeping the link weight.** For the SAME
full-speed constant `B` as the published payment (`speeds`, the full-speed
bound of Proposition 9.8, applied in `Section92ActualLinkWeightedOuterB`) and
every finite set `A` of links, the
original sector test is at most `ofReal B · latticeModulation` times the source
link weight times the Gaussian test. The co-spine is kept opaque (no step
evaluates the actual co-spine). -/
theorem sector_original_le_link_weighted_testB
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
      (∏ atom : source.molecule.data.incidence.Atom,
        atomOriginalSpeedB input.presentations raw atom) ≤
        B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
          ‖(raw.1 edge).2‖ ^ 2))
    (A : Finset source.molecule.data.incidence.Link) :
    ∀ obs, sectorOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta alpha Cv obs ≤
      (ENNReal.ofReal B * latticeModulation p hd two f0 finite beta Bq q alpha) *
        (sourceLinkWeightB input A obs.2 *
          sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
            choices orientations theta beta Bq alpha Cv obs) := by
  intro obs
  let raw := obs.2
  let flux := ∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
    definition73IncomingFlux p.epsilon (raw.2 atom, (input.presentations atom).incomingPhasePair raw.1)
  let payload := coveredWeightedPlusPayload p hd two f0 finite input beta raw
  let graphSet := wordReadbackGraphB output leaf select noTwo choices orientations input.presentations
  let projection := parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta
  have originalEq : sectorOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta alpha Cv obs =
      flux * (if (projection, raw) ∈ graphSet then
        (cappedSectorL p (input := input) alpha Cv).indicator
          (coveredWeightedPlusPayload p hd two f0 finite input beta) raw else 0) := rfl
  have gaussianEq : sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv obs =
      if (projection, raw) ∈ graphSet ∧ raw ∈ cappedSectorL p (input := input) alpha Cv ∧
          payload ≠ 0 then
        reservedGaussianB p output leaf select noTwo beta Bq raw /
          ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw)
      else 0 := rfl
  rw [originalEq, gaussianEq]
  by_cases graph : (projection, raw) ∈ graphSet
  · by_cases cap : raw ∈ cappedSectorL p (input := input) alpha Cv
    · by_cases nonzero : payload ≠ 0
      · rw [ite_eq_left graph, Set.indicator_of_mem cap, ite_eq_left ⟨graph, cap, nonzero⟩]
        let W := sourceLinkWeightB input A raw
        let modulation := latticeModulation p hd two f0 finite beta Bq q alpha
        let Eb := ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2
        let Ee := ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2
        -- the terminal product of `reservedGaussianB`, read through the published allocation
        have allocation := bottomGaussian_le_wordTerminalGaussian_coSpineB input beta
          betaPositive.le output leaf select noTwo raw graph.1
        obtain ⟨terminals, reservedEq, allocated⟩ : ∃ terminals : ℝ≥0∞,
            reservedGaussianB p output leaf select noTwo beta Bq raw =
              ENNReal.ofReal (source.gain.factor d p.epsilon *
                (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
                ENNReal.ofReal (Real.exp (-(beta / 40) * Ee)) * terminals ∧
            ENNReal.ofReal (Real.exp (-(beta / 5) * Eb)) ≤
              ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)) * terminals :=
          ⟨_, reservedGaussianB_eq_expandedB p output leaf select noTwo beta Bq raw, allocation⟩
        have remainingEq : remainingSpeedB p output leaf select noTwo raw =
            ∏ atom ∈ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo,
              atomOriginalSpeedB input.presentations raw atom := rfl
        have remainingPositive : 0 < ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) := by
          rw [remainingEq]
          exact ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
            (Finset.one_le_prod₀ fun atom _ => atomOriginalSpeedB_one input.presentations raw atom))
        -- the weighted amplitude with the gain and lattice coefficient
        have carrier : (∑ edge : source.molecule.data.incidence.BottomEnd,
            ‖(raw.1 edge.val).2‖ ^ 2) = Eb := by
          refine Finset.sum_bij (fun edge _ => edge.val) ?_ ?_ ?_ ?_
          · intro edge _
            exact edge.property
          · intro first _ second _ same
            exact Subtype.ext same
          · intro edge member
            exact ⟨⟨edge, member⟩, Finset.mem_univ _, rfl⟩
          · intro edge _
            rfl
        have amplitude := coveredPlusPayload_le_link_lattice_gaussianB p hd two f0 finite input
          beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha A raw
            cap.1
        rw [carrier] at amplitude
        have weighted : payload ≤ (W * (modulation * ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount))) *
              ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)) * terminals := by
          calc payload = coveredPlusPayload p hd two f0 finite input raw *
                ENNReal.ofReal (Real.exp ((beta / 5) * Eb)) := rfl
            _ ≤ (W * (ENNReal.ofReal (source.gain.factor d p.epsilon) *
                  (coveredBottomLatticeWeight p hd two f0 finite beta q alpha *
                    ENNReal.ofReal (Real.exp (-(2 * beta / 5) * Eb))))) *
                ENNReal.ofReal (Real.exp ((beta / 5) * Eb)) := mul_le_mul' amplitude le_rfl
            _ = (W * (ENNReal.ofReal (source.gain.factor d p.epsilon) *
                  coveredBottomLatticeWeight p hd two f0 finite beta q alpha)) *
                (ENNReal.ofReal (Real.exp (-(2 * beta / 5) * Eb)) *
                  ENNReal.ofReal (Real.exp ((beta / 5) * Eb))) := by ring
            _ = (W * (ENNReal.ofReal (source.gain.factor d p.epsilon) *
                  coveredBottomLatticeWeight p hd two f0 finite beta q alpha)) *
                ENNReal.ofReal (Real.exp (-(beta / 5) * Eb)) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
              congr 3
              ring
            _ ≤ (W * (ENNReal.ofReal (source.gain.factor d p.epsilon) *
                  coveredBottomLatticeWeight p hd two f0 finite beta q alpha)) *
                (ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)) * terminals) :=
              mul_le_mul' le_rfl allocated
            _ = _ := by
              rw [lattice_coefficient_factor p hd two f0 finite beta Bq q BqNonnegative alpha]
              ring
        -- the selected flux and the remaining speeds are paid by the full speed product
        have speed : flux * ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) ≤
            ENNReal.ofReal B * ENNReal.ofReal (Real.exp (gamma * Eb)) := by
          rw [remainingEq]
          refine (selected_flux_times_complement_speedB input.presentations p.epsilon
            p.epsilon_positive raw graph.1 (sourceSelectedAtomsB output leaf select noTwo)).trans ?_
          rw [← ENNReal.ofReal_mul (zero_le_one.trans bOne)]
          exact ENNReal.ofReal_le_ofReal (speeds raw graph.1 cap.2)
        have endBound : Eb ≤ Ee := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · rw [← source.molecule.data.incidence.bottomEndEdges_union_topEndEdges
              source.molecule.wellFormed.linePathWellFormed]
            exact Finset.subset_union_left
          · intro edge _ _
            exact sq_nonneg _
        have gaussian := gaussian_reserve_payment beta gamma Eb Ee betaPositive.le gammaReserve
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) endBound
        have paid := speed_gaussian_allocation flux payload
          (ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw))
          (W * (modulation * ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount))) terminals
          (ENNReal.ofReal (Real.exp (gamma * Eb)))
          (ENNReal.ofReal (Real.exp (-(beta / 20) * Ee)))
          (ENNReal.ofReal (Real.exp (-(beta / 40) * Ee))) B speed weighted gaussian
        have paidReserved : (flux * payload) *
            ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) ≤
            ENNReal.ofReal B * (modulation *
              (W * reservedGaussianB p output leaf select noTwo beta Bq raw)) := by
          refine paid.trans_eq ?_
          rw [reservedEq]
          ring
        have ratio := (ENNReal.le_div_iff_mul_le (Or.inl remainingPositive.ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr paidReserved
        calc flux * payload
            ≤ (ENNReal.ofReal B * (modulation *
                (W * reservedGaussianB p output leaf select noTwo beta Bq raw))) /
              ENNReal.ofReal (remainingSpeedB p output leaf select noTwo raw) := ratio
          _ = _ := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ring
      · have zero : coveredWeightedPlusPayload p hd two f0 finite input beta raw = 0 :=
          not_ne_iff.mp nonzero
        rw [ite_eq_left graph, Set.indicator_of_mem cap, zero, mul_zero]
        exact bot_le
    · rw [ite_eq_left graph, Set.indicator_of_notMem cap, mul_zero]
      exact bot_le
  · rw [ite_eq_right graph, mul_zero]
    exact bot_le

/-- **The word-pairing (9.75) payment keeping the link weight**, for the
end-radius masked tests of the outer integral. -/
theorem wordPairing_sector_original_le_link_weightedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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
      (∏ atom : source.molecule.data.incidence.Atom,
        atomOriginalSpeedB input.presentations raw atom) ≤
        B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
          ‖(raw.1 edge).2‖ ^ 2))
    (A : Finset source.molecule.data.incidence.Link)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
            ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          sectorOriginalTestB p hd two f0 finite output leaf select noTwo
            choices orientations theta beta alpha Cv obs else 0) ≤
      (ENNReal.ofReal B * latticeModulation p hd two f0 finite beta Bq q alpha) *
        wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            sourceLinkWeightB input A obs.2 *
              sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
                choices orientations theta beta Bq alpha Cv obs else 0) := by
  obtain ⟨hOriginal, hGaussian⟩ := measurable_sector_testsB p hd two f0 finite
    output leaf select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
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
  have hWeighted : Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
      sourceLinkWeightB input A obs.2 *
        sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
          choices orientations theta beta Bq alpha Cv obs) :=
    ((measurable_sourceLinkWeightB input A).comp measurable_snd).mul hGaussian
  have pointwise := sector_original_le_link_weighted_testB p hd two f0 finite output leaf select
    noTwo choices orientations theta beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound B gamma bOne gammaReserve alpha Cv speeds A
  have masked : ∀ obs, sector.indicator (sectorOriginalTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta alpha Cv) obs ≤
      (ENNReal.ofReal B * latticeModulation p hd two f0 finite beta Bq q alpha) *
        sector.indicator (fun obs => sourceLinkWeightB input A obs.2 *
          sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
            choices orientations theta beta Bq alpha Cv obs) obs := by
    intro obs
    by_cases inside : obs ∈ sector
    · simpa only [Set.indicator_of_mem inside] using pointwise obs
    · simp only [Set.indicator_of_notMem inside, mul_zero, le_refl]
  have finiteMod := (lattice_modulation_spec p hd two f0 finite input beta betaPositive
    q ell before highest T horizon Bq BqNonnegative solutionBound).2 alpha
  have pairing := (wordPairing_monoB output leaf select noTwo choices schedule
    input.presentations theta (hOriginal.indicator measurableSector)
    (measurable_const.mul (hWeighted.indicator measurableSector)) masked).trans_eq
      (wordPairing_const_mulB output leaf select noTwo choices schedule input.presentations
        theta (ENNReal.ofReal B * latticeModulation p hd two f0 finite beta Bq q alpha)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteMod)
            (hWeighted.indicator measurableSector))
  have originalEq : sector.indicator (sectorOriginalTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta alpha Cv) = fun obs =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        sectorOriginalTestB p hd two f0 finite output leaf select noTwo
          choices orientations theta beta alpha Cv obs else 0 := by
    funext obs
    simp only [Set.indicator_apply, sector, Set.mem_ofPred_eq]
  have weightedEq : sector.indicator (fun obs => sourceLinkWeightB input A obs.2 *
      sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
        choices orientations theta beta Bq alpha Cv obs) = fun obs =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        sourceLinkWeightB input A obs.2 *
          sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
            choices orientations theta beta Bq alpha Cv obs else 0 := by
    funext obs
    simp only [Set.indicator_apply, sector, Set.mem_ofPred_eq]
  rw [originalEq, weightedEq] at pairing
  exact pairing

/-! ## The weighted word pairing on the fold's remaining operator -/

/-- **The weighted word pairing is the remaining operator of the fold's
Gaussian test times the weight at the restored source.** The word pairing of
`sourceLinkWeightB · sectorSpeedGaussianTestB` is the extended remaining
operator `unweightedB` of `G₀ · (sourceLinkWeightB ∘ prefixContactExpansion)`,
where `G₀ = coveredSpeedGaussianGraphRestoredTestB` is the test of the fold. -/
theorem wordPairing_link_weighted_eq_unweightedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (A : Finset source.molecule.data.incidence.Link) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (fun obs => sourceLinkWeightB input A obs.2 *
          sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
            choices orientations theta beta Bq alpha Cv obs) =
      unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
        (targetFullCore output leaf) d p.epsilon theta
        (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
          sourceLinkWeightB input A (prefixContactExpansion (output.word.trace leaf.1)
            input.presentations p.epsilon obs.2)) := by
  obtain ⟨_, hGaussian⟩ := measurable_sector_testsB p hd two f0 finite
    output leaf select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
  let trace := output.word.trace leaf.1
  let cell := allEdgeCellCore output leaf
  unfold wordPairingB
  congr 1
  funext obs
  let gaussian := fun state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
    sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv (obs.1, state)
  have measurableGaussian : Measurable gaussian :=
    hGaussian.comp (measurable_const.prodMk measurable_id)
  have measurableWeighted : Measurable (cell.indicator (fun state =>
      sourceLinkWeightB input A state * gaussian state)) :=
    ((measurable_sourceLinkWeightB input A).mul measurableGaussian).indicator
      (measurableSet_allEdgeCellCore output leaf)
  have measurablePlain : Measurable (coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite
      output leaf select noTwo choices orientations theta beta Bq alpha Cv) :=
    (hGaussian.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCellCore output leaf)
  change restoredObservable trace schedule input.presentations p.epsilon
      (cell.indicator (fun state => sourceLinkWeightB input A state * gaussian state)) obs.2 =
    restoredObservable trace schedule input.presentations p.epsilon
      (coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices
        orientations theta beta Bq alpha Cv) obs.2 *
      sourceLinkWeightB input A (prefixContactExpansion trace input.presentations p.epsilon obs.2)
  rw [restoredObservable_eq_indicator trace schedule input.presentations p.epsilon _
      measurableWeighted,
    restoredObservable_eq_indicator trace schedule input.presentations p.epsilon _ measurablePlain]
  by_cases support : obs.2 ∈ prefixContactSupport trace input.presentations p.epsilon
  · rw [Set.indicator_of_mem support, Set.indicator_of_mem support]
    by_cases inside : prefixContactExpansion trace input.presentations p.epsilon obs.2 ∈ cell
    · change cell.indicator _ _ = (cell.indicator _ _) * _
      rw [Set.indicator_of_mem inside, Set.indicator_of_mem inside, mul_comm]
      rfl
    · change cell.indicator _ _ = (cell.indicator _ _) * _
      rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem inside, zero_mul]
  · rw [Set.indicator_of_notMem support, Set.indicator_of_notMem support, zero_mul]

/-! ## The weight on the support of the fold's test -/

/-- **On the support of the fold's Gaussian test, the source link weight at
the restored state is the product of the target majorants of the images of
the linked bottom ends.** Nonzero of the test produces the regular contact of
the restored original state and its transport back to the given state; the
deletion transport keeps the phase of every original edge at its image. -/
theorem sourceLinkWeightB_restored_eq_targetB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (A : Finset source.molecule.data.incidence.Link)
    (first second : source.molecule.data.incidence.Link → source.molecule.data.incidence.BottomEnd)
    (ends : ∀ link, source.molecule.data.links.linkEnds link = Sym2.mk (first link) (second link))
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    sourceLinkWeightB input A (prefixContactExpansion (output.word.trace leaf.1)
        input.presentations p.epsilon state) =
      ∏ link ∈ A, edgeLinkMajorantB d p.epsilon
        ((output.word.trace leaf.1).edgeMap (first link).1)
        ((output.word.trace leaf.1).edgeMap (second link).1) state := by
  let trace := output.word.trace leaf.1
  let original := prefixContactExpansion trace input.presentations p.epsilon state
  have nonzeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta state ≠ 0 := by
    intro zeroQ
    exact nonzero (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta beta Bq alpha Cv q ell before highest state
        zeroQ)
  have qualified :=
    Section92ActualCoveredRestoredWordGaussianB.restored_coveredWeightedPlusPayload_nonzero_readbackB
      p hd two f0 finite input beta q ell before highest output leaf select noTwo choices
        orientations theta schedule state nonzeroQ
  have regular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using qualified.1.1.2 atom
  have phase (edge : source.molecule.data.incidence.Edge) :
      state.1 (trace.edgeMap edge) = original.1 edge := by
    have transported := stateTransport_phase_edgeMap_of_regular trace input.presentations
      p.epsilon original regular edge
    rw [qualified.2.2] at transported
    exact transported
  rw [sourceLinkWeightB_eq_edges input A original first second ends]
  apply Finset.prod_congr rfl
  intro link _
  unfold edgeLinkMajorantB
  rw [phase, phase]

end Payment

end

end Boltzmann.Estimates.Section92ActualLinkWeightedPaymentB
