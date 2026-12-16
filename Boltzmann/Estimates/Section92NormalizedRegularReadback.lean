module

public import Boltzmann.Estimates.Section92OriginalPlusNormalization
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Molecule.Section10.InitialLinkFamilyLogBound

/-!
# Actual normalized regular qualification, rho and relaxed-link readback

The true 10.1 source preserves the original raw incidence, physical
layers, labels and singleton gains. Its literal new link identities have
the required gain-or-one/two qualification. Exact product reindexing reads
the TRUE relaxed factor on these links at the same original physical
configuration, with its original far value and collision epsilon. The
actual fParameters source caps pay the fixed candidate count, and the
triangle threshold is fixed by dimension and L before the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalizedRegularReadback

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10
open Boltzmann.HardSphere
open Section92InitialLinkCandidateData Section92OriginalPlusNormalization
open Section92NormalizedRegularQualification
open scoped BigOperators

noncomputable section

/-- Normalization preserves the author's corrected rho on the actual
decorated molecule, including every unchanged singleton gain. -/
theorem normalized_correctedRho_eq_original
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).definition71Rho =
      original.definition71Rho := by
  have support : (normalizedSource original lowest forest candidate).initialSupportParticleNumber =
      original.initialSupportParticleNumber := by
    unfold InitialGainMolecule.initialSupportParticleNumber
    change (original.molecule.data.incidence.lineFinset.filter
      (fun line => (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
        (normalizedSource original lowest forest candidate).molecule.wellFormed line)).card = _
    exact congrArg Finset.card (Finset.filter_congr (fun line _ =>
      lineHasInitialSupport_iff_original original lowest forest candidate line))
  unfold InitialGainMolecule.definition71Rho
  rw [support]
  rfl

/-- The replacement count is paid with the ACTUAL fParameters source cap
and the author's corrected rho. No bound on the whole rho is assumed. -/
theorem actual_regular_candidate_card_le_log_correctedRho
    (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell)) :
    (Fintype.card (Candidate original.molecule) : ℝ) ≤
      |Real.log parameters.epsilon| ^
        (2 * (parameters.proposition104SizeExponent : ℝ) * (original.definition71Rho : ℝ)) := by
  have logLarge : 1 ≤ |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have supportLine : (initialLinkLabelSet original.molecule).card ≤
      original.molecule.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact original.molecule.initialLinkParticleNumber_le_lineCount
  have cap := (Section6InitialGainSourceSize.regular_rawBounds parameters ell original member).1
  have capLog := (Section6InitialGainSourceSize.naturalCaps_logBounds parameters dimension small ell).1
  have size : ((initialLinkLabelSet original.molecule).card : ℝ) ≤
      |Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent : ℝ) := by
    rw [Real.rpow_natCast]
    exact (Nat.cast_le.mpr (supportLine.trans cap)).trans capLog
  have family := initialLinkReplacement_card_le_log (initialLinkLabelSet original.molecule)
    parameters.epsilon (parameters.proposition104SizeExponent : ℝ)
    ((initialLinkLabelSet original.molecule).card : ℝ)
    logLarge (Nat.cast_nonneg _) le_rfl size
  have subfamily : Fintype.card (Candidate original.molecule) ≤
      Fintype.card (InitialLinkReplacement
        (Equation571InitialVertex (initialLinkLabelSet original.molecule))) :=
    Fintype.card_le_of_injective (fun candidate : Candidate original.molecule => candidate.1)
      Subtype.val_injective
  have supportRho : ((initialLinkLabelSet original.molecule).card : ℝ) ≤
      (original.definition71Rho : ℝ) := by
    have linked := initialLinkLabelSet_card_le_definition71Rho original.molecule
    have corrected := original.definition71Rho_eq
    exact_mod_cast (show (initialLinkLabelSet original.molecule).card ≤
      original.definition71Rho by omega)
  exact (Nat.cast_le.mpr subfamily).trans (family.trans
    (Real.rpow_le_rpow_of_exponent_le logLarge
      (by have := Nat.cast_nonneg (α := ℝ) parameters.proposition104SizeExponent; nlinarith)))

/-- The true triangle smallness needed by the original PLUS normalizer
has one threshold fixed by dimension and L before epsilon, Gamma, the
physical clock width, and the actual regular molecule are supplied. -/
theorem exists_actual_regular_support_threshold (d L : ℕ) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → 1 ≤ d →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        0 < parameters.epsilon → parameters.epsilon ≤ threshold →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule),
          original.ExactIsFRepresentative (parameters.fParameters ell) →
          InitialLinkSupportSmall d parameters.epsilon (initialLinkLabelSet original.molecule).card := by
  let exponent : ℕ := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2
  obtain ⟨threshold, positive, payment⟩ :=
    exists_small_initialLinkSupport_of_log_bound d 1 (exponent : ℝ)
  refine ⟨threshold, positive, ?_⟩
  intro parameters sameDimension sameLength dimension logSmall epsilonPositive epsilonSmall
    ell original member
  have sameExponent : parameters.proposition104SizeExponent = exponent := by
    unfold Proposition325Parameters.proposition104SizeExponent
      Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    simp only [sameDimension, sameLength, exponent]
  have sourceSize := (Section6InitialGainSourceSize.regular_rawBounds
    parameters ell original member).1
  have capSize := (Section6InitialGainSourceSize.naturalCaps_logBounds parameters
    (by simpa only [sameDimension] using dimension) logSmall ell).1
  have supportSize : (initialLinkLabelSet original.molecule).card ≤
      original.molecule.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact original.molecule.initialLinkParticleNumber_le_lineCount
  apply payment parameters.epsilon epsilonPositive epsilonSmall
  rw [one_mul, Real.rpow_natCast, ← sameExponent]
  exact (Nat.cast_le.mpr (supportSize.trans sourceSize)).trans capSize

private theorem one_or_two_of_pos_le_two {n : ℕ} (positive : 0 < n) (bounded : n ≤ 2) :
    n = 1 ∨ n = 2 := by omega

/-- The corrected initial support is witnessed on the candidate's ACTUAL
gain and link identities, supplying the regular qualified I2 entry. -/
theorem actual_gain_or_one_two_links
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (bottom : original.molecule.data.incidence.BottomEnd)
    (supported : (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
      (normalizedSource original lowest forest candidate).molecule.wellFormed
      (original.molecule.data.incidence.lineOfEdge bottom.1)) :
    bottom ∈ (normalizedSource original lowest forest candidate).gain.ends ∨
      ((data original.molecule lowest forest candidate).linksAt bottom).card = 1 ∨
      ((data original.molecule lowest forest candidate).linksAt bottom).card = 2 := by
  let target := normalizedSource original lowest forest candidate
  rcases supported with linked | marked
  · obtain ⟨link, incident⟩ := linked
    obtain ⟨edge, atEnd, sameLine⟩ := (target.molecule.data.links.lineIncident_iff_exists_end
      target.molecule.wellFormed.lineEndWellFormed link _).mp incident
    have sameEnd : edge = bottom :=
      target.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective sameLine
    have belongs : link ∈ (data original.molecule lowest forest candidate).linksAt bottom := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, sameEnd ▸ atEnd⟩
    have positive := Finset.card_pos.mpr ⟨link, belongs⟩
    have atMost := atMostTwoLinksPerEnd original.molecule lowest forest candidate bottom
    change ((data original.molecule lowest forest candidate).linksAt bottom).card ≤ 2 at atMost
    exact Or.inr (one_or_two_of_pos_le_two positive atMost)
  · change target.gain.LineHasGain target.molecule.wellFormed
      (target.molecule.data.incidence.lineOfEdge bottom.1) at marked
    have read : target.molecule.wellFormed.lineEndWellFormed.bottomEndOf
        (target.molecule.data.incidence.lineOfEdge bottom.1) = bottom :=
      target.molecule.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge bottom
    change target.molecule.wellFormed.lineEndWellFormed.bottomEndOf
      (target.molecule.data.incidence.lineOfEdge bottom.1) ∈ target.gain.ends at marked
    exact Or.inl (read ▸ marked)

/-- Exact product on literal normalized link identities. Only the finite
identity enumeration changes; every distance reads the SAME original z. -/
theorem replacementFactor_eq_actual_relaxed_link_product
    {d : ℕ} (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (candidate : Candidate M) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    initialLinkReplacementFactor M lowest labels boundary epsilon z candidate.1 =
      ∏ link : M.data.incidence.Link,
        initialLinkRelaxedFactor (boundary (linkEquiv M lowest forest candidate link).1) d epsilon
          (initialLinkDistance (wellFormed M lowest forest candidate) labels z link) := by
  symm
  unfold initialLinkReplacementFactor
  apply Fintype.prod_equiv (linkEquiv M lowest forest candidate)
  intro link
  congr 1

end

end Boltzmann.Estimates.Section92NormalizedRegularReadback
