module

public import Boltzmann.HardSphere.Section5PenroseFootnote8Order
public import Boltzmann.HardSphere.Section5ActualAEAllowedRelabel

/-!
# Actual regular Penrose products from the original Footnote-8 relabeling

The retained molecule is the original creation/restriction realization,
with the original external root markers. Its original Footnote-8 condition,
together with the physical label commuting square, now supplies the proved
graph order internally. Both complete actual products use the independently
recomputed target selection and allowed carriers.

The shared INITIAL conull set precedes every trace, realization, molecule
presentation and Footnote-8 relabeling. No condition on an output preimage
is deduced from this initial-domain result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-- The original actual AL multiplier obeys the paper's retained-molecule
Footnote-8 relabeling condition on one uniform full-initial conull set.
The graph-order premise is proved from the actual creation and restriction. -/
theorem ae_allowedNoninteractionMultiplier_relabel_footnote8
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (two : 2 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (s_le_N : s ≤ N) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (F : Definition510SelectionForest base s_le_N Lambda)
        (small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda F.1)
        (schedule : Definition510OverlapSchedule base F.1) (created : LabeledMolecule)
        (trace : Definition510CreationTrace base F.1 schedule created)
        (realization : Definition510RetainedDiscardedRestrictionRealization F trace)
        (renamed : LabeledMolecule)
        (relabeling : Definition57OrderPreservingNonrootRelabeling
          realization.retainedWithExternalRoots renamed)
        (labels : ∀ line, renamed.labels (relabeling.dataIso.incidenceIso.lineEquiv line) =
          sigma (realization.retainedWithExternalRoots.labels line)) (tau : ℝ≥0),
        let preserving := definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling
          trace realization sigma relabeling labels
        allowedNoninteractionMultiplier base hd positive Lambda Gamma tau s_le_N two F
            (fun label => initial (admissible.toParticleLabelPerm label)) =
          allowedNoninteractionMultiplier
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau s_le_N two
            (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving)
            initial := by
  filter_upwards [ae_allowedNoninteractionMultiplier_relabel_regular hd positive Lambda Gamma two]
    with initial products
  intro s ell s_le_N sigma admissible base F small schedule created trace realization renamed
    relabeling labels tau
  exact products s ell s_le_N sigma admissible base F small
    (definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling
      trace realization sigma relabeling labels) tau

/-- The complete original actual AL-prime product in (5.29) uses the same
original Footnote-8 relabeling, with all factors and empty products retained. -/
theorem ae_allowedPrimeNoninteractionProduct_relabel_footnote8
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (two : 2 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (s_le_N : s ≤ N) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (F : Definition510SelectionForest base s_le_N Lambda)
        (small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda F.1)
        (schedule : Definition510OverlapSchedule base F.1) (created : LabeledMolecule)
        (trace : Definition510CreationTrace base F.1 schedule created)
        (realization : Definition510RetainedDiscardedRestrictionRealization F trace)
        (renamed : LabeledMolecule)
        (relabeling : Definition57OrderPreservingNonrootRelabeling
          realization.retainedWithExternalRoots renamed)
        (labels : ∀ line, renamed.labels (relabeling.dataIso.incidenceIso.lineEquiv line) =
          sigma (realization.retainedWithExternalRoots.labels line)) (tau : ℝ≥0),
        let preserving := definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling
          trace realization sigma relabeling labels
        (∏ overlap ∈ definition510PenroseAllowedPrime base s_le_N Lambda two F,
          possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap
            (fun label => initial (admissible.toParticleLabelPerm label))) =
        ∏ overlap ∈ definition510PenroseAllowedPrime
            (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N Lambda two
            (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving),
          possibleOverlapNoninteractionFactor
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau overlap initial := by
  filter_upwards [ae_allowedPrimeNoninteractionProduct_relabel_regular hd positive Lambda Gamma two]
    with initial products
  intro s ell s_le_N sigma admissible base F small schedule created trace realization renamed
    relabeling labels tau
  exact products s ell s_le_N sigma admissible base F small
    (definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling
      trace realization sigma relabeling labels) tau

end

end Boltzmann.HardSphere.Section5ActualAE
