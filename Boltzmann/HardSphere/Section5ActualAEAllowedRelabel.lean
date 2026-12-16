module

public import Boltzmann.HardSphere.Section5PenroseRegularRelabel
public import Boltzmann.HardSphere.Section5ActualAEPenroseFactorRelabel

/-!
# Original actual Penrose AL and AL-prime products under regular relabeling

The independently computed allowed carriers are identified by the proved
regular Penrose relabeling theorem. Each factor is the original actual
canonical-component noninteraction factor, whose physical covariance was
proved previously. No factor, index-map or product equality is assumed.

One full-initial conull set precedes all roots, layers, admissible actions,
original regular forests and closed time windows. This is an INITIAL-domain
product theorem; no exceptional initial set is removed from a raw output
fiber, and no output-domain operator assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-- The complete original actual AL multiplier is physically natural on
one uniform initial-volume domain. The target forest and allowed set are
constructed by the actual original selection, including discarded factors. -/
theorem ae_allowedNoninteractionMultiplier_relabel_regular
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (two : 2 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (s_le_N : s ≤ N) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (F : Definition510SelectionForest base s_le_N Lambda)
        (small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda F.1)
        (preserving : Definition510RootedComponentLabelOrderPreserving
          (sigma := sigma) base s_le_N F.1) (tau : ℝ≥0),
        allowedNoninteractionMultiplier base hd positive Lambda Gamma tau s_le_N two F
            (fun label => initial (admissible.toParticleLabelPerm label)) =
          allowedNoninteractionMultiplier
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau s_le_N two
            (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving)
            initial := by
  filter_upwards [ae_possibleOverlapNoninteractionFactor_relabel hd positive Lambda Gamma]
    with initial natural
  intro s ell s_le_N sigma admissible base F small preserving tau
  unfold allowedNoninteractionMultiplier
  rw [definition510PenroseAllowedSet_relabel_regular base s_le_N admissible two F small preserving,
    Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  exact natural s ell sigma admissible base overlap tau

/-- The complete original AL-prime product used in (5.29) obeys the same
actual factor law and the proved independently recomputed AL-prime carrier.
Empty products and neutral factors off component support remain unchanged. -/
theorem ae_allowedPrimeNoninteractionProduct_relabel_regular
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (two : 2 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (s_le_N : s ≤ N) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (F : Definition510SelectionForest base s_le_N Lambda)
        (small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda F.1)
        (preserving : Definition510RootedComponentLabelOrderPreserving
          (sigma := sigma) base s_le_N F.1) (tau : ℝ≥0),
        (∏ overlap ∈ definition510PenroseAllowedPrime base s_le_N Lambda two F,
          possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap
            (fun label => initial (admissible.toParticleLabelPerm label))) =
        ∏ overlap ∈ definition510PenroseAllowedPrime
            (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N Lambda two
            (definition510RelabelRegularSelectionForest base s_le_N admissible two F small preserving),
          possibleOverlapNoninteractionFactor
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau overlap initial := by
  filter_upwards [ae_possibleOverlapNoninteractionFactor_relabel hd positive Lambda Gamma]
    with initial natural
  intro s ell s_le_N sigma admissible base F small preserving tau
  rw [definition510PenroseAllowedPrime_relabel_regular base s_le_N admissible two F small preserving,
    Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  exact natural s ell sigma admissible base overlap tau

end

end Boltzmann.HardSphere.Section5ActualAE
