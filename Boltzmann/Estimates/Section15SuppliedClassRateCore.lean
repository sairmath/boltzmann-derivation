module

public import Boltzmann.Estimates.Section15SuppliedClassRateCandidates
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers
public import Boltzmann.Estimates.Prop97PerLeafCoreAdapter

/-!
# Section 15 supplied class rate: candidate profiles and the per-leaf core of a branch Output

Locked source: arXiv:2408.07818v3, printed page 178 (the page-178 profile `(|M|, ρ', κ)` of a
truncation class, the Chapter 15 operation sequences with at most `C^{|M|} |log ε|^{C* ρ}`
sub-cases) and Proposition 10.1 (the normalization of the initial links keeps the incidence and
the layers).

* The Proposition 10.1 candidates of a whole-class representative keep its page-178 profile
  (`atomCount_wholeClassCandidate`, `truncationTopKappa_wholeClassCandidate`,
  `truncationLowerRho_wholeClassCandidate`) and its corrected `ρ`.
* A Chapter 15 `BranchOutput` of a source with `1 ≤ ρ` and `ρ' + κ ≤ ρ` has the per-leaf core
  of the Section 9.2 engine with the doubled count constant (`doubledConstants`,
  `branchPerLeafCore`): its leaf count `C^m |log ε|^{C*(1+ρ'+κ)}` is at most
  `C^m |log ε|^{2C* ρ}`. The core has the same word, legality, classification and once-gain
  ledger.

Nonclaims: no export, leaf sum or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateCore

open Classical Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Section92NormalizedRegularReadback
open Section6ActualPositiveLayerTruncationClassReadback Section15ClassCoverage
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15SuppliedClassRateCandidates
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## The profile of a candidate -/

section Profile

variable {caps : MoleculeData.Definition320Parameters} {s : ℕ}
  (target : ActualPositiveTruncationWholeClass caps s)
  (candidate : Candidate (Quotient.out target).1.molecule)

theorem atomCount_wholeClassCandidate :
    (wholeClassCandidate target candidate).molecule.data.incidence.atomCount =
      (Quotient.out target).1.molecule.data.incidence.atomCount :=
  rfl

theorem truncationTopKappa_wholeClassCandidate :
    truncationTopKappa (wholeClassCandidate target candidate) =
      truncationTopKappa (Quotient.out target).1 :=
  rfl

theorem truncationLowerRho_wholeClassCandidate :
    truncationLowerRho (wholeClassCandidate target candidate) =
      truncationLowerRho (Quotient.out target).1 := by
  unfold truncationLowerRho
  rw [show (wholeClassCandidate target candidate).initialSupportParticleNumber =
      (Quotient.out target).1.initialSupportParticleNumber from
    normalized_initialSupportParticleNumber _ _ _ candidate]
  rfl

theorem definition71Rho_wholeClassCandidate :
    (wholeClassCandidate target candidate).definition71Rho =
      (Quotient.out target).1.definition71Rho :=
  normalized_correctedRho_eq_original _ _ _ candidate

theorem rootCard_wholeClassCandidate :
    Proposition97Blueprint.rootCard (wholeClassCandidate target candidate) = s :=
  wholeClassCandidate_rootCard target candidate

end Profile

/-! ## The per-leaf core of a branch Output -/

section Core

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The constants of a branch Output with the count constant doubled. -/
def doubledConstants (constants : Constants) : Constants where
  caseBase := constants.caseBase
  caseBase_one := constants.caseBase_one
  cStar := 2 * constants.cStar
  cStar_one := by linarith [constants.cStar_one]
  cThirteen := constants.cThirteen
  cThirteen_pos := constants.cThirteen_pos

/-- The page-178 leaf count of a source with `1 ≤ ρ` and `ρ' + κ ≤ ρ` is a per-leaf-core leaf
count with the doubled count constant. -/
theorem leafCount_doubled (constants : Constants) {word : Word source d}
    (rhoOne : 1 ≤ source.definition71Rho)
    (profileLe : truncationLowerRho source + truncationTopKappa source ≤ source.definition71Rho)
    (logOne : 1 ≤ |Real.log epsilon|)
    (count : LeafCountBound constants epsilon word) :
    (Fintype.card (Leaf word) : ℝ) ≤
      (doubledConstants constants).caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon|
          ((doubledConstants constants).cStar * (source.definition71Rho : ℝ)) := by
  refine count.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans
    constants.caseBase_one) _))
  apply Real.rpow_le_rpow_of_exponent_le logOne
  change constants.cStar * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
    (2 * constants.cStar) * (source.definition71Rho : ℝ)
  have starNonnegative : 0 ≤ constants.cStar := zero_le_one.trans constants.cStar_one
  have cast : (1 : ℝ) + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) ≤
      2 * (source.definition71Rho : ℝ) := by
    have rhoReal : (1 : ℝ) ≤ (source.definition71Rho : ℝ) := by exact_mod_cast rhoOne
    have profileReal : (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) ≤
        (source.definition71Rho : ℝ) := by exact_mod_cast profileLe
    linarith
  nlinarith

/-- **The per-leaf core of a Chapter 15 branch Output**, with the doubled count constant. -/
def branchPerLeafCore {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} {lower : ℝ}
    (output : BranchOutput constants input lower)
    (rhoOne : 1 ≤ source.definition71Rho)
    (profileLe : truncationLowerRho source + truncationTopKappa source ≤ source.definition71Rho)
    (logOne : 1 ≤ |Real.log epsilon|) :
    PerLeafCore (doubledConstants constants) input where
  word := output.word
  legal := output.legal
  leafCount := leafCount_doubled constants rhoOne profileLe logOne output.leafCount
  classified := output.classified
  paidOnce := output.paidOnce

@[simp] theorem branchPerLeafCore_word {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} {lower : ℝ}
    (output : BranchOutput constants input lower)
    (rhoOne : 1 ≤ source.definition71Rho)
    (profileLe : truncationLowerRho source + truncationTopKappa source ≤ source.definition71Rho)
    (logOne : 1 ≤ |Real.log epsilon|) :
    (branchPerLeafCore output rhoOne profileLe logOne).word = output.word :=
  rfl

end Core

end

end Boltzmann.Estimates.Section15SuppliedClassRateCore
