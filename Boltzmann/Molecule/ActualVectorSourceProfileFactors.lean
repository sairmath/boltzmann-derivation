module

public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition812GeneralCutAnchoredIntegral

/-!
# Actual anchored profile factors on the original vector-copy source

Locked paper: Proposition 8.14, equations (8.5)--(8.6), printed page 73.
The genuine original vector-block measure supplies its own affected-bond
diagonal. On this SAME source, every remaining original profile and flux
is retained by the actual anchored whole cut and by the product of its
two actual output factors. The original fixed tuple stays supplied, and
one common full-measure set works for every signed atom-clock tuple.

Profiles are arbitrary extended-nonnegative functions, including infinite
values; neither measurability nor finite-profile hypotheses are needed for
these AE equalities. In particular the already defined masked profiles
may be used as the remainder after the consumed O-copy factors.

This is not an ambient AE restriction or identification of the vector-only
base with the full radial/contact source. Weighted time integration and
the full native operator identity remain separate. Empty carriers and
all original fixed/free labels are retained.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorSourceProfileFactors

open Classical MeasureTheory
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOrderedIntegral MoleculeData.GeneralCutAnchoredIntegral
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic

/-- The actual anchored whole-cut profile equals the original profile
on the source's proved diagonal, simultaneously for all original clocks.
No caller-supplied diagonal or all-C assumption remains. -/
theorem ae_originalWholeProfile (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    ∀ᵐ block ∂originalVectorBlockMeasure hp ha selection d,
      ∀ times : Definition73RealAtomTimes M,
        definition73AllEdgeProfileFluxProduct
            (generalCutOriginalBranchPresentationFamily hp ha selection presentations)
            epsilon profiles
            (generalCutWholeParameterizedState data wellFormed selection d
              (generalCutAnchoredParameters data wellFormed selection d originalFixed)
              (generalCutRealAssociatedMeasurableEquiv hp ha selection d
                (originalVectorStarReader hp selection d block, times))) =
          definition73AllEdgeProfileFluxProduct presentations epsilon profiles
            (originalVectorAllEdgeReader hp selection d originalFixed block, times) := by
  filter_upwards [ae_originalVectorBlock_diagonal hp ha selection d originalFixed]
    with block diagonal
  intro times
  rw [generalCutAnchoredState_eq_phaseReader_glued]
  exact generalCutOriginal_profileFluxProduct hp ha selection presentations epsilon profiles
    (originalVectorAllEdgeReader hp selection d originalFixed block, times) diagonal

/-- The independent free/fixed output factors multiply to the SAME
original factor on the SAME vector source. Both outputs use the actual
anchor read from their common free input, not independent fixed values. -/
theorem ae_originalOutputProfile (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom =>
      profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom =>
      profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    ∀ᵐ block ∂originalVectorBlockMeasure hp ha selection d,
      ∀ times : Definition73RealAtomTimes M,
        let input : Definition73RealAssociatedVariables d M :=
          (originalVectorStarReader hp selection d block, times)
        definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
            (generalCutOutputParameterizedState data wellFormed selection d true
              (parameters (chart input).1) (chart input).1) *
          definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
            (generalCutOutputParameterizedState data wellFormed selection d false
              (parameters (chart input).1) (chart input).2) =
          definition73AllEdgeProfileFluxProduct presentations epsilon profiles
            (originalVectorAllEdgeReader hp selection d originalFixed block, times) := by
  dsimp only
  filter_upwards [ae_originalVectorBlock_diagonal hp ha selection d originalFixed]
    with block diagonal
  intro times
  have freeRead := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed
      (originalVectorStarReader hp selection d block, times) true
  have fixedRead := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed
      (originalVectorStarReader hp selection d block, times) false
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at freeRead fixedRead
  rw [← freeRead, ← fixedRead]
  exact (generalCutOutputs_profileFluxProduct_mul data wellFormed selection
    (generalCutOriginalBranchPresentationFamily hp ha selection presentations) epsilon profiles
    (generalCutOriginalState hp ha selection
      (originalVectorAllEdgeReader hp selection d originalFixed block, times))).trans
    (generalCutOriginal_profileFluxProduct hp ha selection presentations epsilon profiles
      (originalVectorAllEdgeReader hp selection d originalFixed block, times) diagonal)

end

end Boltzmann.Molecule.ActualVectorSourceProfileFactors
