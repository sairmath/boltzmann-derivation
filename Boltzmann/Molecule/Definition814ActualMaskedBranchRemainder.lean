module

public import Boltzmann.Molecule.Definition814OriginalChainBranchResidual
public import Boltzmann.Molecule.Definition814MaskedVectorRemainder

/-!
# The actual original chain mask and its ordinary-profile remainder

The finite mask is constructed from all original affected-class neighbor
indices, using the proved injective map to actual atom/serial-branch pairs.
Its membership is exactly the OriginalChainBranchResidual consumed-coordinate set; false remains
the first literal branch and true the second. Its cardinality counts each
actual printed coordinate once, including empty and one-bond classes.

The existing MaskedVectorRemainder remainder therefore omits exactly these O-vector profile
coordinates. C coordinates and inherited-end branches are retained. The
actual consumed zero equations are equivalent to the existing original
affected-bond diagonal and are supplied almost everywhere by the EXISTING
vector-only chain measure, simultaneously for every signed atom clock.
The same arbitrary joint Q is retained in the actual output factor split.

All remainder profiles here are ordinary nonnegative profiles. The
vector-only measure is not the full contact measure, and neither the
remaining radial/C singular factors nor Proposition 8.14 are closed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedBranchRemainder

open Classical MeasureTheory MaskedVectorRemainder
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalVectorMeasure
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Exactly the finite image of the actual original neighbor occurrences,
not a kind-based approximation and not a supplied mask parameter. -/
def actualConsumedMask (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    Finset (M.Atom × Bool) :=
  Finset.univ.image (affectedNeighborCoordinate hpath presentations selection)

/-- This finite mask and the actual printed-coordinate mask have exactly
the same membership, with the original ordered branch label retained. -/
theorem mem_actualConsumedMask (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (coordinate : M.Atom × Bool) :
    coordinate ∈ actualConsumedMask hpath presentations selection ↔
      coordinate ∈ consumedBranches hpath presentations selection := by
  simp [actualConsumedMask, consumedBranches, Set.mem_range]

/-- Every consumed vector coordinate is counted once. The summands are
the actual internal-neighbor counts of the original affected bond lists. -/
theorem card_actualConsumedMask (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (actualConsumedMask hpath presentations selection).card =
      ∑ edgeClass : AffectedOriginalClass hpath selection,
        ((bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1) := by
  rw [actualConsumedMask, Finset.card_image_of_injective _
    (affectedNeighborCoordinate_injective hpath presentations selection), Finset.card_univ]
  simp only [AffectedNeighbor, Neighbor, Fintype.card_sigma, Fintype.card_fin]

/-- C atoms never belong to the actual mask; for O atoms a branch with
either nonbond endpoint is also excluded. Thus external endpoint residuals
cannot accidentally be consumed by the internal bond-chain normalization. -/
theorem not_mem_actualConsumedMask_of_collision_or_nonbond
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (coordinate : M.Atom × Bool)
    (outside : M.atomKind coordinate.1 = .C ∨
      M.edgeForm (branchBottomEdge presentations coordinate) ≠ .bond ∨
      M.edgeForm (branchTopEdge presentations coordinate) ≠ .bond) :
    coordinate ∉ actualConsumedMask hpath presentations selection := by
  intro member
  have spec := consumedBranches_spec hpath presentations selection
    ((mem_actualConsumedMask hpath presentations selection coordinate).mp member)
  rcases outside with collision | bottom | top
  · rw [collision] at spec
    cases spec.1
  · exact bottom spec.2.1
  · exact top spec.2.2

/-- At the actual carrier, MaskedVectorRemainder's O-only test is redundant: membership
already proves O kind. This identifies its precise coordinate mask with
OriginalChainBranchResidual's literal printed branch reader, including the false/true order. -/
theorem actualMaskedCoordinate_eq
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool) :
    maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
        vectorProfiles coordinate.1 coordinate.2
        (branchPrintedResidual presentations epsilon state coordinate) =
      if coordinate ∈ consumedBranches hpath presentations selection then 1
      else vectorProfiles coordinate.1 coordinate.2
        (branchPrintedResidual presentations epsilon state coordinate) := by
  by_cases member : coordinate ∈ consumedBranches hpath presentations selection
  · have kind := (consumedBranches_spec hpath presentations selection member).1
    have marked := (mem_actualConsumedMask hpath presentations selection coordinate).mpr member
    simpa only [member, ite_true] using
      maskedVectorCoordinateProfile_of_marked_overlap
        (actualConsumedMask hpath presentations selection) vectorProfiles
        coordinate.1 coordinate.2 kind marked
        (branchPrintedResidual presentations epsilon state coordinate)
  · have unmarked : coordinate ∉ actualConsumedMask hpath presentations selection :=
      fun marked => member ((mem_actualConsumedMask hpath presentations selection coordinate).mp marked)
    simpa only [member, ite_false] using maskedVectorCoordinateProfile_of_unmarked
      (actualConsumedMask hpath presentations selection) vectorProfiles
      coordinate.1 coordinate.2 unmarked
      (branchPrintedResidual presentations epsilon state coordinate)

/-- Every unconsumed coordinate keeps the original profile; in particular
this applies to the other branch of a partially consumed O atom and to
the C/inherited branches excluded by the preceding incidence theorem. -/
theorem actualMaskedCoordinate_retains_unconsumed
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool)
    (unconsumed : coordinate ∉ consumedBranches hpath presentations selection) :
    maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
        vectorProfiles coordinate.1 coordinate.2
        (branchPrintedResidual presentations epsilon state coordinate) =
      vectorProfiles coordinate.1 coordinate.2
        (branchPrintedResidual presentations epsilon state coordinate) := by
  rw [actualMaskedCoordinate_eq, ite_eq_right unconsumed]

/-- The exact finite-mask equations consume precisely the existing
original bond diagonal, not all vector residuals of the touched atoms. -/
theorem actualConsumedEquations_iff_originalAffectedBondDiagonal
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∀ coordinate ∈ actualConsumedMask hpath presentations selection,
      branchPrintedResidual presentations epsilon state coordinate = 0) ↔
      OriginalAffectedBondDiagonal hpath selection d state.1 := by
  simp_rw [mem_actualConsumedMask]
  exact consumedBranches_zero_iff_originalAffectedBondDiagonal
    hpath presentations selection epsilon state

/-- The independently constructed original VECTOR-ONLY chain measure
supplies the actual masked equations simultaneously for all real clocks.
This AE conclusion is not transferred to an unrelated contact measure. -/
theorem ae_originalVectorOnly_actualConsumedEquations
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ phases ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ times : M.Atom → ℝ,
        ∀ coordinate ∈ actualConsumedMask hpath presentations selection,
          branchPrintedResidual presentations epsilon (phases, times) coordinate = 0 := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with phases diagonal
  intro times
  exact (actualConsumedEquations_iff_originalAffectedBondDiagonal
    hpath presentations selection epsilon (phases, times)).mpr diagonal

/-- Genuine actual free/fixed factor splitting with this derived mask.
Its input is exactly the consumed printed equations, rather than a new
factor-alignment package. Q remains a single original joint observable. -/
theorem actualMaskedRemainder_output_split
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (consumedZero : ∀ coordinate ∈
      actualConsumedMask wellFormed.linePathWellFormed presentations selection,
      branchPrintedResidual presentations epsilon state coordinate = 0) :
    let consumed := actualConsumedMask wellFormed.linePathWellFormed presentations selection
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let cutState := generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state
    let profiles := maskedResidualProfiles consumed vectorProfiles radialProfiles
    Q state *
      (definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection true wholePresentations)
        epsilon (fun atom => profiles
          (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
        (generalCutOutputState data wellFormed selection true cutState) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false wholePresentations)
        epsilon (fun atom => profiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputState data wellFormed selection false cutState)) =
      maskedRemainderDensity presentations epsilon consumed vectorProfiles radialProfiles Q state := by
  exact generalCutOutputs_maskedRemainderDensity_sameQ data wellFormed selection
    presentations epsilon (actualConsumedMask wellFormed.linePathWellFormed presentations selection)
    vectorProfiles radialProfiles Q state
    ((actualConsumedEquations_iff_originalAffectedBondDiagonal
      wellFormed.linePathWellFormed presentations selection epsilon state).mp consumedZero)

end

end Boltzmann.Molecule.ActualMaskedBranchRemainder
