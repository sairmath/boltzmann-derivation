module

public import Boltzmann.Molecule.ActualCutCopyStarCoverage
public import Boltzmann.Molecule.Definition814ActualClassConditionalMeasure
public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# The actual fixed-side copy law is its own O-class boundary product

Consume the proved per-STAR geometry, not a caller-supplied correspondence.
Each affected original bond in the fixed output is now a free end and is
paired with an actual new fixed end of its OWN output maximal O-class.
Those choices are made before dimension, fixed phases, clocks and tests.

The independently constructed original complement-copy law is exactly the
product of residual Diracs at those actual fixed values, under the existing
inherited boundary from the SAME free input. The statement holds for every
free tuple, not merely an ambient AE set or a chosen contact support.
This is the native vector-copy part of (8.6)/(9.64); the remaining contact
profiles and the whole-tree selected-spine coverage are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutNativeCopyFactor

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open ActualCutCopyStarCoverage ActualCreatedFixedOrigin
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)

local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)

/-- Choose the actual copy supplied by the literal internal-O classification;
the choice is independent of every phase, dimension, time and test. -/
def pairedCopy (bond : BondOnSide data wf selection false edgeClass) :
    AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass :=
  Classical.choose (fixed_side_bond_has_created_copy data wf selection edgeClass bond).2

theorem pairedCopy_geometry (bond : BondOnSide data wf selection false edgeClass) :
    let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
    (Out).edgeForm star.val = .nonemptyEnd .free ∧
      (Out).SameMaximalOvSegment star.val
        (createdFixedOutput data wf selection edgeClass
          (pairedCopy data wf selection edgeClass bond)).val :=
  ⟨(fixed_side_bond_has_created_copy data wf selection edgeClass bond).1,
    Classical.choose_spec
      (fixed_side_bond_has_created_copy data wf selection edgeClass bond).2⟩

variable (d : ℕ)

/-- Actual free-output phases, restricted to these literal original bonds. -/
def freePhases (outer : Definition73RealAssociatedVariables d (Free)) :
    FreePhase data wf selection d edgeClass :=
  fun bond => outer.1
    (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨edgeClass, bond⟩))

/-- Native residual products evaluated at the fixed copy of each OWN pair,
not one newly sampled coordinate for each repeated original class. -/
def actualCopyProduct (fixed : Definition73FixedPhaseConfiguration d (Out)) :
    Measure (FixedPhase data wf selection d edgeClass) :=
  Measure.pi fun bond : BondOnSide data wf selection false edgeClass =>
    definition814SerialResidualDirac
      (fixed (createdFixedOutput data wf selection edgeClass
        (pairedCopy data wf selection edgeClass bond)))

theorem actualCopyProduct_eq_dirac (fixed : Definition73FixedPhaseConfiguration d (Out)) :
    actualCopyProduct data wf selection edgeClass d fixed =
      Measure.dirac (fun bond : BondOnSide data wf selection false edgeClass =>
        fixed (createdFixedOutput data wf selection edgeClass
          (pairedCopy data wf selection edgeClass bond))) := by
  unfold actualCopyProduct
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact ActualCutClassProduct.finitePiDirac _

/-- The actual supplied fixed tuple is retained and every new pair reads
the SAME free input. This is an exact positive-measure equality, including
empty fixed blocks and dimension zero. -/
theorem actualFixedCopyFiber_eq_actualCopyProduct
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer : Definition73RealAssociatedVariables d (Free)) :
    actualFixedCopyFiber data wf selection d edgeClass
        (freePhases data wf selection edgeClass d outer) =
      actualCopyProduct data wf selection edgeClass d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed outer)) := by
  rw [actualFixedCopyFiber_eq_dirac, actualCopyProduct_eq_dirac]
  apply congrArg Measure.dirac
  funext bond
  rw [createdFixedOutput_phase]
  change outer.1 (starBlocksOutputEquiv data wf selection true
    (Sum.inr ⟨edgeClass, freeAnchorBond data wf selection edgeClass⟩)) = _
  rw [starBlocksOutputEquiv_freeAnchor]

/-- Arbitrary SAME measurable input can use the literal O-copy product;
no independent indicator/profile-limit premise is introduced. -/
theorem lintegral_actualFixedCopyFiber_eq_actualCopyProduct
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer : Definition73RealAssociatedVariables d (Free))
    (Q : FixedPhase data wf selection d edgeClass → ℝ≥0∞) :
    (∫⁻ phases, Q phases ∂actualFixedCopyFiber data wf selection d edgeClass
      (freePhases data wf selection edgeClass d outer)) =
      ∫⁻ phases, Q phases ∂actualCopyProduct data wf selection edgeClass d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed outer)) := by
  rw [actualFixedCopyFiber_eq_actualCopyProduct]

end

end Boltzmann.Molecule.ActualCutNativeCopyFactor
