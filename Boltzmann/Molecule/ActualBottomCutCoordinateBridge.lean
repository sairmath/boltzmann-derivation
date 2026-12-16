module

public import Boltzmann.Molecule.SmallBottomCutStep
public import Boltzmann.Molecule.ActualRetainedCutCoordinateBridge

/-!
# Literal bottom-boundary expansion for the existing actual cut chart

The bottom subtuple expands back to the SAME actual ALL-fixed boundary
because both children's bottom-only orientation is derived from the original
small/noEmpty geometry. The FREE tuple is precisely the inherited original
tuple, independent of the current outer raw state. These two identities feed
the existing complete-component update executor. The orientation-independent
raw/associated recovery theorem is reused, not redeclared.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCutCoordinateBridge

open Classical
open SmallBottomCutStep RetainedFixedBottomDisintegration RetainedBottomStarFiber
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral

noncomputable section

/-- Re-expanding the literal bottom projection yields EVERY supplied
current fixed coordinate. No boundary-alignment premise is accepted. -/
theorem outputFixedBottomFromFreeState_allFixed
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (selection : Finset data.incidence.Atom) (d : ℕ) (side : Bool)
    (fixed : FixedBottomPhase d data.incidence)
    (outer : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    fixedBottomToAllFixed (generalCutOutputData data wf selection side)
        (output_fixedEndsAreBottom data wf small noEmpty fixedAreBottom selection side)
        (outputFixedBottomFromFreeState data wf selection side fixedAreBottom fixed outer) =
      generalCutOutputFixedParameters data wf selection d side
        (generalCutAnchoredParameters data wf selection d
          (fixedBottomToAllFixed data fixedAreBottom fixed)
          (definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence outer.1, outer.2)) :=
  rfl

/-- The actual FREE fixed boundary is independent of the outer state,
including the zero state used when entering the native FREE recursion. -/
theorem outputFixedBottomFromFreeState_allFixed_free
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (fixed : FixedBottomPhase d data.incidence)
    (outer : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    fixedBottomToAllFixed (generalCutOutputData data wf selection true)
        (output_fixedEndsAreBottom data wf small noEmpty fixedAreBottom selection true)
        (outputFixedBottomFromFreeState data wf selection true fixedAreBottom fixed outer) =
      generalCutFreeFixedParameters data wf selection d
        (fixedBottomToAllFixed data fixedAreBottom fixed) := by
  rw [outputFixedBottomFromFreeState_allFixed data wf small noEmpty fixedAreBottom
      selection d true fixed outer,
    generalCutOutputFixedParameters_anchored_free]

end

end Boltzmann.Molecule.ActualBottomCutCoordinateBridge
