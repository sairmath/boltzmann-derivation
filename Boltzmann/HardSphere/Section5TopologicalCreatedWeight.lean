module

public import Boltzmann.HardSphere.Section5TopologicalSourcePresentation
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525FullSourceReindexing
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# The complete body multiplier and weight on created targets

The proved geometric reconstruction supplies the original source isomorphism
from ANY physical created-target isomorphism. Actual body AL invariance
therefore makes the whole allowed multiplier target-determined, pointwise.
Reuse the existing chosen source of a literal created target. Its resulting
weight has the original target O-atom sign, literal three-factor paper
weight and COMPLETE AL product. Every source forgetting to that same literal
target has exactly this weight at every input, without a dynamics boundary.
General presentation invariance remains AE; it is not promoted to pointwise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)

/-- Actual complete AL products agree under ANY physical isomorphism of
their created targets. The original base/forest reconstruction is already
proved and supplies the needed source isomorphism; no multiplier premise. -/
theorem physicalSourceAllowed_eq_of_targetIso
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : PhysicalLabeledMoleculeIso (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase first.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two first.2.1 initial =
      allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase second.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two second.2.1 initial := by
  obtain ⟨sourceIso⟩ := definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved first second ⟨iso⟩
  exact allowedNoninteractionMultiplier_presentation_eq hd positive two tau sourceIso initial

/-- Reconstruct the full actual AL multiplier using the EXISTING chosen
source in the literal target's forgetful fiber. Independence is proved below;
this is not asserted to be a new intrinsic target formula for AL. -/
def physicalCreatedAllowedMultiplier
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  let source := definition510Equation525PhysicalChosenSourceOfCreated target
  allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase source.1)
    hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial

/-- Every original source has exactly the reconstructed multiplier on its
own literal created target, at EVERY input. This discharges source choice
independence without a supplied AL or operator equality. -/
theorem physicalSourceAllowed_eq_created
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial =
      physicalCreatedAllowedMultiplier hd positive two tau
        (definition510Equation525PhysicalForget source) initial := by
  apply physicalSourceAllowed_eq_of_targetIso hd positive two tau (initial := initial)
  rw [definition510Equation525PhysicalForget_chosenSourceOfCreated]
  exact PhysicalLabeledMoleculeIso.refl _

/-- The complete target weight: original O-atom parity, all three literal
body paper factors, and the full reconstructed original AL multiplier. -/
def physicalCreatedWeight
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  overlapAtomSign target.1.data *
    paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau initial
      (definition510PhysicalCreatedPaperOAtomIndexing two target) *
    physicalCreatedAllowedMultiplier hd positive two tau target initial

/-- Complete original source/created weight compatibility is POINTWISE
when the forgotten target is literally the same target. General physical
presentation invariance is still only claimed in its proved AE sense. -/
theorem physicalSourceWeight_eq_createdWeight
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) :
    physicalSourceWeight hd positive two tau source initial =
      physicalCreatedWeight hd positive two tau (definition510Equation525PhysicalForget source) initial := by
  unfold physicalSourceWeight physicalCreatedWeight
  rw [definition510Equation525PhysicalSourceTarget_overlapAtomSign_eq_forestSign,
    physicalSourceAllowed_eq_created hd positive two tau source initial]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
