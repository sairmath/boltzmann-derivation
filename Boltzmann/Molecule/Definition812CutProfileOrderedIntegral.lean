module

public import Boltzmann.Molecule.Definition812CutLocalFactors
public import Boltzmann.Molecule.Definition812CutOrderedIntegral

/-!
# Literal local factors on the actual cut outputs

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67; Definition 8.3(1), Definition 8.12(2) and
Proposition 8.14, printed pages 68--73. Complete source contexts were read.

Genuine presentations retain the same ordered ports and serial partners.
The vector residual includes the C-position time shear; its scalar companion
is radius minus epsilon. Actual history-chart identities connect these
readers to the EXISTING residual and printed flux. Each original atom
occurs once in the actual free/remainder product and ordered ordinary
integral, with the same Q and outer-dependent fixed parameters.

The cut interpretation remains C-only, not general O-segment surgery.
The ordinary profiles are not singular Delta, and an arbitrary global
profile is not asserted to factor. Unit-mass/profile-scaling and limiting
operator bridges are separate. See docs/CUT_LOCAL_FACTORS_C543.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

set_option maxHeartbeats 800000 in
/-- The actual printed local residual-profile/flux product has the ordered
ordinary cut formula, with each original factor once, the SAME source Q,
and the constructed outer-dependent fixed parameters. This does not
identify the profile with a singular Delta or an arbitrary global mollifier. -/
theorem lintegral_toyCutOutput_profileFlux_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) (hQ : Measurable Q) :
    let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true original
    let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false original
    let freeProfiles := fun atom => profiles (data.toyCutOutputAtoms wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (data.toyCutOutputAtoms wellFormed selection false atom).val
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    (∫⁻ input, Q input * definition73AllEdgeProfileFluxProduct original epsilon profiles
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
      ∂definition73RealAssociatedLebesgueVolume d data.incidence) =
      ∫⁻ outer,
        definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (definition73GlueFixedPhase d Free
            (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2) *
          ∫⁻ inner, Q (chart.symm (outer, inner)) *
            definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
              (definition73GlueFixedPhase d Fixed
                (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
                inner.1, inner.2)
            ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
  dsimp only
  let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true original
  let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false original
  let freeProfiles := fun atom => profiles (data.toyCutOutputAtoms wellFormed selection true atom).val
  let fixedProfiles := fun atom => profiles (data.toyCutOutputAtoms wellFormed selection false atom).val
  have ordered := data.lintegral_toyCutOutput_ordered wellFormed selection d originalFixed Q
    (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles)
    (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles) hQ
    (measurable_definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
      (fun atom => measurableProfiles _))
    (measurable_definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
      (fun atom => measurableProfiles _))
  apply Eq.trans _ ordered
  apply lintegral_congr
  intro input
  rw [← data.toyCutOutputs_profileFluxProduct_mul wellFormed selection original epsilon profiles]
  exact (mul_assoc _ _ _).symm

end
end Boltzmann.Molecule.MoleculeData
