module

public import Boltzmann.HardSphere.Section5MixedWordRegularState
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction

/-!
# Original absolute time domain of the constructed mixed word

The sorted literal event clocks lie strictly inside the original one-layer
window. Adding the SAME original clock origin gives the paper's whole real
domain, and the original physical-word parent relation respects that order.
No substitute layer convention or additional time-order assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} (tau : PositiveLayerWidth) {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau.1)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
local notation "State" => originalWordAssociatedState base G reduction schedule times injective

/-- Every original mixed-word real clock is distinct, with the common
absolute origin cancelling exactly. -/
theorem originalWordAssociatedState_time_injective : Function.Injective (State).2 := by
  intro first second equal
  apply (physicalCollisionWordAtomEquivIdentity Word).symm.injective
  apply (Events).injective
  apply injective
  change (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm first)) : ℝ) + reduction.realClockOrigin =
    (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm second)) : ℝ) + reduction.realClockOrigin at equal
  exact NNReal.coe_injective (add_right_cancel equal)

/-- The actual interior clocks give the complete original real domain D,
including every original mixed parent relation. -/
theorem originalWordAssociatedState_timeDomain
    (interior : ∀ event, times event ∈ Set.Ioo 0 tau.1) :
    (State).2 ∈ definition73RealAssociatedTimeDomain (data Word Kinds ell).layers tau := by
  have origin : reduction.realClockOrigin = ((ell : ℝ) - 1) * (tau.1 : ℝ) := by
    simp only [AssociatedTopologicalReduction.realClockOrigin, base.1.lowestLayer_eq]
  constructor
  · intro atom
    let event := Events ((physicalCollisionWordAtomEquivIdentity Word).symm atom)
    have positive : 0 < (times event : ℝ) := by exact_mod_cast (interior event).1
    have upper : (times event : ℝ) < (tau.1 : ℝ) := by exact_mod_cast (interior event).2
    change ((ell : ℝ) - 1) * (tau.1 : ℝ) < (times event : ℝ) + reduction.realClockOrigin ∧
      (times event : ℝ) + reduction.realClockOrigin < (ell : ℝ) * (tau.1 : ℝ)
    rw [origin]
    constructor <;> linarith
  · intro parent child related
    have before := physicalCollisionWordRawIncidence_eventIndex_lt_of_parent Word parent child related
    have increasing := originalWordEventEquiv_time_strictMono base G times injective schedule before
    change (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm child)) : ℝ) + reduction.realClockOrigin <
      (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm parent)) : ℝ) + reduction.realClockOrigin
    have strict : (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm child)) : ℝ) <
        (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm parent)) : ℝ) := NNReal.coe_lt_coe.mpr increasing
    linarith

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
