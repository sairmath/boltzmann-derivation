module

public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# Section 14: the original regular contact preserves relative speed

The actual serial C output has conserved momentum and pair energy;
therefore its relative speed equals the incoming pair's speed. The O
output is unchanged. This applies to the same literal raw contact state
used by the existing fixed-top source support theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped InnerProductSpace

noncomputable section

private theorem relative_speed {d : ℕ} (first second normal : Velocity d) (unit : ‖normal‖ = 1) :
    ‖HardSphere.postVelocity first second normal - HardSphere.postPartnerVelocity first second normal‖ =
      ‖first - second‖ := by
  have energy := HardSphere.postCollision_energy first second normal unit
  have momentum := congrArg (fun velocity : Velocity d => ‖velocity‖ ^ 2)
    (HardSphere.postCollision_momentum first second normal)
  rw [norm_add_sq_real, norm_add_sq_real] at momentum
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith

/-- The same original raw regular contact has equal incoming and outgoing
relative speeds, so the whole velocity-product bound can use either side. -/
theorem section14_relative_speed_eq_of_regularContact
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    ‖(state.1 (presentation.topEdgeAtSlot 0)).2 - (state.1 (presentation.topEdgeAtSlot 1)).2‖ =
      ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 - (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ := by
  let input := (state.2 atom, presentation.incomingPhasePair state.1)
  have output : presentation.outgoingPhasePair state.1 =
      definition73SerialOutput (M.atomKind atom) epsilon input := regular.2.2
  change ‖(presentation.outgoingPhasePair state.1).1.2 - (presentation.outgoingPhasePair state.1).2.2‖ =
    ‖(presentation.incomingPhasePair state.1).1.2 - (presentation.incomingPhasePair state.1).2.2‖
  rw [output]
  cases kind : M.atomKind atom with
  | C =>
      have unit := norm_definition73ContactNormal positive input regular.2.1
      exact relative_speed input.2.1.2 input.2.2.2 (definition73ContactNormal epsilon input) unit
  | O => rfl

end

end Boltzmann.Molecule
