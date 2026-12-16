module

public import Boltzmann.HardSphere.Section15ComponentCollisionBound
public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesCollision

/-!
# Actual first-crossing alternatives on a retained original component

Source: Proposition 15.1, page 186, applied to the component selected in
(5.96). Both closure bounds are proved on the original ambient E history,
using the actual restriction's atom and edge maps. No projected dynamics
certificate, collision-bound conclusion, or final algorithm case is input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

theorem section15ComponentFinalGrowth_crossing_connections
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma) (input : SubintervalSubsystemBFKInput)
    {target : MoleculeData} {components : Finset view.data.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization view.data target components)
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom}
    {steps : List (Finset target.incidence.Atom × Finset target.incidence.Atom ×
      List target.incidence.Atom)}
    (crossing : target.incidence.Section15FinalGrowthSourceCrossing orientation d A steps) :
    target.incidence.Section15FinalGrowthConnectionCase orientation d A steps := by
  obtain ⟨i, hi, before, after, previous, ne, _, conn, active, _, small, _, _, _, _,
    w, plus, minus, side⟩ := crossing
  refine ⟨i, hi, before, after, previous, ne, conn, active, small, w, plus, minus, ?_⟩
  have dimension := reduction.dimension_at_least_two
  have positive := section15FinalScale_positive d dimension i
  rcases side with upper | lower
  · left
    have collision := component_upperClosure_card_le_G_connections view reduction labels
      certificate sameTrajectory input R orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ upper collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩
  · right
    have collision := component_lowerClosure_card_le_G_connections view reduction labels
      certificate sameTrajectory input R orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ lower collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩

end
end Boltzmann.HardSphere.Section15
