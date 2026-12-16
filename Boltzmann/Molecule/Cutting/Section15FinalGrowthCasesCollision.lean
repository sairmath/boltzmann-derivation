module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSource
public import Boltzmann.HardSphere.Section15LowerClosureCollisionBound

/-!
# Actual first-crossing connection bounds on the same original E history

Source: arXiv:2408.07818v3, page186, Proposition15.1 case(2), invoking
Proposition15.2 on the upper or lower original closure. The actual entry,
atom carrier, physical particle labels, event map and E trajectory are kept
unchanged. Both directions use the already proved original-history bounds.

The prescribed reduction, label agreement and same-E certificate are explicit
INTERNAL realization dependencies, not named external inputs or conclusions
deduced from source support. The independent pointwise subsystem BFK input
is retained. No AE statement is specialized to an arbitrary trajectory.
This conditional integration is not the original Proposition15.1 theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- An actual first-crossing entry and its strictly large original connection
side. The stronger particle threshold and the printed D*K threshold are both
recorded, on the same original set and the same side. -/
def Section15FinalGrowthConnectionCase (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (d : ℕ) (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)) : Prop :=
  ∃ (i : ℕ) (hi : i < steps.length),
    section15FinalGrowthBase A steps i = steps[i].1 ∧
    section15FinalGrowthBase A steps (i + 1) = steps[i].2.1 ∧
    (∀ j ≤ i, M.recollisionNumber h (section15FinalGrowthBase A steps j) <
      (section15FinalScale d j : ℤ)) ∧
    steps[i].1.Nonempty ∧ (M.bondSimpleGraph steps[i].1).Preconnected ∧
    M.section15SourceXZero steps[i].1 ≠ ∅ ∧
    M.recollisionNumber h steps[i].1 < (section15FinalScale d i : ℤ) ∧
    ∃ w : M.Section15TransversalWitness steps[i].1,
      M.section15XPlus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.plus ∧
      M.section15XMinus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.minus ∧
      ((section15FinalScaleParticle d (section15FinalScale d i) <
          (M.section15UpperConnections h steps[i].1).card ∧
        section15FinalD d * section15FinalScale d i <
          (M.section15UpperConnections h steps[i].1).card) ∨
       (section15FinalScaleParticle d (section15FinalScale d i) <
          (M.section15LowerConnections h steps[i].1).card ∧
        section15FinalD d * section15FinalScale d i <
          (M.section15LowerConnections h steps[i].1).card))

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The /40 side from an actual source crossing forces the unchanged strict
connection threshold using its genuine original-E Proposition15.2 bound. -/
theorem section15FinalGrowth_crossing_connections
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    {A : Finset view.data.incidence.Atom}
    {steps : List (Finset view.data.incidence.Atom × Finset view.data.incidence.Atom ×
      List view.data.incidence.Atom)}
    (crossing : view.data.incidence.Section15FinalGrowthSourceCrossing orientation d A steps) :
    view.data.incidence.Section15FinalGrowthConnectionCase orientation d A steps := by
  obtain ⟨i, hi, before, after, previous, ne, _, conn, active, _, small, _, _, _, _,
    w, plus, minus, side⟩ := crossing
  refine ⟨i, hi, before, after, previous, ne, conn, active, small, w, plus, minus, ?_⟩
  have dimension := reduction.dimension_at_least_two
  have positive := section15FinalScale_positive d dimension i
  rcases side with upper | lower
  · left
    have collision := prescribed_upperClosure_card_le_G_connections view reduction labels
      certificate sameTrajectory input orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ upper collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩
  · right
    have collision := prescribed_lowerClosure_card_le_G_connections view reduction labels
      certificate sameTrajectory input orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ lower collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩

end
end Boltzmann.HardSphere.Section15
