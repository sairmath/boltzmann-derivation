module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorNativeReduction
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponentCount

/-!
# Direct native entry from the same already-cleaned current partition

The constructed actual cleanup already supplies a current Reduction 2 and
its strong lower alternative. Materialize that partition directly through
the literal fixed cut, keeping its numerical budget and lower component
count. No second cleanup or replacement partition is selected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The SAME current UD partition produces a native Reduction 2 with
unchanged numerical parameters and at least its original lower count. -/
theorem q1218_actual_current_native_entry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (V : data.incidence.proposition1217UD)
    {rho cFive : ℝ} (reduction : data.incidence.proposition1217ReductionTwo hbond V rho cFive)
    (alternative : ∀ K ∈ data.incidence.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card ∨
        (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, data.incidence.degreeIn V.state n = 3) :
    let F := generalCutOutputData data wf V.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf V.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf V
    F.incidence.proposition1217ReductionTwo native W rho cFive ∧
      data.incidence.bondComponentNumber V.lower ≤ F.incidence.bondComponentNumber W.lower := by
  intro F native W
  have degree : ∀ a ∈ V.lower, 3 ≤ data.incidence.degreeIn V.state a := by
    intro a member
    exact proposition1218_lower_degree_three_le_of_canonical wf.linePathWellFormed
      wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts reduction.canonical member
  refine ⟨⟨p1218_actual_fixed_partition_canonical data wf regular V reduction.canonical, ?_,
    p1218_actual_fixed_lowerComponents_of_current_alternative data wf regular hbond V alternative, ?_⟩,
    p1218_actual_fixed_lower_component_count_le data wf regular hbond V⟩
  · exact (Nat.cast_le.mpr (p1218_actual_fixed_full_upper_le data wf regular hbond V)).trans reduction.fullComponents
  · obtain ⟨E, count, good⟩ := reduction.connections
    have source : E ⊆ data.incidence.proposition1218GoodUDConnections V := by
      intro edge member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good edge member⟩
    have literal := p1218_actual_fixed_goodUD_card data wf regular hbond V degree
    have cards : E.card ≤ (F.incidence.proposition1218GoodUDConnections W).card :=
      (Finset.card_le_card source).trans_eq literal.symm
    exact ⟨F.incidence.proposition1218GoodUDConnections W,
      count.trans (Nat.cast_le.mpr cards), fun _ member => (Finset.mem_filter.mp member).2⟩

end Boltzmann.HardSphere
