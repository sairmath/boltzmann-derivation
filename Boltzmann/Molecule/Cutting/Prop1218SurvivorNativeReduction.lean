module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorConnections
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedCanonical
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedGoodCount
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLayerFull

/-!
# Actual native Reduction 2 on the same cleanup survivor

Retain the original upper carrier and the cleanup's exact survivor port
forms. Its actual strong lower-component alternative supplies the native
condition, while the original full-upper budget and good-UD source count
survive. All four fields are derived on the same materialized survivor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Materialize the same cleanup survivor as a whole native Reduction 2
object, with the unchanged original numerical budgets. -/
theorem p1218_survivor_native_reductionTwo
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    {rho cFive : ℝ} (reduction : data.incidence.proposition1217ReductionTwo hbond U rho cFive)
    (S : Finset data.incidence.Atom) (inside : S ⊆ U.state) (keep : U.upper ⊆ S)
    (forms : ∀ p : data.incidence.Port, data.incidence.portAtom p ∈ S →
      data.incidence.portForm S p = data.incidence.portForm U.state p) :
    let V := U.retain S inside
    (∀ K ∈ data.incidence.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card ∨
        (data.incidence.udIntactBondsBetween hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, data.incidence.degreeIn V.state n = 3) →
    let F := generalCutOutputData data wf Sᶜ false
    let native := (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf V
    F.incidence.proposition1217ReductionTwo native W rho cFive := by
  intro V alternative F native W
  let M := data.incidence
  have canonical := p1218_survivor_partition_canonical U reduction.canonical S inside forms
  have degree : ∀ a ∈ V.lower, 3 ≤ M.degreeIn V.state a := by
    intro a member
    exact proposition1218_lower_degree_three_le_of_canonical wf.linePathWellFormed
      wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts canonical member
  refine ⟨p1218_actual_fixed_partition_canonical data wf regular V canonical, ?_,
    p1218_actual_fixed_lowerComponents_of_current_alternative data wf regular hbond V alternative, ?_⟩
  · have budget := p1218_actual_fixed_full_upper_le data wf regular hbond V
    have same := p1218_survivor_full_upper_eq U S inside keep forms
    have original : F.incidence.proposition1217FullComponentNumber W ≤
        M.proposition1217FullComponentNumber U := by
      exact budget.trans_eq same
    exact (Nat.cast_le.mpr original).trans reduction.fullComponents
  · obtain ⟨E, count, good⟩ := reduction.connections
    have source : E ⊆ M.proposition1218GoodUDConnections U := by
      intro e member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good e member⟩
    have survives := p1218_survivor_goodUD_card_le hbond U S inside keep forms alternative
    have literal := p1218_actual_fixed_goodUD_card data wf regular hbond V degree
    have cards : E.card ≤ (F.incidence.proposition1218GoodUDConnections W).card := by
      exact ((Finset.card_le_card source).trans survives).trans_eq literal.symm
    exact ⟨F.incidence.proposition1218GoodUDConnections W,
      count.trans (Nat.cast_le.mpr cards), fun _ member => (Finset.mem_filter.mp member).2⟩

end Boltzmann.Molecule.RawIncidence
