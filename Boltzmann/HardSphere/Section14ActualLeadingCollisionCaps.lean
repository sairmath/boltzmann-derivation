module

public import Boltzmann.Molecule.Section14ActualLeadingFamily
public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.HardSphere.Section4ActualCapAgreement
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRankBound

/-!
# Original all-mixed collision caps of the actual leading family

The leading family in (14.3)-(14.4) retains the exact original T
representative, zero all-atom recollision number and strict particle cap.
Its whole C/O line-collision graph has zero circuit rank: the genuine
line-graph rank is bounded by the original all-atom bond rank. Every
component has no more particles or rank than that same whole graph.

This produces the actual original component caps for the subsequent
O-prefix gate consumer. No joint cap, gate, collision embedding or residual
coverage is assumed or supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualLeadingCollisionCaps

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-- The actual leading source produces its original particle and rank
caps on the complete mixed C/O line-collision graph. -/
theorem originalLeading_componentCaps
    {parameters : MoleculeData.Definition320TParameters} {n : ℕ} {M : LabeledMolecule}
    (leading : Section14ActualLeadingRepresentative parameters n M) :
    (M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.clusterCap parameters.recollisionCap := by
  let graph := M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts
  have bondRank : (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank = 0 := by
    rw [section14_whole_bond_rank_eq_recollisionNumber]
    exact leading.rhoZero
  have bound := M.data.incidence.circuitRank_lineCollision_le_atomBond
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts
  have graphRank : graph.circuitRank = 0 :=
    le_antisymm (bound.trans_eq bondRank) graph.circuitRank_nonneg
  intro vertex
  constructor
  · calc
      Fintype.card (graph.ComponentVertex (graph.componentOf vertex)) ≤
          Fintype.card M.data.incidence.Line :=
        Fintype.card_le_of_injective
          (fun line : graph.ComponentVertex (graph.componentOf vertex) => line.val)
          Subtype.val_injective
      _ = M.data.incidence.lineCount := Identity.card
      _ ≤ parameters.clusterCap := Nat.le_of_lt leading.particleCap
  · change (graph.componentSubgraph (graph.componentOf vertex)).circuitRank ≤
      (parameters.recollisionCap : ℤ)
    have componentRank := graph.circuitRank_componentSubgraph_le (graph.componentOf vertex)
    rw [graphRank] at componentRank
    omega

end

end Boltzmann.HardSphere.Section14ActualLeadingCollisionCaps
