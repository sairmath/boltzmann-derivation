module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedConnections

/-!
# Exact good-UD count of the actual retained molecule

Lower degree at least three equates ambient and post-cut goodness in the
original state. The actual intact-bond bijection therefore preserves the
number of good UD connections exactly, including parallel bond identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem good_bond_card {M : RawIncidence} (U : M.proposition1217UD) :
    (Finset.univ.filter (fun b : M.BondEdge => M.proposition1217IsGoodUDConnection U b.val)).card =
      (M.proposition1218GoodUDConnections U).card := by
  classical
  refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
  · intro b member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
  · intro a _ b _ equal
    exact Subtype.ext equal
  · intro e member
    have good := (Finset.mem_filter.mp member).2
    have form : M.edgeForm e = .bond := by
      obtain ⟨_, _, _, _, _, via | via⟩ := good.1 <;> exact via.1
    exact ⟨⟨e, form⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩, rfl⟩

/-- The actual standalone remainder has precisely the source good-UD
count whenever retained lower atoms have degree at least three. -/
theorem p1218_actual_fixed_goodUD_card
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (degree : ∀ a ∈ U.lower, 3 ≤ data.incidence.degreeIn U.state a) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    (fixed.incidence.proposition1218GoodUDConnections W).card =
      (data.incidence.proposition1218GoodUDConnections U).card := by
  classical
  intro fixed W
  obtain ⟨bonds, _, range, _, _, postCut⟩ := p1218_actual_fixed_connections data wf regular hbond U
  have good (b : fixed.incidence.BondEdge) :
      fixed.incidence.proposition1217IsGoodUDConnection W b.val ↔
        data.incidence.proposition1217IsGoodUDConnection U (bonds b).val :=
    (postCut b).trans (proposition1218_postCutGoodUDConnection_iff wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts degree _)
  rw [← good_bond_card W, ← good_bond_card U]
  refine Finset.card_bij (fun b _ => bonds b) ?_ ?_ ?_
  · intro b member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (good b).mp (Finset.mem_filter.mp member).2⟩
  · intro a _ b _ equal
    exact bonds.injective equal
  · intro e member
    have original := (Finset.mem_filter.mp member).2
    obtain ⟨b, equal⟩ := (range e).mpr original.1.1
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (good b).mpr (equal.symm ▸ original)⟩, equal⟩

end Boltzmann.Molecule.RawIncidence
