module

public import Boltzmann.Molecule.Cutting.InitialGainAllocation

/-!
# The actual bottom-port capacity of selected singleton gains

An original gain has one original bottom-end identity, and different
identities give different bottom ports at an atom. The bound two comes
from the molecule's proved bottom valence, not from a new counting
assumption. This is the unary counterpart of the initial-link capacity
used by the Section 12 initial-support branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainBottomCapacity

open Classical
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {data : MoleculeData}

theorem port_side (wellFormed : data.WellFormed)
    (bottom : data.incidence.BottomEnd) (port : data.incidence.Port)
    (atBottom : data.incidence.portEdge port = bottom.1) :
    data.incidence.portSide port = .bottom := by
  rcases ((data.incidence.isBottomEnd_iff bottom.1).mp bottom.2).2 with
    empty | ⟨original, member, side⟩
  · exact False.elim
      (InitialGainGoodness.empty_gain_has_no_port wellFormed empty ⟨port, atBottom⟩)
  · have same := InitialGainGoodness.port_unique wellFormed bottom atBottom
      ((data.incidence.mem_portsOfEdge _ _).mp member)
    exact same.symm ▸ side

private def chosenPort (gain : InitialGainSet data) (atom : data.incidence.Atom)
    (marked : {bottom // bottom ∈ InitialGainAllocation.onAtoms gain {atom}}) :
    data.incidence.Port :=
  Classical.choose ((InitialGainAllocation.mem_onAtoms gain {atom} marked.1).mp marked.2).2

private theorem chosenPort_spec (gain : InitialGainSet data) (atom : data.incidence.Atom)
    (marked : {bottom // bottom ∈ InitialGainAllocation.onAtoms gain {atom}}) :
    data.incidence.portEdge (chosenPort gain atom marked) = marked.1.1 ∧
      data.incidence.portAtom (chosenPort gain atom marked) = atom := by
  have specification := Classical.choose_spec
    ((InitialGainAllocation.mem_onAtoms gain {atom} marked.1).mp marked.2).2
  exact ⟨specification.1, Finset.mem_singleton.mp specification.2⟩

/-- The original selected ends at one atom inject into its actual bottom
ports. The map preserves the original edge literally. -/
def bottomPortEmbedding (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (atom : data.incidence.Atom) :
    {bottom // bottom ∈ InitialGainAllocation.onAtoms gain {atom}} ↪
      {port // port ∈ data.incidence.bottomPortsAt atom} where
  toFun marked := ⟨chosenPort gain atom marked,
    (data.incidence.mem_bottomPortsAt atom _).mpr
      ⟨(chosenPort_spec gain atom marked).2,
        port_side wellFormed marked.1 _ (chosenPort_spec gain atom marked).1⟩⟩
  inj' := by
    intro first second same
    apply Subtype.ext
    apply Subtype.ext
    have ports := congrArg Subtype.val same
    exact (chosenPort_spec gain atom first).1.symm.trans
      ((congrArg data.incidence.portEdge ports).trans (chosenPort_spec gain atom second).1)

/-- No singleton Three or Four piece can spend more than two original
bottom-end gains; this is derived from its real molecule incidence. -/
theorem card_at_atom_le_two (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (atom : data.incidence.Atom) :
    (InitialGainAllocation.onAtoms gain {atom}).card ≤ 2 := by
  have bound := Fintype.card_le_of_injective
    (bottomPortEmbedding gain wellFormed atom)
    (bottomPortEmbedding gain wellFormed atom).injective
  simpa only [Fintype.card_coe, wellFormed.atomsHaveTwoBottomPorts atom] using bound

end
end Boltzmann.Molecule.InitialGainBottomCapacity
