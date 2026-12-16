module

public import Boltzmann.Molecule.ActualDescendantEnergyTelescoping
public import Boltzmann.Molecule.Core

/-!
# Original layer-frontier energy from literal local conservation

Locked arXiv:2408.07818v3, printed94, equation(9.107).
Sum local energy over the original atoms below a layer threshold. Shared
internal bonds cancel once on each side. Downward layer monotonicity
makes the incoming uncancelled edges ORIGINAL bottom ends. Every bond
crossing the threshold is an outgoing uncancelled edge of that same set.
Their total squared velocity is consequently bounded by ALL original
bottom-end energy, with coefficient one and no count or boundary-law input.

The preliminary finite-set identity applies to any downward-closed atom
set. The final theorem derives this closure from the original layer data.
Original bond identities, parallel possibilities and isolated empty ends
are retained; no forest, C/O restriction, momentum or source-AE premise is
needed. A later bridge must identify the paper's selected layer-cut ends
with these original frontier bonds; that identification is not assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerEnergyFrontier

open Classical
open scoped BigOperators

noncomputable section

/-- All uncancelled outgoing edges of a literal downward-closed atom set
are controlled by the original bottom ends, using only local energy. -/
theorem downward_closed_frontier_energy_le_bottom
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (selected : Finset M.Atom)
    (downward : ∀ {parent child : M.Atom}, parent ∈ selected →
      M.Parent parent child → child ∈ selected) :
    (∑ edge ∈ (selected.biUnion (M.definition73OutgoingEdgeSupport presentations)) \
        (selected.biUnion (M.definition73IncomingEdgeSupport presentations)),
      ‖velocity edge‖ ^ 2) ≤ ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
  let incoming := M.definition73IncomingEdgeSupport presentations
  let outgoing := M.definition73OutgoingEdgeSupport presentations
  let inputs := selected.biUnion incoming
  let outputs := selected.biUnion outgoing
  let energy : M.Edge → ℝ := fun edge => ‖velocity edge‖ ^ 2
  have incomingSum (atom : M.Atom) :
      (∑ edge ∈ incoming atom, energy edge) =
        ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 := by
    change (∑ edge ∈ {(presentations atom).bottomEdgeAtSlot 0,
      (presentations atom).bottomEdgeAtSlot 1}, energy edge) = _
    exact Finset.sum_pair (((presentations atom).bottomEdgeAtSlot_injective hpath).ne
      (by decide : (0 : Fin 2) ≠ 1))
  have outgoingSum (atom : M.Atom) :
      (∑ edge ∈ outgoing atom, energy edge) =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    change (∑ edge ∈ {(presentations atom).topEdgeAtSlot 0,
      (presentations atom).topEdgeAtSlot 1}, energy edge) = _
    exact Finset.sum_pair (((presentations atom).topEdgeAtSlot_injective hpath).ne
      (by decide : (0 : Fin 2) ≠ 1))
  have incomingDisjoint : Set.PairwiseDisjoint (↑selected : Set M.Atom) incoming := by
    intro first _ second _ different
    exact M.disjoint_definition73IncomingEdgeSupport_of_ne hpath presentations different
  have outgoingDisjoint : Set.PairwiseDisjoint (↑selected : Set M.Atom) outgoing := by
    intro first _ second _ different
    exact M.disjoint_definition73OutgoingEdgeSupport_of_ne hpath presentations different
  have totalEnergy : (∑ edge ∈ inputs, energy edge) = ∑ edge ∈ outputs, energy edge := by
    dsimp only [inputs, outputs]
    rw [Finset.sum_biUnion incomingDisjoint, Finset.sum_biUnion outgoingDisjoint]
    apply Finset.sum_congr rfl
    intro atom _
    rw [incomingSum, outgoingSum]
    exact localEnergy atom
  have cancelEnergy : (∑ edge ∈ inputs \ outputs, energy edge) =
      ∑ edge ∈ outputs \ inputs, energy edge :=
    Finset.sum_sdiff_eq_sum_sdiff_iff.mpr totalEnergy
  have bottomBoundary : inputs \ outputs ⊆ M.bottomEndEdges := by
    intro edge member
    obtain ⟨inInputs, notOutputs⟩ := Finset.mem_sdiff.mp member
    obtain ⟨parent, parentMember, incomingMember⟩ := Finset.mem_biUnion.mp inInputs
    have bottomAt : M.EdgeAtAtomOnSide parent .bottom edge :=
      (M.mem_definition73IncomingEdgeSupport_iff presentations parent edge).mp incomingMember
    rcases hpath.isBottomEnd_or_exists_top_incidence edge with bottom | ⟨child, topAt⟩
    · exact bottom
    · have parentVia : M.ParentVia edge parent child :=
        ⟨hpath.definition73EdgeForm_eq_bond_of_bottom_top bottomAt topAt, bottomAt, topAt⟩
      exact False.elim (notOutputs (Finset.mem_biUnion.mpr
        ⟨child, downward parentMember ⟨edge, parentVia⟩,
          (M.mem_definition73OutgoingEdgeSupport_iff presentations child edge).mpr topAt⟩))
  change (∑ edge ∈ outputs \ inputs, energy edge) ≤ _
  rw [← cancelEnergy]
  exact Finset.sum_le_sum_of_subset_of_nonneg bottomBoundary
    (fun edge _ _ => sq_nonneg ‖velocity edge‖)

/-- Original bonds crossing any layer threshold have total energy at
most the original bottom energy. Each literal edge is counted once. -/
theorem crossing_layer_bond_energy_le_bottom
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (threshold : ℕ) :
    (∑ edge ∈ data.incidence.bondEdges.filter (fun edge =>
      ∃ parent child : data.incidence.Atom, data.incidence.ParentVia edge parent child ∧
        threshold < (data.layers.atomLayer parent).1 ∧
          (data.layers.atomLayer child).1 ≤ threshold), ‖velocity edge‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
  let M := data.incidence
  let selected : Finset M.Atom := Finset.univ.filter fun atom =>
    (data.layers.atomLayer atom).1 ≤ threshold
  have downward : ∀ {parent child : M.Atom}, parent ∈ selected →
      M.Parent parent child → child ∈ selected := by
    intro parent child member relation
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (wellFormed.parentLayersMonotone relation).trans (Finset.mem_filter.mp member).2⟩
  have contained : M.bondEdges.filter (fun edge =>
      ∃ parent child : M.Atom, M.ParentVia edge parent child ∧
        threshold < (data.layers.atomLayer parent).1 ∧
          (data.layers.atomLayer child).1 ≤ threshold) ⊆
      (selected.biUnion (M.definition73OutgoingEdgeSupport presentations)) \
        (selected.biUnion (M.definition73IncomingEdgeSupport presentations)) := by
    intro edge member
    obtain ⟨_, parent, child, via, parentLayer, childLayer⟩ := Finset.mem_filter.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨child, Finset.mem_filter.mpr ⟨Finset.mem_univ _, childLayer⟩,
        (M.mem_definition73OutgoingEdgeSupport_iff presentations child edge).mpr via.2.2⟩, ?_⟩
    intro alsoIncoming
    obtain ⟨other, otherMember, otherIncoming⟩ := Finset.mem_biUnion.mp alsoIncoming
    have same : other = parent := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      ((M.mem_definition73IncomingEdgeSupport_iff presentations other edge).mp otherIncoming)
      via.2.1
    subst other
    exact (not_le_of_gt parentLayer) (Finset.mem_filter.mp otherMember).2
  exact (Finset.sum_le_sum_of_subset_of_nonneg contained
    (fun edge _ _ => sq_nonneg ‖velocity edge‖)).trans
      (downward_closed_frontier_energy_le_bottom M wellFormed.linePathWellFormed
        presentations velocity localEnergy selected downward)

end

end Boltzmann.Molecule.ActualLayerEnergyFrontier
