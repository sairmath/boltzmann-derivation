module

public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Actual descendant energy cancels to the original bottom boundary

Locked arXiv:2408.07818v3, Proposition9.8, equations(9.83) and(9.87),
printed90--91. The hypotheses are the literal local energy equalities on
the original edge variables. Summing these equalities over the actual
reflexive descendant set counts each same-side edge once. Shared original
bonds cancel, leaving the bottom ends incident to that descendant set.
The root's outgoing pair is part of the remaining top boundary, so its
incoming energy is bounded by this original bottom-boundary energy.

ALL bottom ends incident to descendants are retained, including ends at
unary branches; there is no restriction to childless atoms. Isolated empty
edges remain in the incidence but have no incident port and do not enter
this boundary. No tree, unique-parent, full molecule, kind, dimension
positivity, measure, source law, or global energy identity is assumed.

The immediate relative-speed consequence uses the explicit safe constant
2 + 4*energy. No claim is made that the displayed intermediate constant 2
in(9.87) follows from the elementary norm inequality alone. Such a finite
constant can be retained in the later exponential estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDescendantEnergyTelescoping

open Classical
open scoped BigOperators

noncomputable section

/-- Literal local energy conservation bounds the root's incoming pair by
all original bottom ends incident to its descendants. The second conclusion
keeps an explicit harmless constant for the subsequent product estimate. -/
theorem incoming_energy_and_relative_speed_le_bottom_boundary
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (root : M.Atom) :
    let boundary := M.bottomEndEdges.filter fun edge =>
      ∃ atom ∈ M.descendantsOf root, M.EdgeAtAtomOnSide atom .bottom edge
    let bottomEnergy := ∑ edge ∈ boundary, ‖velocity edge‖ ^ 2
    ‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 ≤ bottomEnergy ∧
      (1 + ‖velocity ((presentations root).bottomEdgeAtSlot 0) -
        velocity ((presentations root).bottomEdgeAtSlot 1)‖) ^ 2 ≤
          2 + 4 * bottomEnergy := by
  let descendants := M.descendantsOf root
  let incoming := M.definition73IncomingEdgeSupport presentations
  let outgoing := M.definition73OutgoingEdgeSupport presentations
  let inputs := descendants.biUnion incoming
  let outputs := descendants.biUnion outgoing
  let boundary := M.bottomEndEdges.filter fun edge =>
    ∃ atom ∈ descendants, M.EdgeAtAtomOnSide atom .bottom edge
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
  have incomingDisjoint : Set.PairwiseDisjoint (↑descendants) incoming := by
    intro first _ second _ different
    exact M.disjoint_definition73IncomingEdgeSupport_of_ne hpath presentations different
  have outgoingDisjoint : Set.PairwiseDisjoint (↑descendants) outgoing := by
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
  have bottomBoundary : inputs \ outputs = boundary := by
    ext edge
    constructor
    · intro member
      obtain ⟨inInputs, notOutputs⟩ := Finset.mem_sdiff.mp member
      obtain ⟨parent, parentMember, incomingMember⟩ := Finset.mem_biUnion.mp inInputs
      have bottomAt : M.EdgeAtAtomOnSide parent .bottom edge :=
        (M.mem_definition73IncomingEdgeSupport_iff presentations parent edge).mp incomingMember
      have bottomEnd : M.IsBottomEnd edge := by
        rcases hpath.isBottomEnd_or_exists_top_incidence edge with bottom | ⟨child, topAt⟩
        · exact bottom
        · have parentVia : M.ParentVia edge parent child :=
            ⟨hpath.definition73EdgeForm_eq_bond_of_bottom_top bottomAt topAt, bottomAt, topAt⟩
          have childMember : child ∈ descendants :=
            (M.mem_descendantsOf root child).mpr
              (RawIncidence.IsDescendant.trans M (M.isDescendant_of_parent ⟨edge, parentVia⟩)
                ((M.mem_descendantsOf root parent).mp parentMember))
          exact False.elim (notOutputs (Finset.mem_biUnion.mpr
            ⟨child, childMember,
              (M.mem_definition73OutgoingEdgeSupport_iff presentations child edge).mpr topAt⟩))
      exact Finset.mem_filter.mpr ⟨bottomEnd, parent, parentMember, bottomAt⟩
    · intro member
      obtain ⟨bottomEnd, parent, parentMember, bottomAt⟩ := Finset.mem_filter.mp member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨parent, parentMember,
          (M.mem_definition73IncomingEdgeSupport_iff presentations parent edge).mpr bottomAt⟩, ?_⟩
      intro inOutputs
      obtain ⟨child, _, outgoingMember⟩ := Finset.mem_biUnion.mp inOutputs
      have topAt : M.EdgeAtAtomOnSide child .top edge :=
        (M.mem_definition73OutgoingEdgeSupport_iff presentations child edge).mp outgoingMember
      have nonempty : M.edgeForm edge ≠ .emptyEnd := by
        intro empty
        exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty child .top topAt
      exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd bottomEnd nonempty child topAt
  have rootBoundary : outgoing root ⊆ outputs \ inputs := by
    intro edge member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨root, M.self_mem_descendantsOf root, member⟩, ?_⟩
    intro inInputs
    obtain ⟨parent, parentMember, incomingMember⟩ := Finset.mem_biUnion.mp inInputs
    have rootBelow : M.Precedes root parent :=
      M.precedes_of_mem_definition73Incoming_outgoing hpath presentations incomingMember member
    rcases (M.isDescendant_iff_eq_or_precedes parent root).mp
        ((M.mem_descendantsOf root parent).mp parentMember) with equal | parentBelow
    · subst parent
      exact hacyclic.precedes_irrefl root rootBelow
    · exact hacyclic.precedes_asymm rootBelow parentBelow
  have incomingBound :
      ‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 ≤
        ∑ edge ∈ boundary, energy edge := by
    calc
      _ = ∑ edge ∈ outgoing root, energy edge := (localEnergy root).trans (outgoingSum root).symm
      _ ≤ ∑ edge ∈ outputs \ inputs, energy edge :=
        Finset.sum_le_sum_of_subset_of_nonneg rootBoundary (fun edge _ _ => sq_nonneg _)
      _ = ∑ edge ∈ boundary, energy edge := by rw [← cancelEnergy, bottomBoundary]
  have relativeBound :
      (1 + ‖velocity ((presentations root).bottomEdgeAtSlot 0) -
        velocity ((presentations root).bottomEdgeAtSlot 1)‖) ^ 2 ≤
          2 + 4 * (∑ edge ∈ boundary, energy edge) := by
    have normSquare := (sq_le_sq₀
      (norm_nonneg (velocity ((presentations root).bottomEdgeAtSlot 0) -
        velocity ((presentations root).bottomEdgeAtSlot 1)))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (norm_sub_le (velocity ((presentations root).bottomEdgeAtSlot 0))
          (velocity ((presentations root).bottomEdgeAtSlot 1)))
    nlinarith [sq_nonneg
      (‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ -
        ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖),
      sq_nonneg (‖velocity ((presentations root).bottomEdgeAtSlot 0) -
        velocity ((presentations root).bottomEdgeAtSlot 1)‖ - 1)]
  exact ⟨incomingBound, relativeBound⟩

end

end Boltzmann.Molecule.ActualDescendantEnergyTelescoping
