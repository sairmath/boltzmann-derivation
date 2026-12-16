module

public import Boltzmann.Estimates.ActualLayerEnergyFrontier
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# Every original edge is bounded by the original bottom energy

Locked arXiv:2408.07818v3, printed page 87, Section 9.2 property (3).
An original bottom edge is one summand of the bottom energy. Any other
edge is an outgoing edge of the causal prefix ending at one of its top
incidences. It cannot also enter that prefix, because its bottom incident
atom would have strictly later schedule rank. The existing downward
frontier estimate therefore gives coefficient one, without a layer gap.

The original edge and bottom-end carriers are unchanged. Isolated empty
edges are included in the bottom case; neither nonempty atoms nor a
no-empty-edge hypothesis is required. Regular contact supplies the local
energy equalities, and the own-source corollary uses only the existing
scheduled regular joint measure's conservation theorem.

This does not construct the localized physical input or its tail estimate,
choose a logarithmic cutoff exponent, or classify P9.7 final components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalEdgeEnergy

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

/-- Every literal original edge has squared speed at most the sum of
squared speeds over ALL original bottom ends, with coefficient one. -/
theorem original_edge_energy_le_bottom
    {d : ℕ} (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (edge : M.Edge) :
    ‖velocity edge‖ ^ 2 ≤ ∑ bottom ∈ M.bottomEndEdges, ‖velocity bottom‖ ^ 2 := by
  rcases hpath.isBottomEnd_or_exists_top_incidence edge with bottom | ⟨child, topAt⟩
  · exact Finset.single_le_sum (fun other _ => sq_nonneg ‖velocity other‖) bottom
  · let selected : Finset M.Atom := Finset.univ.filter fun atom =>
      schedule.indexOf atom ≤ schedule.indexOf child
    have downward : ∀ {parent descendant : M.Atom}, parent ∈ selected →
        M.Parent parent descendant → descendant ∈ selected := by
      intro parent descendant member relation
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (schedule.indexOf_lt_of_parent relation).le.trans (Finset.mem_filter.mp member).2⟩
    have frontier : edge ∈
        (selected.biUnion (M.definition73OutgoingEdgeSupport presentations)) \
          (selected.biUnion (M.definition73IncomingEdgeSupport presentations)) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨child, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          (M.mem_definition73OutgoingEdgeSupport_iff presentations child edge).mpr topAt⟩, ?_⟩
      intro alsoIncoming
      obtain ⟨parent, parentMember, incoming⟩ := Finset.mem_biUnion.mp alsoIncoming
      have bottomAt : M.EdgeAtAtomOnSide parent .bottom edge :=
        (M.mem_definition73IncomingEdgeSupport_iff presentations parent edge).mp incoming
      have via : M.ParentVia edge parent child :=
        ⟨hpath.definition73EdgeForm_eq_bond_of_bottom_top bottomAt topAt, bottomAt, topAt⟩
      exact (not_lt_of_ge (Finset.mem_filter.mp parentMember).2)
        (schedule.indexOf_lt_of_parentVia via)
    exact (Finset.single_le_sum (fun other _ => sq_nonneg ‖velocity other‖) frontier).trans
      (ActualLayerEnergyFrontier.downward_closed_frontier_energy_le_bottom
        M hpath presentations velocity localEnergy selected downward)

/-- On the SAME original regular-contact state, a nonnegative cap on the
total bottom energy bounds every original edge velocity. -/
theorem original_edge_velocity_le_of_regularContact
    {d : ℕ} (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (L : ℝ) (nonnegative : 0 ≤ L)
    (bottomBound : (∑ bottom ∈ M.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) ≤ L ^ 2) :
    ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ L := by
  intro edge
  have localEnergy := fun atom : M.Atom =>
    ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (regular atom)
  have squared := original_edge_energy_le_bottom M schedule hpath presentations
    (fun original => (state.1 original).2) localEnergy edge
  exact (sq_le_sq₀ (norm_nonneg _) nonnegative).mp (squared.trans bottomBound)

/-- The actual original scheduled joint source supplies the same edge
energy bound almost everywhere, without an ambient-AE or mass premise. -/
theorem ae_scheduledRegularJointMeasure_original_edge_energy_le_bottom
    {d : ℕ} (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ edge : M.Edge,
        ‖(state.1 edge).2‖ ^ 2 ≤ ∑ bottom ∈ M.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2 := by
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with state localEnergy
  exact fun edge => original_edge_energy_le_bottom M schedule hpath presentations
    (fun original => (state.1 original).2) localEnergy edge

end

end Boltzmann.Molecule.ActualOriginalEdgeEnergy
