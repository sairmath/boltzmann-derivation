module

public import Boltzmann.Molecule.ActualDescendantEnergyTelescoping
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Original C-cluster energy at an actual collision

Locked arXiv:2408.07818v3, Definition3.11, printed29, and Proposition9.8,
printed93--94, equation(9.100). The cluster is the EXISTING edge-owned
all-O-deleted cluster of one original incoming edge of the selected C-atom.
All original bottom ends with this owner are retained in the energy sum.
Thus, when the incidence is the actual single-layer cut, these are its
original layer bottom ends, not new ends created by feedback deletion.

Masking the SAME original velocity map to this cluster preserves local
energy: all four edges at a C-atom have one cluster owner; at an O-atom,
each serial branch has one owner and its velocity is copied. Applying the
existing descendant telescope to this masked map gives the incoming-pair
bound. The actual distinct incident bonds form a subset of the two input
and two output supports, whose energies sum to twice the input energy.

Only the paper's local energy and O-serial copying hypotheses are used.
There is no momentum, regular-contact, prescribed-dynamics, source-AE,
tree, one-parent, feedback-selection, cluster-size, or target-bound premise.
No molecule deletion is constructed, and no 4/3-power summation or full
Proposition9.8 conclusion is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualClusterEnergyFrontier

open Classical
open scoped BigOperators

noncomputable section

private theorem cluster_mask_local_energy
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oSerial : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    (cluster : M.DeletedCluster) :
    let masked : M.Edge → Velocity d := fun edge =>
      if M.deletedClusterOfEdge edge = cluster then velocity edge else 0
    ∀ atom : M.Atom,
      ‖masked ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖masked ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖masked ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖masked ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
  let masked : M.Edge → Velocity d := fun edge =>
    if M.deletedClusterOfEdge edge = cluster then velocity edge else 0
  change ∀ atom : M.Atom,
    ‖masked ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖masked ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
      ‖masked ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖masked ((presentations atom).topEdgeAtSlot 1)‖ ^ 2
  intro atom
  cases kind : M.atomKind atom with
  | C =>
      have bottomOwner := M.deletedClusterOfEdge_eq_of_cAtom kind
        ((presentations atom).bottomEdgeAtSlot_incidence 1)
        ((presentations atom).bottomEdgeAtSlot_incidence 0)
      have firstOwner := M.deletedClusterOfEdge_eq_of_cAtom kind
        ((presentations atom).topEdgeAtSlot_incidence 0)
        ((presentations atom).bottomEdgeAtSlot_incidence 0)
      have secondOwner := M.deletedClusterOfEdge_eq_of_cAtom kind
        ((presentations atom).topEdgeAtSlot_incidence 1)
        ((presentations atom).bottomEdgeAtSlot_incidence 0)
      by_cases inside : M.deletedClusterOfEdge
          ((presentations atom).bottomEdgeAtSlot 0) = cluster
      · simpa only [masked, bottomOwner, firstOwner, secondOwner, inside, ite_true]
          using localEnergy atom
      · simp only [masked, bottomOwner, firstOwner, secondOwner, inside, ite_false,
          norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  | O =>
      have owner (slot : Fin 2) :
          M.deletedClusterOfEdge ((presentations atom).bottomEdgeAtSlot slot) =
            M.deletedClusterOfEdge ((presentations atom).topEdgeAtSlot slot) := by
        apply M.deletedClusterOfEdge_eq_of_lineOfEdge_eq hpath
        fin_cases slot
        · exact (presentations atom).first_serial.2.2
        · exact (presentations atom).second_serial.2.2
      have copy (slot : Fin 2) :
          masked ((presentations atom).bottomEdgeAtSlot slot) =
            masked ((presentations atom).topEdgeAtSlot slot) := by
        simp only [masked, owner slot, oSerial atom kind slot]
      rw [copy 0, copy 1]

/-- Equation(9.100) on the SAME original edges: the incoming pair at a
C-atom is bounded by its exact cluster's original bottom-end energy, and
the sum on its actual incident bonds is bounded by twice that energy. -/
theorem incoming_and_incident_bond_energy_le_cluster_bottom
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oSerial : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    (root : M.Atom) (hC : M.atomKind root = .C) :
    let cluster := M.deletedClusterOfEdge ((presentations root).bottomEdgeAtSlot 0)
    let clusterBottom := M.bottomEndEdges.filter fun edge =>
      M.deletedClusterOfEdge edge = cluster
    (‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 ≤
      ∑ edge ∈ clusterBottom, ‖velocity edge‖ ^ 2) ∧
    (∑ edge ∈ M.bondEdges.filter (fun edge =>
        ∃ side : Side, M.EdgeAtAtomOnSide root side edge), ‖velocity edge‖ ^ 2) ≤
      2 * ∑ edge ∈ clusterBottom, ‖velocity edge‖ ^ 2 := by
  let cluster := M.deletedClusterOfEdge ((presentations root).bottomEdgeAtSlot 0)
  let clusterBottom := M.bottomEndEdges.filter fun edge =>
    M.deletedClusterOfEdge edge = cluster
  let masked : M.Edge → Velocity d := fun edge =>
    if M.deletedClusterOfEdge edge = cluster then velocity edge else 0
  have maskEnergy := cluster_mask_local_energy M hpath presentations velocity
    localEnergy oSerial cluster
  have rootFirst : masked ((presentations root).bottomEdgeAtSlot 0) =
      velocity ((presentations root).bottomEdgeAtSlot 0) := by
    exact ite_eq_left rfl
  have rootSecond : masked ((presentations root).bottomEdgeAtSlot 1) =
      velocity ((presentations root).bottomEdgeAtSlot 1) := by
    apply ite_eq_left
    exact M.deletedClusterOfEdge_eq_of_cAtom hC
      ((presentations root).bottomEdgeAtSlot_incidence 1)
      ((presentations root).bottomEdgeAtSlot_incidence 0)
  have maskedSum : (∑ edge ∈ M.bottomEndEdges, ‖masked edge‖ ^ 2) =
      ∑ edge ∈ clusterBottom, ‖velocity edge‖ ^ 2 := by
    simp only [clusterBottom, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro edge _
    by_cases inside : M.deletedClusterOfEdge edge = cluster
    · simp only [masked, inside, ite_true]
    · simp only [masked, inside, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have incomingBound :
      ‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 ≤
        ∑ edge ∈ clusterBottom, ‖velocity edge‖ ^ 2 := by
    have bound :
        ‖masked ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖masked ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 ≤
          ∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
            ∃ atom ∈ M.descendantsOf root, M.EdgeAtAtomOnSide atom .bottom edge),
            ‖masked edge‖ ^ 2 :=
      (ActualDescendantEnergyTelescoping.incoming_energy_and_relative_speed_le_bottom_boundary
        M hpath acyclic presentations masked maskEnergy root).1
    rw [rootFirst, rootSecond] at bound
    have enlarged :
        (∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
          ∃ atom ∈ M.descendantsOf root, M.EdgeAtAtomOnSide atom .bottom edge),
          ‖masked edge‖ ^ 2) ≤ ∑ edge ∈ M.bottomEndEdges, ‖masked edge‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun edge _ _ => sq_nonneg ‖masked edge‖)
    exact bound.trans (enlarged.trans_eq maskedSum)
  refine ⟨incomingBound, ?_⟩
  let incoming := M.definition73IncomingEdgeSupport presentations root
  let outgoing := M.definition73OutgoingEdgeSupport presentations root
  have disjoint : Disjoint incoming outgoing := by
    apply Finset.disjoint_left.mpr
    intro edge bottom top
    exact acyclic.precedes_irrefl root
      (M.precedes_of_mem_definition73Incoming_outgoing hpath presentations bottom top)
  have incidentSubset :
      M.bondEdges.filter (fun edge => ∃ side : Side,
        M.EdgeAtAtomOnSide root side edge) ⊆ incoming ∪ outgoing := by
    intro edge member
    obtain ⟨side, incidence⟩ := (Finset.mem_filter.mp member).2
    cases side with
    | bottom => exact Finset.mem_union.mpr (Or.inl
        ((M.mem_definition73IncomingEdgeSupport_iff presentations root edge).mpr incidence))
    | top => exact Finset.mem_union.mpr (Or.inr
        ((M.mem_definition73OutgoingEdgeSupport_iff presentations root edge).mpr incidence))
  have incomingSum : (∑ edge ∈ incoming, ‖velocity edge‖ ^ 2) =
      ‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2 := by
    change (∑ edge ∈ {(presentations root).bottomEdgeAtSlot 0,
      (presentations root).bottomEdgeAtSlot 1}, ‖velocity edge‖ ^ 2) = _
    exact Finset.sum_pair (((presentations root).bottomEdgeAtSlot_injective hpath).ne
      (by decide : (0 : Fin 2) ≠ 1))
  have outgoingSum : (∑ edge ∈ outgoing, ‖velocity edge‖ ^ 2) =
      ‖velocity ((presentations root).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations root).topEdgeAtSlot 1)‖ ^ 2 := by
    change (∑ edge ∈ {(presentations root).topEdgeAtSlot 0,
      (presentations root).topEdgeAtSlot 1}, ‖velocity edge‖ ^ 2) = _
    exact Finset.sum_pair (((presentations root).topEdgeAtSlot_injective hpath).ne
      (by decide : (0 : Fin 2) ≠ 1))
  calc
    _ ≤ ∑ edge ∈ incoming ∪ outgoing, ‖velocity edge‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg incidentSubset
        (fun edge _ _ => sq_nonneg ‖velocity edge‖)
    _ = 2 * (‖velocity ((presentations root).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations root).bottomEdgeAtSlot 1)‖ ^ 2) := by
      rw [Finset.sum_union disjoint, incomingSum, outgoingSum, ← localEnergy root]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left incomingBound (by norm_num)

end

end Boltzmann.Molecule.ActualClusterEnergyFrontier
