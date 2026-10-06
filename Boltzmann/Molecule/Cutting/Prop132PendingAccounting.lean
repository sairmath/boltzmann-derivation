module

public import Boltzmann.Molecule.Cutting.Prop132PendingTwoConnections

/-!
# Exact actual completion accounting for original M2 edges

Pending edges decrease along the actual Run and each is completed once.
Original P2 edges are all pending at loop entry, and no edge is pending
when no original crossing label remains intact. Cleanup steps with no
label loss also have no completed edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every original P2 edge has an intact endpoint at entry, by its actual
outside-edge definition relative to the currently broken label family. -/
theorem p132_outside_two_pending_at_entry (source : M.proposition1217UD) (S : Finset M.Atom) :
    let broken := M.proposition132CrossingLabels source \ M.proposition132IntactLabels source S
    let outside := M.proposition132LowerTwoConnections source \
      (M.proposition132InternalTwoConnections source broken ∪ M.proposition132BoundaryTwoConnections source broken)
    M.proposition132PendingTwoConnections source outside S = outside := by
  classical
  intro broken outside
  apply Finset.filter_eq_self.mpr
  intro n member
  obtain ⟨selected, notAll, _⟩ := (p132_outside_twoConnections_iff source broken n).mp member
  have witness : ∃ label ∈ M.proposition1218StageThreeUpperCrossingSegments source {n}, label ∉ broken := by
    by_contra absent
    apply notAll
    intro label atAtom
    by_contra outsideLabel
    exact absent ⟨label, atAtom, outsideLabel⟩
  obtain ⟨label, atAtom, notBroken⟩ := witness
  have original := p132_lower_two_label_mem_crossing selected atAtom
  have intact : label ∈ M.proposition132IntactLabels source S := by
    by_contra absent
    exact notBroken (Finset.mem_sdiff.mpr ⟨original, absent⟩)
  exact ⟨label, Finset.mem_inter.mpr ⟨atAtom, intact⟩⟩

/-- No original edge remains pending once the original intact-label
family is empty. -/
theorem p132_pending_two_empty_of_intact_empty (source : M.proposition1217UD)
    (edges : Finset M.Atom) {S : Finset M.Atom} (empty : M.proposition132IntactLabels source S = ∅) :
    M.proposition132PendingTwoConnections source edges S = ∅ := by
  simp [proposition132PendingTwoConnections, empty]

/-- A literal cleanup step with zero original label loss cannot complete
any of the fixed original edge identities. -/
theorem p132_pending_loss_empty_of_label_loss_empty (source : M.proposition1217UD)
    (edges : Finset M.Atom) {S B : Finset M.Atom}
    (empty : M.proposition132BrokenAtCut source S B = ∅) :
    M.proposition132PendingTwoConnections source edges S \
      M.proposition132PendingTwoConnections source edges (S \ B) = ∅ := by
  classical
  have beforeAfter : M.proposition132IntactLabels source S ⊆ M.proposition132IntactLabels source (S \ B) :=
    Finset.sdiff_eq_empty_iff_subset.mp empty
  have equal := Finset.Subset.antisymm (p132_intact_labels_mono source Finset.sdiff_subset) beforeAfter
  simp only [proposition132PendingTwoConnections, equal, Finset.sdiff_self]

private theorem chain_accounting (source : M.proposition1217UD) (edges : Finset M.Atom)
    {steps : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S) :
    (steps.map (fun sa => (M.proposition132PendingTwoConnections source edges sa.1 \
      M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card)).sum +
      (M.proposition132PendingTwoConnections source edges (M.proposition1217Remaining S steps)).card =
        (M.proposition132PendingTwoConnections source edges S).card := by
  induction steps generalizing S with
  | nil => simp [proposition1217Remaining]
  | cons sa rest ih =>
      have state : sa.1 = S := head sa (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have restCount := ih tail link
      have firstCount := Finset.card_sdiff_add_card_eq_card
        (p132_pending_two_mono source edges (Finset.sdiff_subset : sa.1 \ sa.2 ⊆ sa.1))
      rw [← state]
      change (M.proposition132PendingTwoConnections source edges sa.1 \
        M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card +
        (rest.map (fun sa => (M.proposition132PendingTwoConnections source edges sa.1 \
          M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card)).sum +
        (M.proposition132PendingTwoConnections source edges (M.proposition1217Remaining (sa.1 \ sa.2) rest)).card = _
      omega

/-- The same Run completes each initially pending original edge once;
its actual step losses plus terminal pending edges equal the entry set. -/
theorem p132_run_pending_two_accounting (source : M.proposition1217UD)
    (edges : Finset M.Atom) (R : M.proposition1217Run) :
    (R.steps.map (fun sa => (M.proposition132PendingTwoConnections source edges sa.1 \
      M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card)).sum +
      (M.proposition132PendingTwoConnections source edges R.remaining).card =
        (M.proposition132PendingTwoConnections source edges R.start).card :=
  chain_accounting source edges R.chain R.head

end Boltzmann.Molecule.RawIncidence
