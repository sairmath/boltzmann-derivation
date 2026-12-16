module

public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB

/-!
# Actual MAINUD lower-carrier provenance for the (9.78) 33B analysis

The existing Stage 4 output supplies zero weak degeneracies on the SAME
lower carrier. Keep that provenance when dispatching a 33B component: it
gives every original incident-edge velocity gap, not merely the existential
pair retained by the Definition 9.4 goodness label. The resulting complete
gap data are the hypotheses of the already proved original P9.3(2) backend.

This theorem consumes the combinatorial zero-count output; it does not
produce the count, alter goodness, assert a native source identity, or claim
the full (9.78) bound. Terminal restriction/readback remains necessary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ThirtyThreeBAnalysisDispatch

open Classical Boltzmann.Molecule
open RawIncidence

/-- The actual retained lower-carrier condition is stronger than the
existential goodness label: ALL original incident velocities are separated,
and the two clocks are separated. The carrier and splitting data are
unchanged, so an eventual terminal readback must use these SAME variables. -/
theorem lower_thirtyThreeB_all_incident_gaps
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {d : ℕ} (D : M.SplittingData d) {L S A : Finset M.Atom}
    (noWeak : M.definition1216WeakDegeneracyCount D L = 0)
    (inside : A ⊆ L) (shape : M.PieceIsThirtyThreeB S A) :
    (∀ atom ∈ A, M.atomKind atom = .C) ∧
      (∀ atom ∈ A, ∀ edge edge' : M.Edge, edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        D.epsUpsilon < dist (D.v edge) (D.v edge')) ∧
      ∃ first second : M.Atom, first ≠ second ∧ A = {first, second} ∧
        D.epsUpsilon < |D.t first - D.t second| := by
  classical
  have kinds : ∀ atom ∈ A, M.atomKind atom = .C :=
    p1218_thirtyThreeB_atoms_C path acyclic regular noTwo shape
  have noAtom : ∀ atom ∈ L, ¬ M.definition1216WeaklyDegenerateAtom D atom := by
    intro atom member weak
    have present := definition1216_mem_weaklyDegenerateAtoms.mpr ⟨member, weak⟩
    have positive := Finset.card_pos.mpr ⟨atom, present⟩
    unfold definition1216WeakDegeneracyCount at noWeak
    omega
  have velocityGaps : ∀ atom ∈ A, ∀ edge edge' : M.Edge, edge ≠ edge' →
      (∃ side, M.EdgeAtAtomOnSide atom side edge) →
      (∃ side, M.EdgeAtAtomOnSide atom side edge') →
      D.epsUpsilon < dist (D.v edge) (D.v edge') := by
    intro atom member edge edge' different incident incident'
    apply lt_of_not_ge
    intro near
    exact noAtom atom (inside member)
      ⟨edge, edge', kinds atom member,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide incident.choose_spec,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide incident'.choose_spec, different, near⟩
  have noPair : ∀ first ∈ L, ∀ second ∈ L,
      ¬ M.definition1216WeaklyDegeneratePair D first second := by
    intro first firstIn second secondIn weak
    have present : ({first, second} : Finset M.Atom) ∈
        M.definition1216WeaklyDegeneratePairs D L :=
      definition1216_mem_weaklyDegeneratePairs.mpr
        ⟨⟨by
            intro atom member
            rcases Finset.mem_insert.mp member with rfl | member
            · exact firstIn
            · exact Finset.mem_singleton.mp member ▸ secondIn,
          by simp [weak.1]⟩,
          first, by simp, second, by simp, weak⟩
    have positive := Finset.card_pos.mpr ⟨{first, second}, present⟩
    unfold definition1216WeakDegeneracyCount at noWeak
    omega
  obtain ⟨first, second, different, carrier, bond, _, _⟩ := shape.1
  have firstIn : first ∈ A := by rw [carrier]; simp
  have secondIn : second ∈ A := by rw [carrier]; simp
  have adjacent : M.OvAdjacent first second := by
    obtain ⟨port, _, owner, _, _, _, sees, _⟩ := bond
    cases side : M.portSide port with
    | bottom => exact Or.inl (by
        simpa only [owner] using M.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using M.ovParent_of_seesAtom_top side sees)
  have timeGap : D.epsUpsilon < |D.t first - D.t second| := by
    apply lt_of_not_ge
    intro near
    exact noPair first (inside firstIn) second (inside secondIn)
      ⟨different, adjacent, kinds first firstIn, kinds second secondIn, near⟩
  exact ⟨kinds, velocityGaps, first, second, different, carrier, timeGap⟩

end Boltzmann.Estimates.Section92ThirtyThreeBAnalysisDispatch
