module

public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Original regular edge phases are constant on maximal ov-segments

Locked source: arXiv:2408.07818v3, Definition 3.1(2),(4) and equation
(7.4), printed pages 25--26 and 64. An original O-atom's vector equations
identify each outgoing phase with the incoming phase on its actual serial
branch. Pointwise bottom-port exhaustivity and serial-line uniqueness
identify arbitrary incident edge identities with those presentation ports.

The existing maximal-ov-segment relation is literally the reflexive and
transitive closure of unoriented O-serial adjacency. Induction over that
relation therefore proves equality of the original all-edge phases,
including reflexive singleton segments and empty ends. No quotient carrier
or chosen representative replaces any edge in the statements or proof.

Only the original line-path certificate, presentation family and complete
regular state are used. The dimension, real diameter and all real atom
times remain arbitrary. There is no time-order, time-injectivity,
nonnegative-time, C-only, supplied phase-alignment or actual-reduction
premise. This does not construct a trajectory piece, identify a maximal
piece carrier, or assert a physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem serialAt_of_regularOv_presentation_pair
    {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

/-- The actual ordered phase tuple is unchanged across an original
O-serial transition, with its edge identities derived from literal ports. -/
theorem definition73EdgePhase_eq_of_regular_oSerialNext
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {lower upper : M.Edge} (next : M.OSerialNext lower upper) :
    state.1 lower = state.1 upper := by
  rcases next with ⟨atom, hO, serial⟩
  let presentation := presentations atom
  have output : presentation.outgoingPhasePair state.1 =
      presentation.incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using (hregular atom).2.2
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atom_eq, side_eq, edge_eq⟩
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atom_eq, side_eq⟩
  rcases presentation.bottom_exhaustive port member with first | second
  · have lower_eq : lower = M.portEdge presentation.bottomFirst := by
      rw [← edge_eq, first]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_regularOv_presentation_pair presentation.first_serial)
    rw [edges_eq.1, edges_eq.2]
    exact congrArg Prod.fst output.symm
  · have lower_eq : lower = M.portEdge presentation.bottomSecond := by
      rw [← edge_eq, second]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_regularOv_presentation_pair presentation.second_serial)
    rw [edges_eq.1, edges_eq.2]
    exact congrArg Prod.snd output.symm

/-- Every pair of original edges in one maximal ov-segment has exactly
the same original phase, by the genuine finite O-serial connection relation. -/
theorem definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {first second : M.Edge} (same : M.SameMaximalOvSegment first second) :
    state.1 first = state.1 second := by
  induction same with
  | refl => rfl
  | tail _ step ih =>
      apply ih.trans
      rcases step with forward | backward
      · exact hpath.definition73EdgePhase_eq_of_regular_oSerialNext
          presentations epsilon state hregular forward
      · exact (hpath.definition73EdgePhase_eq_of_regular_oSerialNext
          presentations epsilon state hregular backward).symm

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
