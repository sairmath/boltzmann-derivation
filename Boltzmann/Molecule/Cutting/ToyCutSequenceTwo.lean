module

public import Boltzmann.Molecule.Cutting.ToyCutIncidence
public import Boltzmann.Molecule.Cutting.ToyCutRawForms

/-!
# Two successive actual C-cuts

Both operations act on the actual previous output, including its edge copies
and its new serial-component lines. Original atoms and ports are literal.
The resulting edge kernel records the original edge and both cut sides.
For disjoint emitted atom sets, previous output forms remain unchanged,
the next free output has the original current-state piece form, and the
residual has the original fixed-state form. No recorder model or supplied
form-equality certificate replaces either actual cutting operation.

These statements concern two cuts on the whole previous output. They do
not identify the free/fixed allocation of zero-port empty edges with an
operation performed only on the residual component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Two actual cut-edge copies agree exactly when their original edge and
both original cut-side readings agree. The new line names play no role. -/
theorem toyCutIncidence_twice_portEdge_eq_iff (M : RawIncidence)
    (A B : Finset M.Atom) (p q : M.Port) :
    ((M.toyCutIncidence A).toyCutIncidence B).portEdge p =
        ((M.toyCutIncidence A).toyCutIncidence B).portEdge q ↔
      M.portEdge p = M.portEdge q ∧
        M.toyCutPortSide A p = M.toyCutPortSide A q ∧
        M.toyCutPortSide B p = M.toyCutPortSide B q := by
  rw [(M.toyCutIncidence A).toyCutRaw_portEdge_eq_iff B p q,
    M.toyCutRaw_portEdge_eq_iff A p q]
  exact and_assoc

/-- Composing the two actual edge decoders returns the same original port
edge. This is an identity statement about the real nested copy carrier. -/
theorem toyCutIncidence_twice_portEdge_original (M : RawIncidence)
    (A B : Finset M.Atom) (p : M.Port) :
    (M.toyCutEdgeEquiv A
      (((M.toyCutIncidence A).toyCutEdgeEquiv B
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p)).1.1)).1.1 =
      M.portEdge p := by
  rw [(M.toyCutIncidence A).toyCutRaw_portEdge_original B p,
    M.toyCutRaw_portEdge_original A p]

private theorem cut_port_form (M : RawIncidence) (A : Finset M.Atom) (p : M.Port) :
    (M.toyCutIncidence A).edgeForm ((M.toyCutIncidence A).portEdge p) =
      if M.ToyCutCrosses A (M.portEdge p) then
        .nonemptyEnd (if M.toyCutPortSide A p then .free else .fixed)
      else M.edgeForm (M.portEdge p) := by
  rw [M.toyCutRaw_edgeForm, M.toyCutRaw_portEdge_decode]
  rfl

private theorem crosses_second_iff_of_not_first (M : RawIncidence)
    (A B : Finset M.Atom) (p : M.Port)
    (notFirst : ¬ M.ToyCutCrosses A (M.portEdge p)) :
    (M.toyCutIncidence A).ToyCutCrosses B ((M.toyCutIncidence A).portEdge p) ↔
      M.ToyCutCrosses B (M.portEdge p) := by
  have fiber (q : M.Port) :
      (M.toyCutIncidence A).portEdge q = (M.toyCutIncidence A).portEdge p ↔
        M.portEdge q = M.portEdge p := by
    rw [M.toyCutRaw_portEdge_eq_iff]
    exact ⟨And.left, fun eq => ⟨eq, M.toyCutPortSide_eq_of_not_crosses A notFirst eq rfl⟩⟩
  simp only [ToyCutCrosses, fiber]

private theorem second_not_crosses_of_first (M : RawIncidence)
    (A B : Finset M.Atom) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (p : M.Port) (first : M.ToyCutCrosses A (M.portEdge p)) :
    ¬ (M.toyCutIncidence A).ToyCutCrosses B ((M.toyCutIncidence A).portEdge p) := by
  intro second
  have bond := (M.toyCutIncidence A).toyCutCrosses_form_bond B
    (M.toyCutIncidence_linePathWellFormed A hpath hacyclic) second
  have notFirst := ((M.toyCutRaw_bond_iff A ((M.toyCutIncidence A).portEdge p)).mp bond).1
  rw [M.toyCutRaw_portEdge_original] at notFirst
  exact notFirst first

private theorem second_form_eq_single_of_not_first (M : RawIncidence)
    (A B : Finset M.Atom) (p : M.Port)
    (notFirst : ¬ M.ToyCutCrosses A (M.portEdge p)) :
    ((M.toyCutIncidence A).toyCutIncidence B).edgeForm
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p) =
      (M.toyCutIncidence B).edgeForm ((M.toyCutIncidence B).portEdge p) := by
  rw [cut_port_form, crosses_second_iff_of_not_first M A B p notFirst,
    cut_port_form, ite_eq_right notFirst, cut_port_form]
  rfl

private theorem intact_compl_of_not_first (M : RawIncidence) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p : M.Port} (outside : M.portAtom p ∉ A)
    (notFirst : ¬ M.ToyCutCrosses A (M.portEdge p)) :
    M.SegmentIntact Aᶜ (M.portEdge p) := by
  by_contra notIntact
  apply notFirst
  exact (M.toyCutCrosses_compl A _).mp
    ((M.toyCutCrosses_iff_not_intact_of_mem hC (Finset.mem_compl.mpr outside)).mpr notIntact)

private theorem not_intact_compl_of_first (M : RawIncidence) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p : M.Port} (outside : M.portAtom p ∉ A)
    (first : M.ToyCutCrosses A (M.portEdge p)) :
    ¬ M.SegmentIntact Aᶜ (M.portEdge p) :=
  (M.toyCutCrosses_iff_not_intact_of_mem hC (Finset.mem_compl.mpr outside)).mp
    ((M.toyCutCrosses_compl A _).mpr first)

/-- Previously emitted ports keep their exact first-output form when the
next atom set is disjoint. Both sides refer to the actual complete cuts. -/
theorem toyCutIncidence_twice_previous_portForm (M : RawIncidence)
    (A B : Finset M.Atom) (disjoint : Disjoint A B)
    (p : M.Port) (previous : M.portAtom p ∈ A) :
    ((M.toyCutIncidence A).toyCutIncidence B).edgeForm
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p) =
      (M.toyCutIncidence A).edgeForm ((M.toyCutIncidence A).portEdge p) := by
  have notCross : ¬ (M.toyCutIncidence A).ToyCutCrosses B
      ((M.toyCutIncidence A).portEdge p) := by
    rintro ⟨⟨q, eq, member⟩, _⟩
    have side := ((M.toyCutRaw_portEdge_eq_iff A q p).mp eq).2
    have previousQ := (M.toyCutPortSide_eq_true A q).mp
      (side.trans ((M.toyCutPortSide_eq_true A p).mpr previous))
    exact Finset.disjoint_left.mp disjoint previousQ member
  rw [cut_port_form, ite_eq_right notCross]

/-- The second free output has the original piece form at the true
residual state after the first emission, including preexisting fixed ends. -/
theorem toyCutIncidence_twice_next_portForm (M : RawIncidence)
    (A B : Finset M.Atom) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (disjoint : Disjoint A B)
    (p : M.Port) (next : M.portAtom p ∈ B) :
    ((M.toyCutIncidence A).toyCutIncidence B).edgeForm
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p) =
      M.piecePortForm Aᶜ B p := by
  have outside : M.portAtom p ∉ A := fun ha => Finset.disjoint_left.mp disjoint ha next
  by_cases first : M.ToyCutCrosses A (M.portEdge p)
  · have notSecond := second_not_crosses_of_first M A B hpath hacyclic p first
    rw [cut_port_form, ite_eq_right notSecond,
      M.toyCutRaw_fixed_portForm A hC p outside,
      M.piecePortForm_of_broken (not_intact_compl_of_first M hC outside first)]
  · rw [second_form_eq_single_of_not_first M A B p first,
      M.toyCutRaw_free_portForm B hpath hC p next]
    have intact := intact_compl_of_not_first M hC outside first
    simp only [piecePortForm, M.segmentIntact_univ, intact, not_true_eq_false, ite_false]

/-- The twice-cut residual has the original fixed form for the complement
of the two emitted sets; the original surviving carrier is unchanged. -/
theorem toyCutIncidence_twice_residual_portForm (M : RawIncidence)
    (A B : Finset M.Atom) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (p : M.Port) (outsideA : M.portAtom p ∉ A)
    (outsideB : M.portAtom p ∉ B) :
    ((M.toyCutIncidence A).toyCutIncidence B).edgeForm
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p) =
      M.portForm (A ∪ B)ᶜ p := by
  by_cases first : M.ToyCutCrosses A (M.portEdge p)
  · have notSecond := second_not_crosses_of_first M A B hpath hacyclic p first
    have notIntact := not_intact_compl_of_first M hC outsideA first
    have notUnion : ¬ M.SegmentIntact (A ∪ B)ᶜ (M.portEdge p) := by
      intro intact
      apply notIntact
      intro a ha
      exact Finset.mem_compl.mpr (fun hA =>
        (Finset.mem_compl.mp (intact ha)) (Finset.mem_union_left B hA))
    rw [cut_port_form, ite_eq_right notSecond, M.toyCutRaw_fixed_portForm A hC p outsideA,
      M.portForm_of_broken_cAtom notIntact (hC _), M.portForm_of_broken_cAtom notUnion (hC _)]
  · rw [second_form_eq_single_of_not_first M A B p first,
      M.toyCutRaw_fixed_portForm B hC p outsideB]
    have intactA := intact_compl_of_not_first M hC outsideA first
    have intactIff : M.SegmentIntact (A ∪ B)ᶜ (M.portEdge p) ↔
        M.SegmentIntact Bᶜ (M.portEdge p) := by
      constructor
      · intro intact a ha
        exact Finset.mem_compl.mpr (fun hB =>
          (Finset.mem_compl.mp (intact ha)) (Finset.mem_union_right A hB))
      · intro intact a ha
        exact Finset.mem_compl.mpr (by
          intro member
          rcases Finset.mem_union.mp member with hA | hB
          · exact (Finset.mem_compl.mp (intactA ha)) hA
          · exact (Finset.mem_compl.mp (intact ha)) hB)
    simp only [portForm, intactIff]

end

end Boltzmann.Molecule.RawIncidence
