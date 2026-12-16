module

public import Boltzmann.Molecule.Cutting.ToyCutRawSerial

/-! # Definition 8.3 at each actual output port

The complete cut has the same free/fixed forms as the existing `Cut`
semantics, pointwise at the original ports. This is an incidence-level
statement used in assembling the complete molecule, not a substitute for
the separate line-path, layer and link construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyCutCrosses_iff_not_intact_of_mem (M : RawIncidence)
    (hC : M.IsCMolecule) {A : Finset M.Atom} {p : M.Port}
    (hp : M.portAtom p ∈ A) :
    M.ToyCutCrosses A (M.portEdge p) ↔ ¬ M.SegmentIntact A (M.portEdge p) := by
  rw [M.toy_segmentIntact_iff_ports hC]
  constructor
  · rintro ⟨_, q, hqe, hqA⟩ hi
    exact hqA (hi q hqe)
  · intro hi
    push Not at hi
    obtain ⟨q, hqe, hqA⟩ := hi
    exact ⟨⟨p, rfl, hp⟩, ⟨q, hqe, hqA⟩⟩

theorem toyCutCrosses_compl (M : RawIncidence) (A : Finset M.Atom) (e : M.Edge) :
    M.ToyCutCrosses Aᶜ e ↔ M.ToyCutCrosses A e := by
  simp only [ToyCutCrosses, Finset.mem_compl, not_not]
  exact and_comm

theorem toyCutRaw_free_portForm (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (p : M.Port)
    (hp : M.portAtom p ∈ A) :
    (M.toyCutRaw A).edgeForm ((M.toyCutRaw A).portEdge p) =
      M.piecePortForm Finset.univ A p := by
  rw [M.toy_piecePortForm_univ hpath hC hp, M.toyCutRaw_edgeForm,
    M.toyCutRaw_portEdge_decode]
  change (if M.ToyCutCrosses A (M.portEdge p) then
    .nonemptyEnd (if M.toyCutPortSide A p then .free else .fixed)
    else M.edgeForm (M.portEdge p)) = _
  rw [(M.toyCutPortSide_eq_true A p).mpr hp]
  simp only [↓reduceIte]
  rw [M.toyCutCrosses_iff_not_intact_of_mem hC hp]
  split <;> simp_all

/-- The residual side has exactly the fixed-cut form of the original
surviving atom set. -/
theorem toyCutRaw_fixed_portForm (M : RawIncidence) (A : Finset M.Atom)
    (hC : M.IsCMolecule) (p : M.Port) (hp : M.portAtom p ∉ A) :
    (M.toyCutRaw A).edgeForm ((M.toyCutRaw A).portEdge p) = M.portForm Aᶜ p := by
  rw [M.toyCutRaw_edgeForm, M.toyCutRaw_portEdge_decode]
  change (if M.ToyCutCrosses A (M.portEdge p) then
    .nonemptyEnd (if M.toyCutPortSide A p then .free else .fixed)
    else M.edgeForm (M.portEdge p)) = _
  rw [(M.toyCutPortSide_eq_false A p).mpr hp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← M.toyCutCrosses_compl,
    M.toyCutCrosses_iff_not_intact_of_mem hC (Finset.mem_compl.mpr hp)]
  unfold portForm
  rw [hC (M.portAtom p)]
  split <;> simp_all

/-- A cut separates exactly the crossing ports, without changing any
original atom or physical top/bottom side. -/
theorem toyCutRaw_cut_separates (M : RawIncidence) (A : Finset M.Atom)
    {p q : M.Port} (hp : M.portAtom p ∈ A) (hq : M.portAtom q ∉ A) :
    (M.toyCutRaw A).portEdge p ≠ (M.toyCutRaw A).portEdge q := by
  intro he
  have hs := ((M.toyCutRaw_portEdge_eq_iff A p q).mp he).2
  rw [(M.toyCutPortSide_eq_true A p).mpr hp,
    (M.toyCutPortSide_eq_false A q).mpr hq] at hs
  contradiction

end Boltzmann.Molecule.RawIncidence
