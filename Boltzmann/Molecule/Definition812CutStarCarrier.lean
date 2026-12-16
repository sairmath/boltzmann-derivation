module

public import Boltzmann.Molecule.Cutting.ToyCutVariables
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Exact ordinary-cut integration carriers and variable volumes

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2),
and the carrier/prefactor step of Proposition 8.14, printed pages 68--73.
The existing actual cut, relining and standalone component naming are used.
Its paper interpretation here is the C-only case, not the general O-segment
surgery of Definition 8.3(2). Algebraic carrier lemmas may require less than
C-only input; they do not identify that construction with the general cut.

Original integrated edges, inherited fixed parameters, empty edges, signed
real atom clocks and integer epsilon exponents are retained. A crossing
bond has exactly one integrated free copy; its fixed copy reads the same
phase and is NOT independently integrated. Ordinary Lebesgue coordinate
volume is not the singular contact distribution. No full operator Fubini,
whole-time-domain factorization, physical acceptance or Proposition 8.14
closure is asserted. See docs/CUT_INTEGRATION_CARRIERS_C540.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

variable (M : RawIncidence) (A : Finset M.Atom)

private theorem uncutCopyUnique (hpath : M.LinePathWellFormed)
    {first second : ↥(M.toyCutEdgeCopies A)}
    (same : first.val.1 = second.val.1)
    (uncut : ¬ M.ToyCutCrosses A first.val.1) : first = second := by
  apply Subtype.ext
  apply Prod.ext same
  have hf := (M.mem_toyCutEdgeCopies A _ _).mp first.property
  have hs := (M.mem_toyCutEdgeCopies A _ _).mp second.property
  rcases hf with ⟨p, hp, hps⟩ | ⟨he, hside⟩
  · rcases hs with ⟨q, hq, hqs⟩ | ⟨he, hside⟩
    · exact hps.symm.trans ((M.toyCutPortSide_eq_of_not_crosses A uncut hp
        (hq.trans same.symm)).trans hqs)
    · have empty := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity he
      have member := (M.mem_portsOfEdge _ p).mpr (hp.trans same)
      rw [empty] at member
      exact False.elim (Finset.notMem_empty p member)
  · rcases hs with ⟨q, hq, hqs⟩ | ⟨_, hside'⟩
    · have empty := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity he
      have member := (M.mem_portsOfEdge _ q).mpr (hq.trans same.symm)
      rw [empty] at member
      exact False.elim (Finset.notMem_empty q member)
    · exact hside.trans hside'.symm

/-- An integrated cut copy reads an integrated ORIGINAL edge. The new fixed
copy is excluded, rather than independently integrated. -/
theorem toyCutStarEdge_original_mem (hpath : M.LinePathWellFormed)
    (edge : Definition73StarEdge (M.toyCutIncidence A)) :
    (M.toyCutEdgeEquiv A edge.val).val.1 ∈ M.starEdges := by
  by_cases crossed : M.ToyCutCrosses A (M.toyCutEdgeEquiv A edge.val).val.1
  · simp [M.toyCutCrosses_form_bond A hpath crossed]
  · have member := edge.property
    change edge.val ∈ (M.toyCutRaw A).starEdges at member
    simpa only [mem_starEdges, toyCutRaw_edgeForm, ite_eq_right crossed] using member

/-- The integrated crossing copy is necessarily the literal FREE-side copy. -/
theorem toyCutStarEdge_side_of_crosses
    (edge : Definition73StarEdge (M.toyCutIncidence A))
    (crossed : M.ToyCutCrosses A (M.toyCutEdgeEquiv A edge.val).val.1) :
    (M.toyCutEdgeEquiv A edge.val).val.2 = true := by
  have member := edge.property
  change edge.val ∈ (M.toyCutRaw A).starEdges at member
  rw [mem_starEdges, toyCutRaw_edgeForm, ite_eq_left crossed] at member
  cases side : (M.toyCutEdgeEquiv A edge.val).val.2 with
  | false => simp [side] at member
  | true => rfl

private theorem starProjectionInjective (hpath : M.LinePathWellFormed) :
    Function.Injective (fun edge : Definition73StarEdge (M.toyCutIncidence A) =>
      (M.toyCutEdgeEquiv A edge.val).val.1) := by
  intro first second same
  change (M.toyCutEdgeEquiv A first.val).val.1 =
    (M.toyCutEdgeEquiv A second.val).val.1 at same
  apply Subtype.ext
  apply (M.toyCutEdgeEquiv A).injective
  by_cases crossed : M.ToyCutCrosses A (M.toyCutEdgeEquiv A first.val).val.1
  · apply Subtype.ext
    apply Prod.ext same
    have crossedSecond : M.ToyCutCrosses A (M.toyCutEdgeEquiv A second.val).val.1 := by
      rw [← same]
      exact crossed
    exact (M.toyCutStarEdge_side_of_crosses A first crossed).trans
      (M.toyCutStarEdge_side_of_crosses A second crossedSecond).symm
  · exact uncutCopyUnique M A hpath same crossed

private theorem starProjectionSurjective (hpath : M.LinePathWellFormed)
    (original : Definition73StarEdge M) :
    ∃ edge : Definition73StarEdge (M.toyCutIncidence A),
      (M.toyCutEdgeEquiv A edge.val).val.1 = original.val := by
  have build (side : Bool) (member : (original.val, side) ∈ M.toyCutEdgeCopies A)
      (integrated : M.ToyCutCrosses A original.val → side = true) :
      ∃ edge : Definition73StarEdge (M.toyCutIncidence A),
        (M.toyCutEdgeEquiv A edge.val).val.1 = original.val := by
    let copy : ↥(M.toyCutEdgeCopies A) := ⟨(original.val, side), member⟩
    let edge := M.toyCutEdgeNaming A copy
    have decode : M.toyCutEdgeEquiv A edge = copy :=
      (M.toyCutEdgeNaming A).symm_apply_apply copy
    have star : edge ∈ (M.toyCutIncidence A).starEdges := by
      change edge ∈ (M.toyCutRaw A).starEdges
      rw [mem_starEdges, toyCutRaw_edgeForm, decode]
      by_cases crossed : M.ToyCutCrosses A original.val
      · simp [copy, crossed, integrated crossed]
      · simpa only [copy, ite_eq_right crossed] using (M.mem_starEdges original.val).mp original.property
    exact ⟨⟨edge, star⟩, congrArg (fun c : ↥(M.toyCutEdgeCopies A) => c.val.1) decode⟩
  by_cases crossed : M.ToyCutCrosses A original.val
  · obtain ⟨p, hp, hpA⟩ := crossed.1
    apply build true ((M.mem_toyCutEdgeCopies A _ _).mpr
      (Or.inl ⟨p, hp, (M.toyCutPortSide_eq_true A p).mpr hpA⟩))
    intro _
    rfl
  · rcases (M.mem_starEdges original.val).mp original.property with bond | free | empty
    · have positive : 0 < (M.portsOfEdge original.val).card := by
        rw [hpath.bondOrientation.bondsHaveTwoPorts _ bond]
        decide
      obtain ⟨p, hp⟩ := Finset.card_pos.mp positive
      exact build (M.toyCutPortSide A p) ((M.mem_toyCutEdgeCopies A _ _).mpr
        (Or.inl ⟨p, (M.mem_portsOfEdge _ p).mp hp, rfl⟩)) (fun h => (crossed h).elim)
    · have positive : 0 < (M.portsOfEdge original.val).card := by
        rw [hpath.nonemptyEndArity _ .free free]
        decide
      obtain ⟨p, hp⟩ := Finset.card_pos.mp positive
      exact build (M.toyCutPortSide A p) ((M.mem_toyCutEdgeCopies A _ _).mpr
        (Or.inl ⟨p, (M.mem_portsOfEdge _ p).mp hp, rfl⟩)) (fun h => (crossed h).elim)
    · exact build true ((M.mem_toyCutEdgeCopies A _ _).mpr (Or.inr ⟨empty, rfl⟩))
        (fun _ => rfl)

/-- Exact E-star carrier equivalence for the actual relined whole cut.
It projects each retained integrated copy to its ORIGINAL edge, including
empty ends and inherited fixed-end exclusion. No cardinality matching. -/
def toyCutStarEdgeEquiv (hpath : M.LinePathWellFormed) :
    Definition73StarEdge (M.toyCutIncidence A) ≃ Definition73StarEdge M :=
  Equiv.ofBijective (fun edge =>
    ⟨(M.toyCutEdgeEquiv A edge.val).val.1, M.toyCutStarEdge_original_mem A hpath edge⟩)
    ⟨fun _ _ same => starProjectionInjective M A hpath (congrArg Subtype.val same),
      fun original => by
        obtain ⟨edge, same⟩ := starProjectionSurjective M A hpath original
        exact ⟨edge, Subtype.ext same⟩⟩

/-- The carrier bridge reads the actual original-edge decoder pointwise. -/
theorem toyCutStarEdgeEquiv_original (hpath : M.LinePathWellFormed)
    (edge : Definition73StarEdge (M.toyCutIncidence A)) :
    (M.toyCutStarEdgeEquiv A hpath edge).val =
      (M.toyCutEdgeEquiv A edge.val).val.1 := rfl

end
end Boltzmann.Molecule.RawIncidence
