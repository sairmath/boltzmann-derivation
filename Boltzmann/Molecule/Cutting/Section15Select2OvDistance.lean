module

public import Boltzmann.Molecule.Cutting.Section15Select2ProperPaths
public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# SELECT2 distances on the actual all-C working molecule

Locked source: arXiv:2408.07818v3, Definition 15.7(2), printed page 182,
using Definition 8.4(3). The existing `ovDistance` is ambient. Consequently
the comparison here uses the complete atom carrier of the actual working
molecule, not an arbitrary subset of a larger ambient molecule.

An ov-walk in an all-C molecule has ordinary bond steps. Removing repeated
vertices produces a no-longer path, and choosing actual incident bonds
produces the literal edge-preserving SELECT2 path. The simple graph is used
only for this shortest-connection simplification: it does not replace the
multigraph or its cycle rank, nor does it erase parallel-edge excursions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

variable {M : RawIncidence}

private theorem ovAdjacent_iff_bondAdjacent
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {first last : M.Atom} :
    M.OvAdjacent first last ↔ M.BondAdjacent first last := by
  simp only [OvAdjacent, BondAdjacent, M.toy_ovParent_iff_parent path hC]

private theorem reachableIn_of_sequence (length : ℕ)
    (vertex : Fin (length + 1) → M.Atom)
    (adjacent : ∀ i : Fin length,
      M.OvAdjacent (vertex i.castSucc) (vertex i.succ)) :
    M.OvReachableIn length (vertex 0) (vertex (Fin.last length)) := by
  induction length with
  | zero => rfl
  | succ length ih =>
      refine ⟨vertex 1, adjacent 0, ?_⟩
      exact ih (fun i => vertex i.succ) (fun i => adjacent i.succ)

namespace Section15BondPath

/-- Every literal path gives the same number of ambient ov-adjacency steps.
The reverse comparison is intentionally restricted to the whole carrier. -/
theorem ovReachableIn {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} (p : M.Section15BondPath orientation A) :
    M.OvReachableIn p.length p.first p.last := by
  apply reachableIn_of_sequence p.length p.vertex
  intro i
  apply M.ovAdjacent_of_bondAdjacent
  rcases p.incident i with forward | backward
  · exact Or.inl ((orientation.parent_iff_exists_bondEdge _ _).mpr
      ⟨p.bond i, forward.1.symm, forward.2.symm⟩)
  · exact Or.inr ((orientation.parent_iff_exists_bondEdge _ _).mpr
      ⟨p.bond i, backward.1.symm, backward.2.symm⟩)

end Section15BondPath

private theorem exists_walk_of_ovReachableIn
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic) {q : ℕ} {first last : M.Atom}
    (reachable : M.OvReachableIn q first last) :
    ∃ walk : (M.bondSimpleGraph Finset.univ).Walk
      ⟨first, Finset.mem_univ _⟩ ⟨last, Finset.mem_univ _⟩,
      walk.length = q := by
  induction q generalizing first with
  | zero =>
      change first = last at reachable
      subst last
      exact ⟨.nil, rfl⟩
  | succ q ih =>
      obtain ⟨middle, adjacent, rest⟩ := reachable
      obtain ⟨walk, length⟩ := ih rest
      have bond := (ovAdjacent_iff_bondAdjacent path hC).mp adjacent
      have different : first ≠ middle := by
        intro equal
        subst middle
        rcases bond with parent | parent <;>
          exact acyclic first (Relation.TransGen.single parent)
      have step : (M.bondSimpleGraph Finset.univ).Adj
          ⟨first, Finset.mem_univ _⟩ ⟨middle, Finset.mem_univ _⟩ :=
        (M.bondSimpleGraph_adj _ _ _).mpr
          ⟨fun equal => different (congrArg Subtype.val equal), bond⟩
      exact ⟨walk.cons step, by simp only [SimpleGraph.Walk.length_cons, length]⟩

/-- An actual all-C ov-walk simplifies to a literal original-bond path with
the same endpoints and no greater length. No distance-minimality premise is
assumed, and the resulting bond identities remain part of the path. -/
theorem section15_exists_bondPath_of_ovReachableIn (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic) {q : ℕ} {first last : M.Atom}
    (reachable : M.OvReachableIn q first last) :
    ∃ p : M.Section15BondPath orientation Finset.univ,
      p.first = first ∧ p.last = last ∧ p.length ≤ q := by
  obtain ⟨walk, length⟩ := exists_walk_of_ovReachableIn path hC acyclic reachable
  let simple := walk.toPath
  let vertex : Fin (simple.val.length + 1) → M.Atom :=
    fun i => (simple.val.getVert i.val).val
  have injective : Function.Injective vertex := by
    intro i j equal
    apply Fin.ext
    exact simple.property.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (Subtype.ext equal)
  let p := M.section15PathOfAdjacent orientation Finset.univ simple.val.length
    vertex (fun _ => Finset.mem_univ _) (fun i =>
      (M.bondSimpleGraph_adj _ _ _).mp (simple.val.adj_getVert_succ i.isLt) |>.2)
    (fun i j equal => Or.inl (injective equal)) (by
      by_cases two : simple.val.length = 2
      · right
        intro equal
        have indices := congrArg Fin.val (injective equal)
        simp only [Fin.val_zero, Fin.val_last] at indices
        omega
      · exact Or.inl two)
  refine ⟨p, ?_, ?_, ?_⟩
  · change (simple.val.getVert 0).val = first
    simp only [SimpleGraph.Walk.getVert_zero]
  · change (simple.val.getVert simple.val.length).val = last
    simp only [SimpleGraph.Walk.getVert_length]
  · change walk.bypass.length ≤ q
    exact length ▸ walk.length_bypass_le_length

private theorem exists_chain_of_ovDistance_le {B B' : Finset M.Atom} {q : ℕ}
    (bound : M.ovDistance B B' ≤ (q : ℕ∞)) :
    ∃ n ≤ q, ∃ first ∈ B, ∃ last ∈ B', M.OvReachableIn n first last := by
  by_contra noChain
  have lower : ((q + 1 : ℕ) : ℕ∞) ≤ M.ovDistance B B' := by
    apply le_sInf
    rintro _ ⟨n, rfl, first, firstIn, last, lastIn, chain⟩
    have notLe : ¬ n ≤ q := fun le => noChain ⟨n, le, first, firstIn, last, lastIn, chain⟩
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge notLe)
  have impossible := lower.trans bound
  have : q + 1 ≤ q := by exact_mod_cast impossible
  omega

/-- On the complete actual all-C working carrier, the Definition-8.4
distance bound is exactly existence of a SELECT2 literal path of that
length or shorter. In particular `q = 4` is the printed merge threshold. -/
theorem section15_ovDistance_le_iff_bondPath (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic) (B B' : Finset M.Atom) (q : ℕ) :
    M.ovDistance B B' ≤ (q : ℕ∞) ↔
      ∃ p : M.Section15BondPath orientation Finset.univ,
        p.first ∈ B ∧ p.last ∈ B' ∧ p.length ≤ q := by
  constructor
  · intro bound
    obtain ⟨n, short, first, firstIn, last, lastIn, chain⟩ :=
      exists_chain_of_ovDistance_le bound
    obtain ⟨p, pfirst, plast, plen⟩ :=
      M.section15_exists_bondPath_of_ovReachableIn orientation path hC acyclic chain
    exact ⟨p, pfirst ▸ firstIn, plast ▸ lastIn, plen.trans short⟩
  · rintro ⟨p, firstIn, lastIn, short⟩
    exact (M.ovDistance_le_of_ovReachableIn firstIn lastIn p.ovReachableIn).trans
      (by exact_mod_cast short)

/-- A chosen literal connecting path is shortest exactly when its length
is the printed ov-distance of the two sets. This is an actual whole-working-
molecule statement, not an ambient-distance assertion for a proper subset. -/
theorem section15_isShortestBetween_iff_ovDistance (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic)
    (p : M.Section15BondPath orientation Finset.univ) (B B' : Finset M.Atom) :
    p.IsShortestBetween B B' ↔
      p.first ∈ B ∧ p.last ∈ B' ∧ M.ovDistance B B' = (p.length : ℕ∞) := by
  constructor
  · rintro ⟨firstIn, lastIn, minimal⟩
    refine ⟨firstIn, lastIn, le_antisymm
      (M.ovDistance_le_of_ovReachableIn firstIn lastIn p.ovReachableIn) ?_⟩
    apply le_sInf
    rintro _ ⟨n, rfl, first, hfirst, last, hlast, chain⟩
    obtain ⟨r, rfirst, rlast, rlen⟩ :=
      M.section15_exists_bondPath_of_ovReachableIn orientation path hC acyclic chain
    exact_mod_cast (minimal r (rfirst ▸ hfirst) (rlast ▸ hlast)).trans rlen
  · rintro ⟨firstIn, lastIn, distance⟩
    refine ⟨firstIn, lastIn, ?_⟩
    intro r rfirst rlast
    have bound := M.ovDistance_le_of_ovReachableIn rfirst rlast r.ovReachableIn
    rw [distance] at bound
    exact_mod_cast bound

/-- The merge stopping condition has exactly the printed distance-four
meaning on the actual complete all-C working molecule. -/
theorem section15_hasShortConnection_iff_ovDistance (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (acyclic : M.ParentAcyclic) (family : M.Section15Select2Family) :
    M.Section15Select2HasShortConnection orientation Finset.univ family ↔
      ∃ U ∈ family, ∃ V ∈ family, U ≠ V ∧ M.ovDistance U V ≤ (4 : ℕ∞) := by
  constructor
  · rintro ⟨U, hU, V, hV, different, connected⟩
    exact ⟨U, hU, V, hV, different,
      (M.section15_ovDistance_le_iff_bondPath orientation path hC acyclic U V 4).mpr
        connected⟩
  · rintro ⟨U, hU, V, hV, different, bound⟩
    exact ⟨U, hU, V, hV, different,
      (M.section15_ovDistance_le_iff_bondPath orientation path hC acyclic U V 4).mp
        bound⟩

end
end Boltzmann.Molecule.RawIncidence
