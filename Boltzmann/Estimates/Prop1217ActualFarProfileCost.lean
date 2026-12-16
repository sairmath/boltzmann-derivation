module

public import Boltzmann.Estimates.Prop1217ActualFarProfileSplitting
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Quantitative cost of the actual OWN far-profile splitting

Each Remark 10.2 replacement pair has two distinct supported endpoints,
and each supported vertex has at most two incident OWN pairs. Double
counting therefore bounds the number of OWN pairs by the original support
size. Restricting to the actual reached identities cannot increase it.
The literal far-profile splitting thus has at most 2^support cases.
No degree bound for the raw InitialLinkData.Link carrier is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

/-- Double counting the actual non-loop OWN incidences bounds replacement
pairs by their exact supported vertex carrier, including empty support. -/
theorem q1217_own_pairs_card_le {V : Type*} [Fintype V]
    (candidate : InitialLinkReplacement V) : candidate.pairs.card ≤ Fintype.card V := by
  have endpoints (pair : Sym2 V) (member : pair ∈ candidate.pairs) :
      2 ≤ ((Finset.univ : Finset V).bipartiteAbove (fun edge vertex => vertex ∈ edge) pair).card := by
    have equal : (Finset.univ : Finset V).bipartiteAbove (fun edge vertex => vertex ∈ edge) pair =
        pair.toFinset := by
      ext vertex
      simp [Finset.bipartiteAbove]
    rw [equal, Sym2.card_toFinset_of_not_isDiag pair (candidate.loopFree pair member)]
  have degrees (vertex : V) (_member : vertex ∈ (Finset.univ : Finset V)) :
      (candidate.pairs.bipartiteBelow (fun edge vertex => vertex ∈ edge) vertex).card ≤ 2 := by
    change (candidate.pairs.filter (fun pair => vertex ∈ pair)).card ≤ 2
    rcases candidate.incidentPairs_degree vertex with one | two <;> omega
  have count : candidate.pairs.card * 2 ≤ Fintype.card V * 2 := by
    simpa only [Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using
      (Finset.card_nsmul_le_card_nsmul (R := ℕ) (fun edge vertex => vertex ∈ edge) endpoints degrees)
  omega

/-- The actual reached identities form a subtype of the original OWN
pairs, so their number is bounded by the original exact support. -/
theorem q1217_actual_effective_edge_card_le (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Fintype.card (q1217ActualFreeEffectiveEdge M lowest A candidate) ≤
      Fintype.card (Equation571InitialVertex (initialLinkLabelSet M)) := by
  have subset := Fintype.card_le_of_injective
    (fun edge : q1217ActualFreeEffectiveEdge M lowest A candidate => edge.val) Subtype.val_injective
  have allPairs : Fintype.card (InitialLinkReplacementEdge M candidate) = candidate.pairs.card :=
    Fintype.card_coe _
  rw [allPairs] at subset
  exact subset.trans (q1217_own_pairs_card_le candidate)

/-- The concrete measurable strict-far classifier has an explicit
exponential support cost, not merely an unspecified finite number of cells. -/
theorem q1217_actual_far_splitting_cost (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (d : ℕ) (epsilon : ℝ) :
    (q1217ActualFarSplitting M lowest A candidate d epsilon).numCases ≤
      2 ^ Fintype.card (Equation571InitialVertex (initialLinkLabelSet M)) := by
  change Fintype.card (Finset (q1217ActualFreeEffectiveEdge M lowest A candidate)) ≤ _
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by norm_num) (q1217_actual_effective_edge_card_le M lowest A candidate)

end Boltzmann.HardSphere
