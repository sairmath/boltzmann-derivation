module

public import Boltzmann.Estimates.Prop97PrimitivePortWitnessSplit

/-!
# The genuine finite-family budget on the no-witness cell

A nonempty original-source restriction inside the final cell cannot carry k
disjoint primitive uniformly strong pairs. If it did, select k different
members of that actual finite family, choose their uniform ports once, and
assemble the static witness excluded by the same final cell. No cardinality
budget, rho bound, or successful transport is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private structure RecordedPrimitivePair (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (R : Set (Definition94Variables d data.incidence))
    (pair : Finset data.incidence.Atom) where
  ports : data.incidence.Port × data.incidence.Port
  atoms : pair = {data.incidence.portAtom ports.1, data.incidence.portAtom ports.2}
  geometry :
    let first := data.incidence.portAtom ports.1
    let second := data.incidence.portAtom ports.2
    first ≠ second ∧
      data.incidence.PrimitivePair data.layers first second ∧
      (data.incidence.pairPiece first second).IsFortyFour ∧
      (data.incidence.pairPiece first second).IsFreePort ports.1 ∧
      (data.incidence.pairPiece first second).IsFreePort ports.2 ∧
      (data.incidence.pairPiece first second).RegularAfterFixing ports.1 ∧
      (data.incidence.pairPiece first second).RegularAfterFixing ports.2 ∧
      (data.incidence.IsThirtyThreeAAfterFixing Finset.univ first second ports.2 ∨
        data.incidence.IsThirtyThreeAAfterFixing Finset.univ second first ports.1)
  near : ∀ z ∈ R,
    dist (z.1 (data.incidence.portEdge ports.1)).1
        (z.1 (data.incidence.portEdge ports.2)).1 ≤ D.epsOneMinusUpsilon ∧
      dist (z.1 (data.incidence.portEdge ports.1)).2
        (z.1 (data.incidence.portEdge ports.2)).2 ≤ D.epsOneMinusUpsilon

private theorem recordedPrimitivePair_exists (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (R : Set (Definition94Variables d data.incidence))
    (pair : Finset data.incidence.Atom)
    (certificate : ∃ first second : data.incidence.Atom,
      first ≠ second ∧ pair = {first, second} ∧
        data.incidence.PrimitivePair data.layers first second ∧
        data.incidence.ActualUniformStrongPairPorts D R first second) :
    Nonempty (RecordedPrimitivePair data D R pair) := by
  obtain ⟨first, second, different, atoms, primitive, strong⟩ := certificate
  obtain ⟨_different, firstEnd, secondEnd, ownerFirst, ownerSecond, shape, freeFirst,
    freeSecond, regularFirst, regularSecond, after, nearX, nearV⟩ := strong
  refine ⟨⟨(firstEnd, secondEnd), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [ownerFirst, ownerSecond]
    exact atoms
  · dsimp only
    rw [ownerFirst, ownerSecond]
    exact ⟨different, primitive, shape, freeFirst, freeSecond, regularFirst,
      regularSecond, after⟩
  · intro z member
    exact ⟨nearX z member, nearV z member⟩

/-- The SAME original-source none cell produces the strict finite-family
budget. Nonempty support supplies the state used in the witness contradiction;
the uniform certificates supply their fixed ports before that state is read. -/
theorem q97_primitive_port_witness_none_budget (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ)
    (R : Set (Definition94Variables d data.incidence))
    (restriction : R ⊆ q97PrimitivePortWitnessCell data D k
      (Fin.last (Fintype.card (q97PrimitivePortWitness data k))))
    (present : R.Nonempty) (pairs : Finset (Finset data.incidence.Atom))
    (disjoint : ∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second)
    (certified : ∀ pair ∈ pairs, ∃ first second : data.incidence.Atom,
      first ≠ second ∧ pair = {first, second} ∧
        data.incidence.PrimitivePair data.layers first second ∧
        data.incidence.ActualUniformStrongPairPorts D R first second) :
    pairs.card < k := by
  by_contra notSmall
  have enough : k ≤ Fintype.card ↥pairs := by
    simpa only [Fintype.card_coe] using (Nat.le_of_not_gt notSmall)
  let selected : Fin k → ↥pairs := fun i =>
    (Fintype.equivFin ↥pairs).symm ⟨i.val, lt_of_lt_of_le i.isLt enough⟩
  have selectedInjective : Function.Injective selected := by
    intro i j same
    have indexEquality := (Fintype.equivFin ↥pairs).symm.injective same
    apply Fin.ext
    exact congrArg (fun index : Fin (Fintype.card ↥pairs) => index.val) indexEquality
  let recorded : ∀ i : Fin k, RecordedPrimitivePair data D R (selected i).val := fun i =>
    Classical.choice (recordedPrimitivePair_exists data D R (selected i).val
      (certified (selected i).val (selected i).property))
  let ports : Fin k → data.incidence.Port × data.incidence.Port :=
    fun i => (recorded i).ports
  have static : q97PrimitivePortWitnessPredicate data k ports := by
    constructor
    · intro i
      exact (recorded i).geometry
    · intro i j different
      have pairDifferent : (selected i).val ≠ (selected j).val := by
        intro same
        exact different (selectedInjective (Subtype.ext same))
      have apart := disjoint (selected i).val (selected i).property
        (selected j).val (selected j).property pairDifferent
      rw [(recorded i).atoms, (recorded j).atoms] at apart
      exact apart
  let witness : q97PrimitivePortWitness data k := ⟨ports, static⟩
  obtain ⟨state, inRestriction⟩ := present
  have absent : ∀ witness : q97PrimitivePortWitness data k,
      state ∉ q97PrimitivePortNearEvent data D witness := by
    have member := restriction inRestriction
    rw [q97_primitive_port_witness_none_cell] at member
    exact member
  apply absent witness
  intro i
  exact (recorded i).near state inRestriction

end
end Boltzmann.HardSphere
