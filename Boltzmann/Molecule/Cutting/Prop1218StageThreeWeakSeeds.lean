module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents

/-!
# Stage 3 weak seeds in one current lower carrier

The weak atoms use Definition 12.16 with the fixed splitting data. A weak
pair is retained only when the same witnessing endpoints are ov-adjacent
in the current state. The seeds comprise all weak atoms and both endpoints
of every retained pair. In particular weak atoms of current degree four
are included; no degree-three restriction is imposed here.

The finite-set bound costs at most two atoms per original weak degeneracy.
It needs no geometric assumptions or numerical small-branch certificate.
The final theorem transports this bound along the lower-carrier equality
of the already produced state, without producing a second source run.
These seeds do not yet implement the SELECT procedure of Definition 13.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A Definition 12.16 weak pair whose same endpoints remain ov-adjacent
in the specified current state. -/
def proposition1218StageThreeWeakPairIn (M : RawIncidence)
    (S : Finset M.Atom) {d : ℕ} (D : M.SplittingData d)
    (a b : M.Atom) : Prop :=
  M.definition1216WeaklyDegeneratePair D a b ∧
    M.proposition1218OvAdjacentIn S a b

/-- The original two-element weak pairs in the lower carrier that have a
single common witness for raw weak degeneracy and current ov-adjacency. -/
noncomputable def proposition1218StageThreeWeakPairs (M : RawIncidence)
    (S : Finset M.Atom) {d : ℕ} (D : M.SplittingData d)
    (L : Finset M.Atom) : Finset (Finset M.Atom) := by
  classical
  exact (M.definition1216WeaklyDegeneratePairs D L).filter fun p =>
    ∃ a ∈ p, ∃ b ∈ p, M.proposition1218StageThreeWeakPairIn S D a b

/-- All weak atoms in the lower carrier, including degree-four weak
atoms, together with the endpoints of its current weak pairs. -/
noncomputable def proposition1218StageThreeWeakSeeds (M : RawIncidence)
    (S : Finset M.Atom) {d : ℕ} (D : M.SplittingData d)
    (L : Finset M.Atom) : Finset M.Atom := by
  classical
  exact M.definition1216WeaklyDegenerateAtoms D L ∪
    (M.proposition1218StageThreeWeakPairs S D L).biUnion id

/-- Restricting to currently intact pairs cannot add an original weak pair. -/
theorem p1218_stageThree_weakPairs_subset (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (L : Finset M.Atom) :
    M.proposition1218StageThreeWeakPairs S D L ⊆
      M.definition1216WeaklyDegeneratePairs D L := by
  classical
  exact Finset.filter_subset _ _

/-- Membership records the two-element lower carrier and the same raw
and current pair witness. -/
theorem p1218_stageThree_mem_weakPairs (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (L p : Finset M.Atom) :
    p ∈ M.proposition1218StageThreeWeakPairs S D L ↔
      (p ⊆ L ∧ p.card = 2) ∧
        ∃ a ∈ p, ∃ b ∈ p, M.proposition1218StageThreeWeakPairIn S D a b := by
  classical
  change p ∈ (M.definition1216WeaklyDegeneratePairs D L).filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp, witness⟩
    exact ⟨(definition1216_mem_weaklyDegeneratePairs.mp hp).1, witness⟩
  · rintro ⟨hp, a, ha, b, hb, weak⟩
    refine ⟨?_, a, ha, b, hb, weak⟩
    exact definition1216_mem_weaklyDegeneratePairs.mpr
      ⟨hp, a, ha, b, hb, weak.1⟩

/-- Every seed belongs to the same specified lower carrier. -/
theorem p1218_stageThree_weakSeeds_subset (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (L : Finset M.Atom) :
    M.proposition1218StageThreeWeakSeeds S D L ⊆ L := by
  classical
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact (definition1216_mem_weaklyDegenerateAtoms.mp ha).1
  · obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.mp ha
    exact ((p1218_stageThree_mem_weakPairs S D L p).mp hp).1.1 hap

/-- Every raw weak atom of this lower carrier is a seed, regardless of its
current degree. -/
theorem p1218_stageThree_weakAtom_mem_seeds (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) {L : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ L) (weak : M.definition1216WeaklyDegenerateAtom D a) :
    a ∈ M.proposition1218StageThreeWeakSeeds S D L := by
  classical
  apply Finset.mem_union.mpr
  exact Or.inl (definition1216_mem_weaklyDegenerateAtoms.mpr ⟨ha, weak⟩)

/-- A named current weak pair in the lower carrier is among the retained
two-element pairs. -/
theorem p1218_stageThree_weakPair_mem_pairs (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) {L : Finset M.Atom} {a b : M.Atom}
    (ha : a ∈ L) (hb : b ∈ L)
    (weak : M.proposition1218StageThreeWeakPairIn S D a b) :
    {a, b} ∈ M.proposition1218StageThreeWeakPairs S D L := by
  classical
  apply (p1218_stageThree_mem_weakPairs S D L {a, b}).mpr
  refine ⟨⟨?_, ?_⟩, a, by simp, b, by simp, weak⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · simp [weak.1.1]

/-- Both endpoints of any retained pair belong to the weak seed set. -/
theorem p1218_stageThree_weakPair_subset_seeds (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) {L p : Finset M.Atom}
    (hp : p ∈ M.proposition1218StageThreeWeakPairs S D L) :
    p ⊆ M.proposition1218StageThreeWeakSeeds S D L := by
  classical
  intro a ha
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, ha⟩)

/-- The seed set costs at most two atoms per original weak degeneracy;
overlaps between atoms or pairs only improve this finite-set bound. -/
theorem p1218_stageThree_weakSeeds_card_le (S : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (L : Finset M.Atom) :
    (M.proposition1218StageThreeWeakSeeds S D L).card ≤
      2 * M.definition1216WeakDegeneracyCount D L := by
  classical
  have pairCount : (M.proposition1218StageThreeWeakPairs S D L).card ≤
      (M.definition1216WeaklyDegeneratePairs D L).card :=
    Finset.card_le_card (p1218_stageThree_weakPairs_subset S D L)
  have endpointCount :
      ((M.proposition1218StageThreeWeakPairs S D L).biUnion id).card ≤
        2 * (M.proposition1218StageThreeWeakPairs S D L).card := by
    calc
      _ ≤ ∑ p ∈ M.proposition1218StageThreeWeakPairs S D L, p.card :=
        Finset.card_biUnion_le
      _ = (M.proposition1218StageThreeWeakPairs S D L).card * 2 := by
        apply Finset.sum_const_nat
        intro p hp
        exact ((p1218_stageThree_mem_weakPairs S D L p).mp hp).1.2
      _ = _ := Nat.mul_comm _ _
  have unionCount := Finset.card_union_le
    (M.definition1216WeaklyDegenerateAtoms D L)
    ((M.proposition1218StageThreeWeakPairs S D L).biUnion id)
  change (M.proposition1218StageThreeWeakSeeds S D L).card ≤ _ at unionCount
  unfold definition1216WeakDegeneracyCount
  omega

/-- The already produced lower-carrier equality bounds its current weak
seeds by the original source weak count, with the splitting data fixed. -/
theorem p1218_stageThree_weakSeeds_card_le_source {d : ℕ}
    (D : M.SplittingData d) {U V : M.proposition1217UD}
    (lower : V.lower = U.lower ∩ V.state) :
    (M.proposition1218StageThreeWeakSeeds V.state D V.lower).card ≤
      2 * M.definition1216WeakDegeneracyCount D U.lower := by
  have lowerSubset : V.lower ⊆ U.lower := by
    rw [lower]
    exact Finset.inter_subset_left
  exact (p1218_stageThree_weakSeeds_card_le V.state D V.lower).trans
    (Nat.mul_le_mul_left 2 (definition1216_weakDegeneracyCount_mono
      (D := D) lowerSubset))

end Boltzmann.Molecule.RawIncidence
