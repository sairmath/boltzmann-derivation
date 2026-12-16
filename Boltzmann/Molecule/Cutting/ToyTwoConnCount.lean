module

public import Boltzmann.Molecule.Cutting.ToyTwoConnIncidence

/-!
# Model III: grouping actual lower-neighbor witnesses

The factor two in Proposition 11.22 is proved from the chronological trace
and the two top ports at each lower atom. `toyTwoConnCovered` records exactly
which original 2-connections already have a lower neighbor in an actual
`{33}` output. It is not asserted to equal all 2-connections without proof
of the remaining degree-witness step of the algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original 2-connections having an actual lower neighbor in a recorded
`{33}` output, with every pre-state and cut carrier kept explicit. -/
noncomputable def toyTwoConnCovered (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (steps : List (ToyTwoConnState M × Finset M.Atom)) : Finset M.Atom :=
  (M.toyTwoConnections orientation U D).filter fun n =>
    ∃ entry ∈ steps, M.PieceIsThirtyThree entry.1.up.remaining entry.2 ∧
      ∃ m ∈ entry.2 ∩ D, M.Parent n m

@[simp] theorem mem_toyTwoConnCovered (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (steps : List (ToyTwoConnState M × Finset M.Atom)) (n : M.Atom) :
    n ∈ M.toyTwoConnCovered orientation U D steps ↔
      n ∈ M.toyTwoConnections orientation U D ∧
        ∃ entry ∈ steps, M.PieceIsThirtyThree entry.1.up.remaining entry.2 ∧
          ∃ m ∈ entry.2 ∩ D, M.Parent n m := by
  exact Finset.mem_filter

@[simp] theorem toyTwoConnCovered_nil (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    M.toyTwoConnCovered orientation U D [] = ∅ := by
  simp [toyTwoConnCovered]

/-- Union decomposition is over actual trace entries; an atom covered more
than once is still counted only once. -/
theorem toyTwoConnCovered_cons (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (entry : ToyTwoConnState M × Finset M.Atom)
    (steps : List (ToyTwoConnState M × Finset M.Atom)) :
    M.toyTwoConnCovered orientation U D (entry :: steps) =
      M.toyTwoConnCovered orientation U D [entry] ∪ M.toyTwoConnCovered orientation U D steps := by
  ext n
  simp only [mem_toyTwoConnCovered, Finset.mem_union, List.mem_cons,
    List.not_mem_nil, or_false]
  aesop

/-- One output can account for at most two original 2-connections: the
unique lower atom has only two original top ports. -/
theorem ToyTwoConnStep.covered_card_le_two
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hdisjoint : Disjoint U D) {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    (M.toyTwoConnCovered orientation U D [(st, A)]).card ≤ 2 := by
  classical
  by_cases hlower : (A ∩ D).Nonempty
  · obtain ⟨m, hm⟩ := hlower
    have hsubset : M.toyTwoConnCovered orientation U D [(st, A)] ⊆
        (M.toyTwoConnections orientation U D).filter fun n => M.Parent n m := by
      intro n hn
      obtain ⟨hn, entry, he, _, q, hq, hnq⟩ := (M.mem_toyTwoConnCovered _ _ _ _ _).mp hn
      have heq : entry = (st, A) := by simpa only [List.mem_singleton] using he
      subst entry
      have hqm := step.lower_atoms_equal hdisjoint hinv
        (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hm).1
        (Finset.mem_inter.mp hq).2 (Finset.mem_inter.mp hm).2
      exact Finset.mem_filter.mpr ⟨hn, hqm ▸ hnq⟩
    exact (Finset.card_le_card hsubset).trans
      (M.toy_parent_card_le_two hpath htop _ m)
  · have hempty : M.toyTwoConnCovered orientation U D [(st, A)] = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨_, entry, he, _, q, hq, _⟩ := (M.mem_toyTwoConnCovered _ _ _ _ _).mp hn
      have heq : entry = (st, A) := by simpa only [List.mem_singleton] using he
      subst entry
      exact hlower ⟨q, hq⟩
    simp [hempty]

/-- The exact two-to-one estimate on the subset witnessed by the actual
run. The count uses the existing `toyUpCount` after forgetting only the
phase tag, retaining each state and cut. -/
theorem ToyTwoConnRun.covered_card_le_two_mul_count
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hdisjoint : Disjoint U D)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    (M.toyTwoConnCovered orientation U D steps).card ≤
      2 * M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) := by
  induction run with
  | nil => simp
  | @cons st st' fin A steps step run ih =>
      have htail := ih (step.carrierInvariant hinv)
      have hsplit := Finset.card_union_le
        (M.toyTwoConnCovered orientation U D [(st, A)])
        (M.toyTwoConnCovered orientation U D steps)
      rw [← M.toyTwoConnCovered_cons] at hsplit
      have hhead := step.covered_card_le_two hpath htop orientation hdisjoint hinv
      by_cases h33 : M.PieceIsThirtyThree st.up.remaining A
      · simp only [List.map_cons, toyUpCount_cons, h33, ite_true]
        omega
      · have hempty : M.toyTwoConnCovered orientation U D [(st, A)] = ∅ := by
          simp [toyTwoConnCovered, h33]
        rw [hempty, Finset.card_empty] at hsplit
        simp only [List.map_cons, toyUpCount_cons, h33, ite_false]
        omega

end Boltzmann.Molecule.RawIncidence
