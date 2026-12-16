module

public import Boltzmann.Molecule.Cutting.ToyLayerChainCore

/-!
# Complete particle-line paths for the numerical layer-route fixture

All path constructors below use the actual serial port incidences and bonds
from ToyLayerChainCore. The path lists retain chronological order and every
original edge identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

def spineWalk (n : ℕ) : (fuel a : ℕ) → (ha : a + fuel + 1 = 2 * n) →
    (raw n).LineTraversal ⟨⟨a, by dsimp [raw]; omega⟩⟩
      ⟨⟨a, by dsimp [raw]; omega⟩⟩ ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩
  | 0, a, ha => .finish ⟨spine_bottom_at n (by omega), by
      convert spine_top_at n (a := a) (by omega) using 1
      congr 2
      omega, by
      dsimp only [raw]
      split_ifs <;> simp_all <;> omega⟩
  | fuel + 1, a, ha => .step (spine_serial n (by omega))
      ⟨(bond_iff n _).mpr (.inl ⟨by dsimp; omega, by dsimp; omega⟩),
        spine_bottom_at n (by omega), spine_top_at n (by omega)⟩
      (spineWalk n fuel (a + 1) (by omega))

theorem spineWalk_edges (n fuel a : ℕ) (ha : a + fuel + 1 = 2 * n) :
    (spineWalk n fuel a ha).edges.map (fun e => e.val.val) =
      List.range' a (fuel + 2) := by
  induction fuel generalizing a with
  | zero =>
      simp only [spineWalk, RawIncidence.LineTraversal.edges, List.map_cons,
        List.map_nil, List.range'_succ, List.range'_zero]
      congr 1
      congr 1
      omega
  | succ fuel ih =>
      simp only [spineWalk, RawIncidence.LineTraversal.edges, List.map_cons]
      rw [ih]
      exact List.range'_succ.symm

theorem spineWalk_atoms (n fuel a : ℕ) (ha : a + fuel + 1 = 2 * n) :
    (spineWalk n fuel a ha).atoms.map (fun b => b.val.val) =
      List.range' a (fuel + 1) := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
      simp only [spineWalk, RawIncidence.LineTraversal.atoms, List.map_cons]
      rw [ih]
      exact List.range'_succ.symm

theorem spineWalk_edges_nodup (n fuel a : ℕ) (ha : a + fuel + 1 = 2 * n) :
    (spineWalk n fuel a ha).edges.Nodup := by
  apply List.Nodup.of_map (f := fun e : (raw n).Edge => e.val.val)
  rw [spineWalk_edges]
  exact List.nodup_range'

theorem spineWalk_atoms_nodup (n fuel a : ℕ) (ha : a + fuel + 1 = 2 * n) :
    (spineWalk n fuel a ha).atoms.Nodup := by
  apply List.Nodup.of_map (f := fun b : (raw n).Atom => b.val.val)
  rw [spineWalk_atoms]
  exact List.nodup_range'

theorem spineWalk_coverage (n : ℕ) (hn : 0 < n) :
    (spineWalk n (2 * n - 1) 0 (by omega)).edges.toFinset =
      (raw n).edgesOfLine ⟨⟨0, by dsimp [raw]; omega⟩⟩ := by
  ext edge
  rw [List.mem_toFinset, RawIncidence.mem_edgesOfLine]
  constructor
  · intro he
    have hv := List.mem_map_of_mem (f := fun e : (raw n).Edge => e.val.val) he
    rw [spineWalk_edges] at hv
    simp only [List.mem_range', Nat.zero_add] at hv
    dsimp only [raw]
    obtain ⟨i, hi, hv⟩ := hv
    rw [ite_eq_left (by omega)]
  · intro he
    have hv : edge.val.val ≤ 2 * n := by
      dsimp only [raw] at he
      split_ifs at he <;> simp_all
    have hm : edge.val.val ∈ List.range' 0 (2 * n - 1 + 2) := by
      simp only [List.mem_range', Nat.zero_add]
      exact ⟨edge.val.val, by omega, by omega⟩
    rw [← spineWalk_edges n (2 * n - 1) 0 (by omega)] at hm
    obtain ⟨other, ho, hval⟩ := List.mem_map.mp hm
    have heq : other = edge := Identity.equivFin.injective (Fin.ext hval)
    exact heq ▸ ho

def sideWalk (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).LineTraversal ⟨⟨2 * n + 1 + 3 * i, by dsimp [raw]; omega⟩⟩
      ⟨⟨i, by dsimp [raw]; omega⟩⟩ ⟨⟨2 * n + 3 + 3 * i, by dsimp [raw]; omega⟩⟩ :=
  .step (side_lower_serial n hi) (side_parentVia n hi)
    (.finish (side_upper_serial n hi))

def badWalk (n : ℕ) {j : ℕ} (hj : j < 2) :
    (raw n).LineTraversal ⟨⟨5 * n + 1 + (j + 2), by dsimp [raw]; omega⟩⟩
      ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ ⟨⟨5 * n + 1 + j, by dsimp [raw]; omega⟩⟩ :=
  .finish (bad_serial n hj)

private theorem endOnSide (n : ℕ) {edge : (raw n).Edge} {atom : (raw n).Atom}
    {side : Side} (hf : (raw n).edgeForm edge = .nonemptyEnd .free)
    (ha : (raw n).EdgeAtAtomOnSide atom side edge) : (raw n).IsEndOnSide side edge := by
  rw [RawIncidence.isEndOnSide_iff]
  obtain ⟨p, _, hs, he⟩ := (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mp ha
  exact ⟨by rw [RawIncidence.mem_endEdges]; exact .inl hf, .inr ⟨p, (raw n).mem_portsOfEdge _ _ |>.mpr he, hs⟩⟩

set_option maxHeartbeats 1200000 in
theorem linePathWellFormed (n : ℕ) (hn : 0 < n) : (raw n).LinePathWellFormed := by
  classical
  apply (raw n).linePathWellFormed_of_traversalAlternatives
    (orientation n) (oneArity n hn) (emptyArity n)
  intro line
  right
  by_cases hspine : line.val.val = 0
  · have heq : line = ⟨⟨0, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext hspine)
    rw [heq]
    refine ⟨_, _, _, spineWalk n (2 * n - 1) 0 (by omega), ?_, ?_, ?_, ?_,
      spineWalk_edges_nodup _ _ _ _, spineWalk_atoms_nodup _ _ _ _, spineWalk_coverage n hn⟩
    · apply endOnSide n (ha := spine_bottom_at n (a := 0) (by omega))
      simp
    · apply endOnSide n (atom := ⟨⟨2 * n - 1, by dsimp [raw]; omega⟩⟩)
      · dsimp only [raw]
        split_ifs <;> simp_all
      · convert spine_top_at n (a := 2 * n - 1) (by omega) using 1
        congr 2
        omega
    · simp
    · dsimp only [raw]
      split_ifs <;> simp
  · by_cases hside : line.val.val ≤ n
    · let i := line.val.val - 1
      have hi : i < n := by dsimp [i]; omega
      have hline : line.val.val = i + 1 := by dsimp [i]; omega
      refine ⟨_, _, _, sideWalk n hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply endOnSide n (ha := side_lower_bottom_at n hi)
        dsimp only [raw]
        (split_ifs <;> simp_all); omega
      · apply endOnSide n (ha := side_upper_top_at n hi)
        dsimp only [raw]
        (split_ifs <;> simp_all); omega
      · dsimp only [raw]
        split_ifs <;> simp
      · dsimp only [raw]
        split_ifs <;> simp
      · simp only [sideWalk, RawIncidence.LineTraversal.edges, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false,
          Identity.mk.injEq, Fin.mk.injEq]
        omega
      · simp only [sideWalk, RawIncidence.LineTraversal.atoms, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false, Identity.mk.injEq, Fin.mk.injEq]
        omega
      · have hl : line = ⟨⟨i + 1, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext hline)
        rw [hl]
        ext edge
        rcases edge with ⟨⟨e, he⟩⟩
        change e < 5 * n + 5 at he
        simp only [sideWalk, RawIncidence.LineTraversal.edges, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false, RawIncidence.mem_edgesOfLine,
          raw, Identity.mk.injEq, Fin.mk.injEq]
        split_ifs <;> simp_all <;> omega
    · let j := line.val.val - (n + 1)
      have hj : j < 2 := by have h := line.val.isLt; change line.val.val < n + 3 at h; dsimp [j]; omega
      have hline : line.val.val = n + 1 + j := by dsimp [j]; omega
      refine ⟨_, _, _, badWalk n hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply endOnSide n
        · dsimp only [raw]
          (split_ifs <;> simp_all); omega
        · simpa only [show ¬ j + 2 < 2 by omega, ite_false] using bad_at n (s := j + 2) (by omega)
      · apply endOnSide n
        · dsimp only [raw]
          (split_ifs <;> simp_all); omega
        · simpa only [hj, ite_true] using bad_at n (s := j) (by omega)
      · dsimp only [raw]
        split_ifs <;> simp
      · dsimp only [raw]
        split_ifs <;> simp
      · simp only [badWalk, RawIncidence.LineTraversal.edges, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false, Identity.mk.injEq, Fin.mk.injEq]
        omega
      · exact List.nodup_singleton _
      · have hl : line = ⟨⟨n + 1 + j, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext hline)
        rw [hl]
        ext edge
        rcases edge with ⟨⟨e, he⟩⟩
        change e < 5 * n + 5 at he
        simp only [badWalk, RawIncidence.LineTraversal.edges, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false, RawIncidence.mem_edgesOfLine,
          raw, Identity.mk.injEq, Fin.mk.injEq]
        split_ifs <;> simp_all <;> omega

end Boltzmann.Molecule.ToyLayerChainFixture
