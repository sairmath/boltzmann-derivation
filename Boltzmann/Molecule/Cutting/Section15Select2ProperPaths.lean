module

public import Boltzmann.Molecule.Cutting.Section15Select2Connected
public import Boltzmann.Molecule.Cutting.ToyProper
public import Mathlib.Data.Fin.VecNotation

/-!
# Actual short paths excluded by SELECT2 termination

Locked source: arXiv:2408.07818v3, Definition 15.7 and the properness
argument of Proposition 15.8, printed pages 182--183. This module constructs
paths from actual original bond adjacency, retaining bond identities. A
closed path may repeat its endpoints, but immediate two-step backtracking
is explicitly excluded. The SELECT2 stopping condition then excludes every
short nonempty excursion with endpoints in the selected support, whether
those endpoints belong to the same current set or to different sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
open Classical

private theorem exists_bond_for_adjacent {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) {first last : M.Atom}
    (adjacent : M.BondAdjacent first last) :
    ∃ bond : M.BondEdge,
      (orientation.parentAtom bond = first ∧ orientation.childAtom bond = last) ∨
      (orientation.parentAtom bond = last ∧ orientation.childAtom bond = first) := by
  rcases adjacent with forward | backward
  · obtain ⟨bond, firstEq, lastEq⟩ :=
      (orientation.parent_iff_exists_bondEdge first last).mp forward
    exact ⟨bond, Or.inl ⟨firstEq.symm, lastEq.symm⟩⟩
  · obtain ⟨bond, lastEq, firstEq⟩ :=
      (orientation.parent_iff_exists_bondEdge last first).mp backward
    exact ⟨bond, Or.inr ⟨lastEq.symm, firstEq.symm⟩⟩

private theorem bonds_injective_of_simple_vertices
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed} {length : ℕ}
    (vertex : Fin (length + 1) → M.Atom) (bond : Fin length → M.BondEdge)
    (incident : ∀ i,
      (orientation.parentAtom (bond i) = vertex i.castSucc ∧
        orientation.childAtom (bond i) = vertex i.succ) ∨
      (orientation.parentAtom (bond i) = vertex i.succ ∧
        orientation.childAtom (bond i) = vertex i.castSucc))
    (simple : ∀ i j, vertex i = vertex j →
      i = j ∨ (i.val = 0 ∧ j.val = length) ∨ (j.val = 0 ∧ i.val = length))
    (noBacktrack : length ≠ 2 ∨ vertex 0 ≠ vertex (Fin.last length)) :
    Function.Injective bond := by
  intro i j equal
  by_cases same : i = j
  · exact same
  have distinct : i.val ≠ j.val := fun eq => same (Fin.ext eq)
  have endpoints :
      (vertex i.castSucc = vertex j.castSucc ∧ vertex i.succ = vertex j.succ) ∨
      (vertex i.castSucc = vertex j.succ ∧ vertex i.succ = vertex j.castSucc) := by
    have left := incident i
    have right := incident j
    rw [← equal] at right
    rcases left with left | left <;> rcases right with right | right <;>
      simp_all
  rcases endpoints with straight | crossed
  · rcases simple _ _ straight.1 with indices | boundary | boundary
    · exact Fin.ext (congrArg (fun k : Fin (length + 1) => k.val) indices)
    · have := j.isLt
      simp only [Fin.val_castSucc] at boundary
      omega
    · have := i.isLt
      simp only [Fin.val_castSucc] at boundary
      omega
  · have left : i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = length) := by
      rcases simple _ _ crossed.1 with indices | boundary | boundary
      · exact Or.inl (congrArg Fin.val indices)
      · exact Or.inr boundary
      · simp only [Fin.val_castSucc, Fin.val_succ] at boundary
        omega
    have right : i.val + 1 = j.val ∨ (j.val = 0 ∧ i.val + 1 = length) := by
      rcases simple _ _ crossed.2 with indices | boundary | boundary
      · exact Or.inl (congrArg Fin.val indices)
      · simp only [Fin.val_castSucc, Fin.val_succ] at boundary
        omega
      · exact Or.inr boundary
    have two : length = 2 := by omega
    rcases noBacktrack with notTwo | unequalEndpoints
    · exact (notTwo two).elim
    · have endpointEquality : vertex 0 = vertex (Fin.last length) := by
        have cases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
        rcases cases with ij | ij
        · have hi : i.castSucc = 0 := Fin.ext ij.1
          have hj : j.succ = Fin.last length := Fin.ext (by simpa [two] using congrArg Nat.succ ij.2)
          simpa only [hi, hj] using crossed.1
        · have hi : i.succ = Fin.last length := Fin.ext (by simpa [two] using congrArg Nat.succ ij.1)
          have hj : j.castSucc = 0 := Fin.ext ij.2
          simpa only [hi, hj] using crossed.2.symm
      exact (unequalEndpoints endpointEquality).elim

/-- Build a genuine original-bond path from a simple (or endpoint-closed)
adjacent vertex sequence. No arbitrary edge-count witness is inserted. -/
def section15PathOfAdjacent (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (length : ℕ) (vertex : Fin (length + 1) → M.Atom)
    (within : ∀ i, vertex i ∈ A)
    (adjacent : ∀ i : Fin length, M.BondAdjacent (vertex i.castSucc) (vertex i.succ))
    (simple : ∀ i j, vertex i = vertex j →
      i = j ∨ (i.val = 0 ∧ j.val = length) ∨ (j.val = 0 ∧ i.val = length))
    (noBacktrack : length ≠ 2 ∨ vertex 0 ≠ vertex (Fin.last length)) :
    M.Section15BondPath orientation A :=
  let bond := fun i => Classical.choose (exists_bond_for_adjacent orientation (adjacent i))
  let incident := fun i => Classical.choose_spec (exists_bond_for_adjacent orientation (adjacent i))
  { length := length
    vertex := vertex
    bond := bond
    within := within
    incident := incident
    noRepeatedBond := bonds_injective_of_simple_vertices vertex bond incident simple noBacktrack
    noRepeatedInterior := simple }

/-- SELECT2 excludes a short path outside its support regardless of whether
the endpoint atoms lie in the same selected component or in different ones. -/
theorem section15Select2Terminal_no_excursion (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (path : M.Section15BondPath orientation A)
    (first : path.first ∈ M.section15Select2Support family)
    (last : path.last ∈ M.section15Select2Support family)
    (short : path.length ≤ 4)
    (clean : Disjoint path.interior (M.section15Select2Support family)) :
    path.interior = ∅ := by
  obtain ⟨U, hU, firstIn⟩ := (M.mem_section15Select2Support family _).mp first
  obtain ⟨V, hV, lastIn⟩ := (M.mem_section15Select2Support family _).mp last
  by_cases same : U = V
  · subst V
    exact terminal.2 path U hU firstIn lastIn short clean
  · exact (terminal.1 ⟨U, hU, V, hV, same, path, firstIn, lastIn, short⟩).elim

/-- A source-length-two-to-four adjacent sequence outside the selected
support cannot join two support atoms, including an endpoint-closed cycle. -/
theorem section15Select2Terminal_no_adjacent_excursion (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (length : ℕ) (lower : 2 ≤ length) (upper : length ≤ 4)
    (vertex : Fin (length + 1) → M.Atom)
    (within : ∀ i, vertex i ∈ A)
    (adjacent : ∀ i : Fin length, M.BondAdjacent (vertex i.castSucc) (vertex i.succ))
    (simple : ∀ i j, vertex i = vertex j →
      i = j ∨ (i.val = 0 ∧ j.val = length) ∨ (j.val = 0 ∧ i.val = length))
    (noBacktrack : length ≠ 2 ∨ vertex 0 ≠ vertex (Fin.last length))
    (first : vertex 0 ∈ M.section15Select2Support family)
    (last : vertex (Fin.last length) ∈ M.section15Select2Support family)
    (fresh : ∀ i, 0 < i.val → i.val < length →
      vertex i ∉ M.section15Select2Support family) : False := by
  let path := M.section15PathOfAdjacent orientation A length vertex within adjacent simple noBacktrack
  have clean : Disjoint path.interior (M.section15Select2Support family) := by
    apply Finset.disjoint_left.mpr
    intro atom member selected
    obtain ⟨i, interior, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨_, positive, beforeLast⟩ := Finset.mem_filter.mp interior
    exact fresh i positive beforeLast selected
  have empty := M.section15Select2Terminal_no_excursion orientation A family terminal
    path first last upper clean
  have member : vertex ⟨1, by omega⟩ ∈ path.interior :=
    Finset.mem_image.mpr ⟨⟨1, by change 1 < length + 1; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < 1 ∧ 1 < length; omega⟩, rfl⟩
  rw [empty] at member
  exact Finset.notMem_empty _ member

/-- A surviving atom has at most one selected neighbor. The two-bond
excursion is genuine because its selected endpoints are assumed distinct
only for the contradiction. -/
theorem section15Select2Terminal_cut_neighbor_unique (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    {first middle last : M.Atom}
    (firstMem : first ∈ M.section15Select2Support family)
    (lastMem : last ∈ M.section15Select2Support family)
    (middleMem : middle ∈ A \ M.section15Select2Support family)
    (firstAdjacent : M.BondAdjacent first middle)
    (lastAdjacent : M.BondAdjacent last middle) : first = last := by
  by_contra different
  have firstA := inside firstMem
  have lastA := inside lastMem
  have lastBack : M.BondAdjacent middle last := lastAdjacent.symm
  obtain ⟨middleA, middleOutside⟩ := Finset.mem_sdiff.mp middleMem
  have firstNe : first ≠ middle := fun eq => middleOutside (eq ▸ firstMem)
  have lastNe : last ≠ middle := fun eq => middleOutside (eq ▸ lastMem)
  apply M.section15Select2Terminal_no_adjacent_excursion orientation A family terminal
    2 (by omega) (by omega) ![first, middle, last]
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> simp_all
  · intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all
  · exact Or.inr different
  · exact firstMem
  · exact lastMem
  · intro i positive beforeLast
    fin_cases i <;> simp_all

private theorem adjacent_ne_of_acyclic {M : RawIncidence}
    (acyclic : M.ParentAcyclic) {first last : M.Atom}
    (adjacent : M.BondAdjacent first last) : first ≠ last := by
  intro equal
  subst last
  rcases adjacent with parent | parent <;>
    exact acyclic first (Relation.TransGen.single parent)

/-- Two adjacent surviving atoms cannot both be adjacent to the selected
support: that would be a genuine length-three excursion or connection. -/
theorem section15Select2Terminal_no_adjacent_boundary (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    {first left right last : M.Atom}
    (firstMem : first ∈ M.section15Select2Support family)
    (lastMem : last ∈ M.section15Select2Support family)
    (leftMem : left ∈ A \ M.section15Select2Support family)
    (rightMem : right ∈ A \ M.section15Select2Support family)
    (firstAdjacent : M.BondAdjacent first left)
    (middleAdjacent : M.BondAdjacent left right)
    (lastAdjacent : M.BondAdjacent last right) : False := by
  have firstA := inside firstMem
  have lastA := inside lastMem
  have lastBack : M.BondAdjacent right last := lastAdjacent.symm
  obtain ⟨leftA, leftOutside⟩ := Finset.mem_sdiff.mp leftMem
  obtain ⟨rightA, rightOutside⟩ := Finset.mem_sdiff.mp rightMem
  have firstLeft : first ≠ left := fun eq => leftOutside (eq ▸ firstMem)
  have firstRight : first ≠ right := fun eq => rightOutside (eq ▸ firstMem)
  have lastLeft : last ≠ left := fun eq => leftOutside (eq ▸ lastMem)
  have lastRight : last ≠ right := fun eq => rightOutside (eq ▸ lastMem)
  have different := adjacent_ne_of_acyclic acyclic middleAdjacent
  apply M.section15Select2Terminal_no_adjacent_excursion orientation A family terminal
    3 (by omega) (by omega) ![first, left, right, last]
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> simp_all
  · intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all
  · exact Or.inl (by omega)
  · exact firstMem
  · exact lastMem
  · intro i positive beforeLast
    fin_cases i <;> simp_all

/-- Two distinct surviving boundary atoms cannot have a common surviving
neighbor: that would be the source's length-four excursion or connection. -/
theorem section15Select2Terminal_no_distance_two_boundary (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    {first left middle right last : M.Atom}
    (firstMem : first ∈ M.section15Select2Support family)
    (lastMem : last ∈ M.section15Select2Support family)
    (leftMem : left ∈ A \ M.section15Select2Support family)
    (middleMem : middle ∈ A \ M.section15Select2Support family)
    (rightMem : right ∈ A \ M.section15Select2Support family)
    (different : left ≠ right)
    (firstAdjacent : M.BondAdjacent first left)
    (leftAdjacent : M.BondAdjacent left middle)
    (rightAdjacent : M.BondAdjacent right middle)
    (lastAdjacent : M.BondAdjacent last right) : False := by
  have firstA := inside firstMem
  have lastA := inside lastMem
  have lastBack : M.BondAdjacent right last := lastAdjacent.symm
  have rightBack : M.BondAdjacent middle right := rightAdjacent.symm
  obtain ⟨leftA, leftOutside⟩ := Finset.mem_sdiff.mp leftMem
  obtain ⟨middleA, middleOutside⟩ := Finset.mem_sdiff.mp middleMem
  obtain ⟨rightA, rightOutside⟩ := Finset.mem_sdiff.mp rightMem
  have firstLeft : first ≠ left := fun eq => leftOutside (eq ▸ firstMem)
  have firstMiddle : first ≠ middle := fun eq => middleOutside (eq ▸ firstMem)
  have firstRight : first ≠ right := fun eq => rightOutside (eq ▸ firstMem)
  have lastLeft : last ≠ left := fun eq => leftOutside (eq ▸ lastMem)
  have lastMiddle : last ≠ middle := fun eq => middleOutside (eq ▸ lastMem)
  have lastRight : last ≠ right := fun eq => rightOutside (eq ▸ lastMem)
  have leftDifferent := adjacent_ne_of_acyclic acyclic leftAdjacent
  have rightDifferent := adjacent_ne_of_acyclic acyclic rightAdjacent
  apply M.section15Select2Terminal_no_adjacent_excursion orientation A family terminal
    4 (by omega) (by omega) ![first, left, middle, right, last]
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> simp_all
  · intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all
  · exact Or.inl (by omega)
  · exact firstMem
  · exact lastMem
  · intro i positive beforeLast
    fin_cases i <;> simp_all

end

end Boltzmann.Molecule.RawIncidence
