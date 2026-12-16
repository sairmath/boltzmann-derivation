module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutElementaryActual

/-!
# Literal singleton closure cuts on original carriers

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
An actually activated atom outside a transversal removed set has exactly
two remaining nonfixed ports, with its two fixed ports on the same side.
The input is the original two-bond activation, not a supplied degree or
output type. This local result does not assert that the printed global
lowest-first choice always picks an activated atom in a mixed upper/lower
closure; that ordering identification is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Inserting one actual two-bond activation preserves the transversal
decomposition, without changing any atom or bond identity. -/
def Section15TransversalWitness.insertActivated
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {n : M.Atom} (active : n ∈ M.section15XZero orientation A) :
    M.Section15TransversalWitness (insert n A) := by
  have outside := ((M.mem_section15XZero orientation A n).mp active).1
  have allChildren (upper : n ∈ w.plus) : ∀ q, M.Parent n q → q ∈ A := by
    have member : n ∈ M.section15XPlusZero orientation A := by
      rw [M.section15XPlusZero_eq orientation w]
      exact Finset.mem_inter.mpr ⟨active, upper⟩
    exact fun _ parent => M.section15TwoChildrenIn_all_children orientation top bottom
      (Finset.mem_filter.mp member).2.2 parent
  have allParents (lower : n ∈ w.minus) : ∀ q, M.Parent q n → q ∈ A := by
    have member : n ∈ M.section15XMinusZero orientation A := by
      rw [M.section15XMinusZero_eq orientation w]
      exact Finset.mem_inter.mpr ⟨active, lower⟩
    exact fun _ parent => M.section15TwoParentsIn_all_parents orientation top bottom
      (Finset.mem_filter.mp member).2.2 parent
  refine ⟨w.plus \ {n}, w.minus \ {n}, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun _ upper lower =>
      Finset.disjoint_left.mp w.disjoint (Finset.mem_sdiff.mp upper).1
        (Finset.mem_sdiff.mp lower).1)
  · ext q
    have cover : q ∈ w.plus ∨ q ∈ w.minus ↔ q ∉ A := by
      rw [← Finset.mem_union, w.cover]
      simp
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_univ, true_and, Finset.mem_insert]
    tauto
  · intro a lower b above parent
    obtain ⟨aLower, aNot⟩ := Finset.mem_sdiff.mp lower
    rcases Finset.mem_union.mp above with base | upper
    · rcases Finset.mem_insert.mp base with rfl | old
      · rcases w.mem_plus_or_minus outside with nUpper | nLower
        · exact w.minus_not_parent a aLower _ (Finset.mem_union_right _ nUpper) parent
        · exact w.minus_not_mem aLower (allParents nLower a parent)
      · exact w.minus_not_parent a aLower b (Finset.mem_union_left _ old) parent
    · exact w.minus_not_parent a aLower b
        (Finset.mem_union_right _ (Finset.mem_sdiff.mp upper).1) parent
  · intro a base b upper parent
    obtain ⟨bUpper, _⟩ := Finset.mem_sdiff.mp upper
    rcases Finset.mem_insert.mp base with rfl | old
    · rcases w.mem_plus_or_minus outside with nUpper | nLower
      · exact w.plus_not_mem bUpper (allChildren nUpper b parent)
      · exact w.minus_not_parent a nLower b (Finset.mem_union_right _ bUpper) parent
    · exact w.base_not_parent a old b bUpper parent

/-- An activated closure singleton is genuinely a two-molecule on the
current complement of the removed transversal, including same-side ends. -/
theorem section15ClosureCut_pieceIsTwo
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {n : M.Atom} (active : n ∈ M.section15XZero orientation A) :
    M.degreeIn (Finset.univ \ A) n = 2 ∧ M.PieceIsTwo (Finset.univ \ A) {n} := by
  obtain ⟨outside, two⟩ := (M.mem_section15XZero orientation A n).mp active
  have nS : n ∈ Finset.univ \ A := by simp [outside]
  have upper := M.section15GrowthCut_two_bonds_degree_le_two orientation allC top bottom
    (S := Finset.univ \ A)
    (Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old)) two
  have original (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp full _
  rcases w.mem_plus_or_minus outside with plus | minus
  · have noTop : M.NoCTopFixedEndIn (Finset.univ \ A) (w.plus \ A) :=
      M.section15Trans_noTop_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha b hb => w.base_not_parent a ha b (Finset.mem_sdiff.mp hb).1)
    have inPart : n ∈ w.plus \ A := Finset.mem_sdiff.mpr ⟨plus, outside⟩
    have lower := M.toy_two_le_degree_noTop_at allC top noTop inPart
    have degree : M.degreeIn (Finset.univ \ A) n = 2 := by omega
    refine ⟨degree, n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic
      (M.isRegular_of_isCMolecule allC) nS degree ?_⟩
    intro _
    refine ⟨.bottom, ?_⟩
    intro p atAtom fixed
    cases side : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (noTop p (atAtom ▸ inPart) (allC _) side fixed)
  · have noBottom : M.NoCBottomFixedEndIn (Finset.univ \ A) (w.minus \ A) :=
      M.section15Trans_noBottom_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha b hb => w.minus_not_parent b (Finset.mem_sdiff.mp hb).1 a
          (Finset.mem_union_left _ ha))
    have inPart : n ∈ w.minus \ A := Finset.mem_sdiff.mpr ⟨minus, outside⟩
    have lower := M.toy_two_le_degree_noBottom_at allC bottom noBottom inPart
    have degree : M.degreeIn (Finset.univ \ A) n = 2 := by omega
    refine ⟨degree, n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic
      (M.isRegular_of_isCMolecule allC) nS degree ?_⟩
    intro _
    refine ⟨.top, ?_⟩
    intro p atAtom fixed
    cases side : M.portSide p with
    | top => rfl
    | bottom => exact False.elim (noBottom p (atAtom ▸ inPart) (allC _) side fixed)

end
end Boltzmann.Molecule.RawIncidence
