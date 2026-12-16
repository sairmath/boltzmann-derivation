module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeClassify
public import Boltzmann.Molecule.Cutting.Section15ExportDownNativeCellGain

/-!
# Section 15 DOWN exports: the (9.23) gaps of the legacy top block

Locked arXiv:2408.07818v3: printed page 178, proof of Proposition 6.3 assuming
Proposition 15.1, Case 2 ("first cut `Mℓ` as free, then cut it using
Proposition 15.1, then cut `M<ℓ` using DOWN"); Proposition 15.10(2) (printed
p. 185: "all {33B} molecules are good"); the lower gaps (9.23) of Proposition
9.3(2) (printed pp. 78–82).

The Chapter 15 DOWN word reads the leaves of the native tree of Proposition
15.1 as the legacy components `legacyLeaves base hN hC tree (root)` of the class
molecule, in a goodness context whose restriction is read on the native source
inside the native support (`base.reader z ∈ support`). This module carries the
full (9.23) `SeparatedAt` from the native leaves to the legacy components:

* `section15Export_separatedAt_symm`, `section15Export_separatedAt_of_pair`:
  `SeparatedAt` depends only on the pair of its two distinct atoms;
* `PieceMatch.section15Export_separatedAt`: `SeparatedAt` passes along a piece
  correspondence with a phase map, from a path-well-formed acyclic source (every
  port of a corresponding atom is the image of a port, and distinct ports of one
  atom have distinct edges);
* `legacyLeaves_separated`: if every `{33B}` leaf of the native tree is strong
  (`Section15ExportStrongB`) on the native support, then every `{33B}` legacy
  component of the block is separated at every point of the restriction;
* `allowedShape_not_thirtyThreeB`: the DOWN pieces `{2}`, `{3}`, `{4}`, `{33A}`
  are not `{33B}` components.

Nonclaims: no word, classification, count or estimate is assembled here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## `SeparatedAt` on a pair -/

/-- `SeparatedAt` is symmetric in its two atoms. -/
theorem section15Export_separatedAt_symm {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {F G : M.Atom} {state : Definition73AllEdgeRealAssociatedVariables d M}
    (sep : SeparatedAt M d epsilon F G state) : SeparatedAt M d epsilon G F state :=
  ⟨by rw [abs_sub_comm]; exact sep.1, fun atom which => sep.2 atom which.symm⟩

/-- `SeparatedAt` depends only on the pair of its two distinct atoms. -/
theorem section15Export_separatedAt_of_pair {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {F G x y : M.Atom} {state : Definition73AllEdgeRealAssociatedVariables d M}
    (different : F ≠ G) (pair : ({x, y} : Finset M.Atom) = {F, G})
    (sep : SeparatedAt M d epsilon F G state) : SeparatedAt M d epsilon x y state := by
  have xmem : x ∈ ({F, G} : Finset M.Atom) := by rw [← pair]; simp
  have ymem : y ∈ ({F, G} : Finset M.Atom) := by rw [← pair]; simp
  have Fmem : F ∈ ({x, y} : Finset M.Atom) := by rw [pair]; simp
  have Gmem : G ∈ ({x, y} : Finset M.Atom) := by rw [pair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at xmem ymem Fmem Gmem
  rcases xmem with rfl | rfl <;> rcases ymem with rfl | rfl
  · exact absurd (Gmem.elim id id) (Ne.symm different)
  · exact sep
  · exact section15Export_separatedAt_symm sep
  · exact absurd (Fmem.elim id id) different

/-! ## Along a piece correspondence -/

/-- **`SeparatedAt` along a piece correspondence with a phase map.** -/
theorem PieceMatch.section15Export_separatedAt {X Y : RawIncidence}
    {SX BX : Finset X.Atom} {SY BY : Finset Y.Atom} (P : PieceMatch X Y SX BX SY BY) {d : ℕ}
    {suppX : Set (Definition73AllEdgeRealAssociatedVariables d X)}
    {suppY : Set (Definition73AllEdgeRealAssociatedVariables d Y)}
    {Φ : Definition73AllEdgeRealAssociatedVariables d Y →
      Definition73AllEdgeRealAssociatedVariables d X}
    (H : P.PhaseMatch suppX suppY Φ) (hXpath : X.LinePathWellFormed)
    (hXacyclic : X.ParentAcyclic) {epsilon : ℝ} {m n : X.Atom} (hm : m ∈ BX) (hn : n ∈ BX)
    (z : Definition73AllEdgeRealAssociatedVariables d Y)
    (sep : SeparatedAt X d epsilon m n (Φ z)) :
    SeparatedAt Y d epsilon (P.atom m) (P.atom n) z := by
  refine ⟨?_, ?_⟩
  · rw [← H.time z m hm, ← H.time z n hn]
    exact sep.1
  · intro atom which edge edge' distinct incident incident'
    obtain ⟨a, ha, which', rfl⟩ : ∃ a, a ∈ BX ∧ (a = m ∨ a = n) ∧ atom = P.atom a := by
      rcases which with rfl | rfl
      · exact ⟨m, hm, Or.inl rfl, rfl⟩
      · exact ⟨n, hn, Or.inr rfl, rfl⟩
    obtain ⟨side, hside⟩ := incident
    obtain ⟨side', hside'⟩ := incident'
    obtain ⟨p', hp', -, hpe⟩ := (Y.edgeAtAtomOnSide_iff _ side edge).mp hside
    obtain ⟨q', hq', -, hqe⟩ := (Y.edgeAtAtomOnSide_iff _ side' edge').mp hside'
    obtain ⟨p, hpa, rfl⟩ := P.exists_port_at ha hp'
    obtain ⟨q, hqa, rfl⟩ := P.exists_port_at ha hq'
    have hpq : p ≠ q := by
      intro equal
      apply distinct
      rw [← hpe, ← hqe, equal]
    have edges : X.portEdge p ≠ X.portEdge q :=
      section15Export_portEdge_ne_of_ne hXpath hXacyclic hpq (hpa.trans hqa.symm)
    have gap := sep.2 a which' (X.portEdge p) (X.portEdge q) edges
      ⟨X.portSide p, (X.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, rfl, rfl⟩⟩
      ⟨X.portSide q, (X.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqa, rfl, rfl⟩⟩
    rw [H.phase z p (hpa ▸ ha), H.phase z q (hqa ▸ ha), hpe, hqe] at gap
    exact gap

/-! ## The legacy top block -/

section Block

variable {N data : MoleculeData} {T : Finset data.incidence.Atom} {d : ℕ}
  (base : BaseCorrespondence N data.incidence T) (hN : N.WellFormed) (hC : N.IsCMolecule)
  (hdata : data.WellFormed) (hfull : data.IsFull)

include hdata hfull in
/-- **The full (9.23) gaps of the legacy top block.** If every `{33B}` leaf of the
native tree is strong on the native support, and the restriction is read into
that support, then every `{33B}` legacy component of the block is separated at
every point of the restriction. -/
theorem legacyLeaves_separated (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
    {epsilon : ℝ} (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
    (strong : ∀ leaf ∈ tree.leaves, N.incidence.Section15ExportStrongB d epsilon support leaf)
    (restriction : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hsupp : ∀ z ∈ restriction, base.reader z ∈ support) :
    ∀ X ∈ legacyLeaves base hN hC tree (NativeRealizes.root N hN d), X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} → ∀ z ∈ restriction,
        SeparatedAt data.incidence d epsilon x y z := by
  intro X member shape x y carrier z hz
  have hM := hdata.linePathWellFormed
  have hacyclic := hdata.parentAcyclic
  have hreg := data.incidence.isRegular_of_isFull hfull
  rw [legacyLeaves_eq_flatMap] at member
  obtain ⟨ro, hro, hX⟩ := List.mem_flatMap.mp member
  have hXeq : X = base.legacyState ro.S ro.B := by
    unfold CutMolecule.optional at hX
    split_ifs at hX
    · exact absurd hX List.not_mem_nil
    · exact List.mem_singleton.mp hX
  subst hXeq
  have nativeShape :=
    (legacyState_isThirtyThreeB_iff base hN hC ro.realizes hM hacyclic hreg).mp shape
  have inTree : ro.output ∈ tree.leaves := by
    rw [← realizedLeaves_output hN hC tree (NativeRealizes.root N hN d)]
    exact List.mem_map_of_mem hro
  obtain ⟨m, n, different, pair, -⟩ := nativeShape.1
  have sep := strong ro.output inTree nativeShape m n pair (base.reader z) (hsupp z hz)
  have transferred := (legacyMatch base hN hC ro.realizes).section15Export_separatedAt
    (legacyMatch_phase base hN hC ro.realizes support restriction hsupp)
    ro.realizes.wellFormed.linePathWellFormed ro.realizes.wellFormed.parentAcyclic
    (Finset.mem_univ m) (Finset.mem_univ n) z sep
  have image := (legacyMatch base hN hC ro.realizes).image_pair pair
  refine section15Export_separatedAt_of_pair (fun equal => different
    ((legacyMatch base hN hC ro.realizes).atom_inj m (Finset.mem_univ m) n (Finset.mem_univ n)
      equal)) ?_ transferred
  rw [← carrier]
  exact image

end Block

/-! ## The DOWN pieces -/

/-- **A `{2}`, `{3}`, `{4}` or `{33A}` component is not a `{33B}` component.** -/
theorem allowedShape_not_thirtyThreeB {M : RawIncidence} {X : M.CutComponent}
    (shape : AllowedShape X) : ¬ X.IsThirtyThreeB := by
  rintro ⟨⟨m, n, different, pair, -⟩, notA⟩
  have single : ∀ a : M.Atom, X.atoms = {a} → False := by
    intro a atoms
    have hm : m ∈ X.atoms := by rw [pair]; simp
    have hn : n ∈ X.atoms := by rw [pair]; simp
    rw [atoms, Finset.mem_singleton] at hm hn
    exact different (hm.trans hn.symm)
  rcases shape with ⟨a, atoms, -⟩ | ⟨a, atoms, -⟩ | ⟨a, atoms, -⟩ | isA
  · exact single a atoms
  · exact single a atoms
  · exact single a atoms
  · exact notA isA

end

end Boltzmann.Estimates.Section15QuantitativeTree
