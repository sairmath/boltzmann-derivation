module

public import Boltzmann.Molecule.Section15Transversal
public import Boltzmann.Molecule.Cutting.SegmentCount
public import Boltzmann.Molecule.Cutting.CutSingle
public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# Definition 15.3: distinct attaching bonds and distinct target atoms

Locked source: arXiv:2408.07818v3, Definition 15.3, printed page 180,
and Proposition 15.4(2), printed pages 180--181. The source says that two
bonds connect an outside atom to two atoms in the selected set. The raw
`Section15TwoBondsTo` predicate retains distinct bond identities and permits
parallel bonds; outside the explicit no-two-ov-segments setting it is a
multigraph extension, not an assertion that distinct far endpoints follow.

Here the existing structural `NoTwoOvSegments` premise, together with the
all-C condition, proves that the two far endpoints are distinct. Conversely,
two distinct adjacent selected atoms require distinct actual bond witnesses.
Thus the existing raw predicate is source-exact in that stated setting.
Fullness and transversality are not needed for this local equivalence. This
file does not assert that every physical or full C molecule satisfies the
source no-two-ov-segments premise; that source attachment remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Each orientation-selected endpoint belongs to the literal edge's
maximal ov-segment. No endpoint injectivity is assumed. -/
theorem section15_bond_endpoints_mem_segmentAtoms
    (orientation : M.BondOrientationWellFormed) (e : M.BondEdge) :
    orientation.parentAtom e ∈ M.segmentAtoms e.val ∧
      orientation.childAtom e ∈ M.segmentAtoms e.val := by
  have endpoint (side : Side) :
      M.portAtom (orientation.portOnSide e side) ∈ M.segmentAtoms e.val := by
    simpa only [orientation.portEdge_portOnSide] using
      M.portAtom_mem_segmentAtoms (orientation.portOnSide e side)
  exact ⟨endpoint .bottom, endpoint .top⟩

/-- Two different original bonds cannot join the same two distinct atoms
under the explicit source structural premise, regardless of orientation. -/
theorem section15_bond_eq_of_unordered_endpoints
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) {e f : M.BondEdge} {n a : M.Atom}
    (distinct : n ≠ a)
    (first : (orientation.parentAtom e = n ∧ orientation.childAtom e = a) ∨
      (orientation.childAtom e = n ∧ orientation.parentAtom e = a))
    (second : (orientation.parentAtom f = n ∧ orientation.childAtom f = a) ∨
      (orientation.childAtom f = n ∧ orientation.parentAtom f = a)) : e = f := by
  have endpoints (g : M.BondEdge)
      (pair : (orientation.parentAtom g = n ∧ orientation.childAtom g = a) ∨
        (orientation.childAtom g = n ∧ orientation.parentAtom g = a)) :
      n ∈ M.segmentAtoms g.val ∧ a ∈ M.segmentAtoms g.val := by
    have actual := M.section15_bond_endpoints_mem_segmentAtoms orientation g
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact actual
    · exact actual.symm
  have he := endpoints e first
  have hf := endpoints f second
  exact Subtype.ext ((M.toy_sameMaximalOvSegment_iff allC).mp
    (noTwo n a distinct e.val f.val he.1 he.2 hf.1 hf.2))

/-- Distinct attaching bonds to an outside atom have distinct actual far
endpoints. This is the exact missing endpoint fact, not an extra definition. -/
theorem section15_attaching_bonds_far_endpoints_ne
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom} {n a b : M.Atom}
    (outside : n ∉ A) (inA : a ∈ A) {e f : M.BondEdge} (different : e ≠ f)
    (first : (orientation.parentAtom e = n ∧ orientation.childAtom e = a) ∨
      (orientation.childAtom e = n ∧ orientation.parentAtom e = a))
    (second : (orientation.parentAtom f = n ∧ orientation.childAtom f = b) ∨
      (orientation.childAtom f = n ∧ orientation.parentAtom f = b)) : a ≠ b := by
  intro same
  subst b
  exact different (M.section15_bond_eq_of_unordered_endpoints orientation allC noTwo
    (fun same : n = a => outside (same.symm ▸ inA)) first second)

/-- Adjacency has an actual bond identity and its exact two endpoints. -/
theorem section15_bondAdjacent_iff_exists_endpoints
    (orientation : M.BondOrientationWellFormed) (n a : M.Atom) :
    M.BondAdjacent n a ↔ ∃ e : M.BondEdge,
      (orientation.parentAtom e = n ∧ orientation.childAtom e = a) ∨
        (orientation.childAtom e = n ∧ orientation.parentAtom e = a) := by
  constructor
  · rintro (parent | child)
    · obtain ⟨e, hn, ha⟩ := (orientation.parent_iff_exists_bondEdge n a).mp parent
      exact ⟨e, Or.inl ⟨hn.symm, ha.symm⟩⟩
    · obtain ⟨e, ha, hn⟩ := (orientation.parent_iff_exists_bondEdge a n).mp child
      exact ⟨e, Or.inr ⟨hn.symm, ha.symm⟩⟩
  · rintro ⟨e, first | second⟩
    · exact Or.inl ((orientation.parent_iff_exists_bondEdge n a).mpr
        ⟨e, first.1.symm, first.2.symm⟩)
    · exact Or.inr ((orientation.parent_iff_exists_bondEdge a n).mpr
        ⟨e, second.2.symm, second.1.symm⟩)

/-- The raw two-bond activation agrees with the source's two distinct
adjacent target atoms under the explicit source structural premise. -/
theorem section15TwoBondsTo_iff_two_distinct_adjacent
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom} {n : M.Atom}
    (outside : n ∉ A) :
    M.Section15TwoBondsTo orientation A n ↔
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ M.BondAdjacent n a ∧ M.BondAdjacent n b := by
  have far (e : M.BondEdge) (toA : M.Section15BondTo orientation A n e) :
      ∃ a ∈ A, (orientation.parentAtom e = n ∧ orientation.childAtom e = a) ∨
        (orientation.childAtom e = n ∧ orientation.parentAtom e = a) := by
    rcases toA with ⟨hn, ha⟩ | ⟨hn, ha⟩
    · exact ⟨_, ha, Or.inl ⟨hn, rfl⟩⟩
    · exact ⟨_, ha, Or.inr ⟨hn, rfl⟩⟩
  constructor
  · rintro ⟨e, f, different, he, hf⟩
    obtain ⟨a, ha, first⟩ := far e he
    obtain ⟨b, hb, second⟩ := far f hf
    exact ⟨a, ha, b, hb,
      M.section15_attaching_bonds_far_endpoints_ne orientation allC noTwo outside ha different first second,
      (M.section15_bondAdjacent_iff_exists_endpoints orientation n a).mpr ⟨e, first⟩,
      (M.section15_bondAdjacent_iff_exists_endpoints orientation n b).mpr ⟨f, second⟩⟩
  · rintro ⟨a, ha, b, hb, distinct, hna, hnb⟩
    obtain ⟨e, first⟩ := (M.section15_bondAdjacent_iff_exists_endpoints orientation n a).mp hna
    obtain ⟨f, second⟩ := (M.section15_bondAdjacent_iff_exists_endpoints orientation n b).mp hnb
    have different : e ≠ f := by
      intro same
      subst f
      rcases first with ⟨hen, hea⟩ | ⟨hen, hea⟩ <;>
        rcases second with ⟨hfn, hfb⟩ | ⟨hfn, hfb⟩
      · exact distinct (hea.symm.trans hfb)
      · exact outside ((hfn.symm.trans hea) ▸ ha)
      · exact outside ((hfn.symm.trans hea) ▸ ha)
      · exact distinct (hea.symm.trans hfb)
    refine ⟨e, f, different, ?_, ?_⟩
    · rcases first with ⟨hn, h⟩ | ⟨hn, h⟩
      · exact Or.inl ⟨hn, h ▸ ha⟩
      · exact Or.inr ⟨hn, h ▸ ha⟩
    · rcases second with ⟨hn, h⟩ | ⟨hn, h⟩
      · exact Or.inl ⟨hn, h ▸ hb⟩
      · exact Or.inr ⟨hn, h ▸ hb⟩

/-- Definition 15.3's initial set with explicitly distinct original far
endpoints. The ambient no-two premise is not inferred from fullness. -/
theorem mem_section15XZero_iff_two_distinct_adjacent
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) (n : M.Atom) :
    n ∈ M.section15XZero orientation A ↔ n ∉ A ∧
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ M.BondAdjacent n a ∧ M.BondAdjacent n b := by
  rw [M.mem_section15XZero]
  exact and_congr_right fun outside =>
    M.section15TwoBondsTo_iff_two_distinct_adjacent orientation allC noTwo outside

/-- At a later stage an already selected atom is retained. For a genuinely
new atom it lies outside the full previous target, so the same distinct-
endpoint equivalence applies without treating an arbitrary loop as a new bond. -/
theorem mem_section15XStage_succ_iff_two_distinct_adjacent
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) (q : ℕ) (n : M.Atom) :
    n ∈ M.section15XStage orientation A (q + 1) ↔ n ∉ A ∧
      (n ∈ M.section15XStage orientation A q ∨
        ∃ a ∈ M.section15XStage orientation A q ∪ A,
          ∃ b ∈ M.section15XStage orientation A q ∪ A,
            a ≠ b ∧ M.BondAdjacent n a ∧ M.BondAdjacent n b) := by
  rw [M.mem_section15XStage_succ]
  apply and_congr_right
  intro outside
  by_cases previous : n ∈ M.section15XStage orientation A q
  · simp only [previous, true_or]
  · have outsideTarget : n ∉ M.section15XStage orientation A q ∪ A := by
      simpa only [Finset.mem_union, not_or] using And.intro previous outside
    simp only [previous, false_or]
    exact M.section15TwoBondsTo_iff_two_distinct_adjacent orientation allC noTwo outsideTarget

/-- The source-facing two-target-atom predicate. The two targets are
distinct original atoms; adjacency itself is witnessed by actual bonds. -/
def Section15SourceTwoAtomsTo (M : RawIncidence) (A : Finset M.Atom) (n : M.Atom) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ M.BondAdjacent n a ∧ M.BondAdjacent n b

/-- Literal Definition 15.3 initial set, using two distinct target atoms.
No no-two-ov-segments assumption is built into this definition. -/
def section15SourceXZero (M : RawIncidence) (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => n ∉ A ∧ M.Section15SourceTwoAtomsTo A n

/-- Literal Definition 15.3 iteration, using the previous source-facing
stage itself, not the bond-based stage as an input. -/
def section15SourceXStage (M : RawIncidence) (A : Finset M.Atom) : ℕ → Finset M.Atom
  | 0 => M.section15SourceXZero A
  | q + 1 => Finset.univ.filter fun n => n ∉ A ∧
      (n ∈ M.section15SourceXStage A q ∨
        M.Section15SourceTwoAtomsTo (M.section15SourceXStage A q ∪ A) n)

/-- Literal union of the source-facing finite stages. -/
def section15SourceX (M : RawIncidence) (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => ∃ q, n ∈ M.section15SourceXStage A q

@[simp] theorem mem_section15SourceXZero (A : Finset M.Atom) (n : M.Atom) :
    n ∈ M.section15SourceXZero A ↔ n ∉ A ∧ M.Section15SourceTwoAtomsTo A n := by
  simp only [section15SourceXZero, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_section15SourceXStage_succ (A : Finset M.Atom) (q : ℕ) (n : M.Atom) :
    n ∈ M.section15SourceXStage A (q + 1) ↔ n ∉ A ∧
      (n ∈ M.section15SourceXStage A q ∨
        M.Section15SourceTwoAtomsTo (M.section15SourceXStage A q ∪ A) n) := by
  simp only [section15SourceXStage, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_section15SourceX (A : Finset M.Atom) (n : M.Atom) :
    n ∈ M.section15SourceX A ↔ ∃ q, n ∈ M.section15SourceXStage A q := by
  simp only [section15SourceX, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The two independently defined initial carriers agree under the stated
source structural input. No physical admissibility implication is asserted. -/
theorem section15SourceXZero_eq
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) :
    M.section15SourceXZero A = M.section15XZero orientation A := by
  ext n
  rw [M.mem_section15SourceXZero,
    M.mem_section15XZero_iff_two_distinct_adjacent orientation allC noTwo]
  rfl

/-- Source and raw multigraph stages agree at every finite index under the
explicit structural premise. Already-present vertices are kept identically. -/
theorem section15SourceXStage_eq
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) (q : ℕ) :
    M.section15SourceXStage A q = M.section15XStage orientation A q := by
  induction q with
  | zero => exact M.section15SourceXZero_eq orientation allC noTwo A
  | succ q ih =>
      ext n
      rw [M.mem_section15SourceXStage_succ,
        M.mem_section15XStage_succ_iff_two_distinct_adjacent orientation allC noTwo, ih]
      rfl

/-- The actual full source closure equals the previously constructed raw
bond-identity closure under the explicit structural premise. -/
theorem section15SourceX_eq
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) :
    M.section15SourceX A = M.section15X orientation A := by
  ext n
  rw [M.mem_section15SourceX, M.mem_section15X]
  exact exists_congr fun q => by
    rw [M.section15SourceXStage_eq orientation allC noTwo]

end

end Boltzmann.Molecule.RawIncidence
