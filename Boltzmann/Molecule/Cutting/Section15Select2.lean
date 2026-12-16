module

public import Boltzmann.Molecule.RecollisionMultigraph
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Section 15: literal-bond SELECT2 paths and finite clean executions

Locked source: arXiv:2408.07818v3, Definition 15.7, printed pages 182--183.
Paths retain original bond identities. In particular a closed excursion may
use parallel bonds, but may not traverse the same bond twice. Only its two
endpoints may coincide. The initial family consists of the actual bond
components of `Z union Y`.

The legal-step relation below is the clean-interior refinement of the
printed choices: merging paths are shortest between their chosen sets and
their interiors avoid every currently selected set. Excursions have fresh,
nonempty interiors. The latter excludes the tacit no-op interpretation of
Definition 15.7(3), which would not terminate. Excursion steps have lower
priority than eligible merge steps.

This module constructs finite executions and proves preservation of the
original seed. Its terminal predicate is EXPLICITLY the clean-step terminal
predicate. `Section15Select2Complete` proves equivalence with the full source
short-path stopping condition, and `Section15Select2Connected` proves
connectedness of every current set. Neither properness nor the circuit-rank
size estimate of Proposition 15.8 is assumed in a record or claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A path with actual bond identities, allowing only the two endpoints
to repeat. Edge injectivity distinguishes a closed excursion from immediate
backtracking along one bond. -/
structure Section15BondPath (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) where
  length : ℕ
  vertex : Fin (length + 1) → M.Atom
  bond : Fin length → M.BondEdge
  within : ∀ i, vertex i ∈ A
  incident : ∀ i,
    (orientation.parentAtom (bond i) = vertex i.castSucc ∧
      orientation.childAtom (bond i) = vertex i.succ) ∨
    (orientation.parentAtom (bond i) = vertex i.succ ∧
      orientation.childAtom (bond i) = vertex i.castSucc)
  noRepeatedBond : Function.Injective bond
  noRepeatedInterior : ∀ i j, vertex i = vertex j →
    i = j ∨ (i.val = 0 ∧ j.val = length) ∨
      (j.val = 0 ∧ i.val = length)

namespace Section15BondPath

variable {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
  {A : Finset M.Atom}

/-- First original atom of the path. -/
def first (p : M.Section15BondPath orientation A) : M.Atom := p.vertex 0

/-- Last original atom of the path. -/
def last (p : M.Section15BondPath orientation A) : M.Atom :=
  p.vertex (Fin.last p.length)

/-- Exactly the intermediate original atoms, excluding both endpoints. -/
def interior (p : M.Section15BondPath orientation A) : Finset M.Atom :=
  (Finset.univ.filter fun i : Fin (p.length + 1) =>
    0 < i.val ∧ i.val < p.length).image p.vertex

theorem interior_subset (p : M.Section15BondPath orientation A) :
    p.interior ⊆ A := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact p.within i

/-- A source path of length at most four adds at most three intermediate
atoms. The estimate is about the actual atom image of the path. -/
theorem interior_card_le_three (p : M.Section15BondPath orientation A)
    (short : p.length ≤ 4) : p.interior.card ≤ 3 := by
  have positions : (Finset.univ.filter fun i : Fin (p.length + 1) =>
      0 < i.val ∧ i.val < p.length) = Finset.Ioo 0 (Fin.last p.length) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
    rfl
  have bound := Finset.card_image_le
    (f := p.vertex) (s := Finset.Ioo 0 (Fin.last p.length))
  rw [Fin.card_Ioo] at bound
  simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero] at bound
  unfold interior
  rw [positions]
  omega

/-- The chosen path has shortest length among literal-bond paths between
the chosen sets. No simple-graph cycle identification is used. -/
def IsShortestBetween (p : M.Section15BondPath orientation A)
    (U V : Finset M.Atom) : Prop :=
  p.first ∈ U ∧ p.last ∈ V ∧
    ∀ q : M.Section15BondPath orientation A,
      q.first ∈ U → q.last ∈ V → p.length ≤ q.length

end Section15BondPath

/-- The finite family of currently selected atom sets. -/
abbrev Section15Select2Family (M : RawIncidence) := Finset (Finset M.Atom)

/-- Original selected atoms, independent of any enumeration of the family. -/
def section15Select2Support (M : RawIncidence)
    (family : M.Section15Select2Family) : Finset M.Atom :=
  family.biUnion id

@[simp] theorem mem_section15Select2Support (M : RawIncidence)
    (family : M.Section15Select2Family) (a : M.Atom) :
    a ∈ M.section15Select2Support family ↔ ∃ U ∈ family, a ∈ U := by
  simp [section15Select2Support]

/-- The actual component of a seed atom, retaining the source component
quotient instead of substituting numerical component labels. -/
def section15Select2SeedComponent (M : RawIncidence) (seed : Finset M.Atom)
    (a : M.AtomIn seed) : Finset M.Atom :=
  seed.filter fun b => ∃ hb : b ∈ seed,
    M.atomBondComponent seed ⟨b, hb⟩ = M.atomBondComponent seed a

/-- Definition 15.7(1): the components of the literal union `Z union Y`. -/
def section15Select2Initial (M : RawIncidence) (seed : Finset M.Atom) :
    M.Section15Select2Family :=
  Finset.univ.image (M.section15Select2SeedComponent seed)

theorem section15Select2Initial_support (M : RawIncidence)
    (seed : Finset M.Atom) :
    M.section15Select2Support (M.section15Select2Initial seed) = seed := by
  ext b
  simp only [mem_section15Select2Support]
  constructor
  · rintro ⟨U, hU, hb⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
    exact (Finset.mem_filter.mp hb).1
  · intro hb
    refine ⟨M.section15Select2SeedComponent seed ⟨b, hb⟩,
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, hb, rfl⟩

/-- Each actual seed component is nonempty. -/
theorem section15Select2Initial_nonempty_member (M : RawIncidence)
    (seed : Finset M.Atom) {U : Finset M.Atom}
    (hU : U ∈ M.section15Select2Initial seed) : U.Nonempty := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
  exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, rfl⟩⟩

/-- Distinct initial sets really are disjoint actual bond components. -/
theorem section15Select2Initial_pairwise_disjoint (M : RawIncidence)
    (seed : Finset M.Atom) :
    (↑(M.section15Select2Initial seed) : Set (Finset M.Atom)).Pairwise Disjoint := by
  intro U hU V hV hne
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hV
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, hx, hxa⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy, hxb⟩ := Finset.mem_filter.mp hy
  have hab : M.atomBondComponent seed a = M.atomBondComponent seed b :=
    hxa.symm.trans hxb
  apply hne
  ext c
  simp only [section15Select2SeedComponent, Finset.mem_filter, hab]

/-- Membership in a current set puts an atom in the selected support. -/
theorem section15Select2_member_subset_support (M : RawIncidence)
    {family : M.Section15Select2Family} {U : Finset M.Atom}
    (hU : U ∈ family) : U ⊆ M.section15Select2Support family := by
  intro a ha
  exact (M.mem_section15Select2Support family a).mpr ⟨U, hU, ha⟩

/-- Updating the chosen pair, without changing any other current set. -/
def section15Select2Merge (M : RawIncidence)
    (family : M.Section15Select2Family) (U V fresh : Finset M.Atom) :
    M.Section15Select2Family :=
  insert (U ∪ V ∪ fresh) ((family.erase U).erase V)

/-- Updating the chosen single set by a fresh excursion. -/
def section15Select2Excursion (M : RawIncidence)
    (family : M.Section15Select2Family) (U fresh : Finset M.Atom) :
    M.Section15Select2Family := insert (U ∪ fresh) (family.erase U)

theorem section15Select2Merge_support (M : RawIncidence)
    (family : M.Section15Select2Family) {U V fresh : Finset M.Atom}
    (hU : U ∈ family) (hV : V ∈ family) :
    M.section15Select2Support (M.section15Select2Merge family U V fresh) =
      M.section15Select2Support family ∪ fresh := by
  ext a
  simp only [mem_section15Select2Support, section15Select2Merge,
    Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro ⟨W, rfl | ⟨_, _, hW⟩, ha⟩
    · simp only [Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact Or.inl ⟨U, hU, ha⟩
      · exact Or.inl ⟨V, hV, ha⟩
      · exact Or.inr ha
    · exact Or.inl ⟨W, hW, ha⟩
  · rintro (⟨W, hW, ha⟩ | ha)
    · by_cases hu : W = U
      · subst W
        exact ⟨U ∪ V ∪ fresh, Or.inl rfl,
          Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))⟩
      · by_cases hv : W = V
        · subst W
          exact ⟨U ∪ V ∪ fresh, Or.inl rfl,
            Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))⟩
        · exact ⟨W, Or.inr ⟨hv, hu, hW⟩, ha⟩
    · exact ⟨U ∪ V ∪ fresh, Or.inl rfl, Finset.mem_union.mpr (Or.inr ha)⟩

theorem section15Select2Excursion_support (M : RawIncidence)
    (family : M.Section15Select2Family) {U fresh : Finset M.Atom}
    (hU : U ∈ family) :
    M.section15Select2Support (M.section15Select2Excursion family U fresh) =
      M.section15Select2Support family ∪ fresh := by
  ext a
  simp only [mem_section15Select2Support, section15Select2Excursion,
    Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro ⟨W, rfl | ⟨_, hW⟩, ha⟩
    · simp only [Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact Or.inl ⟨U, hU, ha⟩
      · exact Or.inr ha
    · exact Or.inl ⟨W, hW, ha⟩
  · rintro (⟨W, hW, ha⟩ | ha)
    · by_cases hu : W = U
      · subst W
        exact ⟨U ∪ fresh, Or.inl rfl, Finset.mem_union.mpr (Or.inl ha)⟩
      · exact ⟨W, Or.inr ⟨hu, hW⟩, ha⟩
    · exact ⟨U ∪ fresh, Or.inl rfl, Finset.mem_union.mpr (Or.inr ha)⟩

/-- Definition 15.7(2), restricted to clean shortest-path choices. -/
inductive Section15Select2MergeStep (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.Section15Select2Family → M.Section15Select2Family → Prop
  | merge {family : M.Section15Select2Family} {U V : Finset M.Atom}
      (path : M.Section15BondPath orientation A)
      (hU : U ∈ family) (hV : V ∈ family) (hne : U ≠ V)
      (shortest : path.IsShortestBetween U V) (short : path.length ≤ 4)
      (clean : Disjoint path.interior (M.section15Select2Support family)) :
      Section15Select2MergeStep M orientation A family
        (M.section15Select2Merge family U V path.interior)

/-- Legal clean SELECT2 choices, retaining the priority of merging before
adding a same-set excursion. No rank or terminal conclusion is a field. -/
inductive Section15Select2Step (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.Section15Select2Family → M.Section15Select2Family → Prop
  | merge {family next : M.Section15Select2Family}
      (step : M.Section15Select2MergeStep orientation A family next) :
      Section15Select2Step M orientation A family next
  | excursion {family : M.Section15Select2Family} {U : Finset M.Atom}
      (path : M.Section15BondPath orientation A) (hU : U ∈ family)
      (first : path.first ∈ U) (last : path.last ∈ U)
      (short : path.length ≤ 4) (fresh : path.interior.Nonempty)
      (clean : Disjoint path.interior (M.section15Select2Support family))
      (priority : ∀ next, ¬ M.Section15Select2MergeStep orientation A family next) :
      Section15Select2Step M orientation A family
        (M.section15Select2Excursion family U path.interior)

/-- The selected support never shrinks in a legal clean step. -/
theorem Section15Select2Step.support_mono
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next) :
    M.section15Select2Support family ⊆ M.section15Select2Support next := by
  cases step with
  | merge step =>
      cases step with
      | merge path hU hV _ _ _ _ =>
          rw [M.section15Select2Merge_support family hU hV]
          exact Finset.subset_union_left
  | excursion path hU _ _ _ _ _ _ =>
      rw [M.section15Select2Excursion_support family hU]
      exact Finset.subset_union_left

/-- Every intermediate selected atom remains in the original ambient set. -/
theorem Section15Select2Step.support_subset
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next)
    (h : M.section15Select2Support family ⊆ A) :
    M.section15Select2Support next ⊆ A := by
  cases step with
  | merge step =>
      cases step with
      | merge path hU hV _ _ _ _ =>
          rw [M.section15Select2Merge_support family hU hV]
          exact Finset.union_subset h path.interior_subset
  | excursion path hU _ _ _ _ _ _ =>
      rw [M.section15Select2Excursion_support family hU]
      exact Finset.union_subset h path.interior_subset

/-- Each source step adds at most three actual atoms. This is not the
global `10 (|Y| + |Z| + rho(A))` estimate: its step count still needs the
multigraph circuit-rank argument. -/
theorem Section15Select2Step.support_card_le
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next) :
    (M.section15Select2Support next).card ≤
      (M.section15Select2Support family).card + 3 := by
  cases step with
  | merge step =>
      cases step with
      | merge path hU hV _ _ short _ =>
          rw [M.section15Select2Merge_support family hU hV]
          exact (Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (path.interior_card_le_three short) _)
  | excursion path hU _ _ short _ _ _ =>
      rw [M.section15Select2Excursion_support family hU]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (path.interior_card_le_three short) _)

private theorem section15Select2Merge_pairwise_disjoint (M : RawIncidence)
    {family : M.Section15Select2Family} {U V fresh : Finset M.Atom}
    (hfamily : (↑family : Set (Finset M.Atom)).Pairwise Disjoint)
    (hU : U ∈ family) (hV : V ∈ family)
    (hclean : Disjoint fresh (M.section15Select2Support family)) :
    (↑(M.section15Select2Merge family U V fresh) :
      Set (Finset M.Atom)).Pairwise Disjoint := by
  have hnew : ∀ W ∈ (family.erase U).erase V, Disjoint (U ∪ V ∪ fresh) W := by
    intro W hW
    obtain ⟨hWV, hWU, hW⟩ := Finset.mem_erase.mp hW |>.imp_right Finset.mem_erase.mp
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨hfamily hU hW hWU.symm, hfamily hV hW hWV.symm⟩,
        hclean.mono_right (M.section15Select2_member_subset_support hW)⟩
  intro W hW T hT hne
  rcases Finset.mem_insert.mp hW with rfl | hW
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (hne rfl).elim
    · exact hnew T hT
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (hnew W hW).symm
    · exact hfamily (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT)) hne

private theorem section15Select2Excursion_pairwise_disjoint (M : RawIncidence)
    {family : M.Section15Select2Family} {U fresh : Finset M.Atom}
    (hfamily : (↑family : Set (Finset M.Atom)).Pairwise Disjoint)
    (hU : U ∈ family)
    (hclean : Disjoint fresh (M.section15Select2Support family)) :
    (↑(M.section15Select2Excursion family U fresh) :
      Set (Finset M.Atom)).Pairwise Disjoint := by
  have hnew : ∀ W ∈ family.erase U, Disjoint (U ∪ fresh) W := by
    intro W hW
    obtain ⟨hWU, hW⟩ := Finset.mem_erase.mp hW
    exact Finset.disjoint_union_left.mpr
      ⟨hfamily hU hW hWU.symm,
        hclean.mono_right (M.section15Select2_member_subset_support hW)⟩
  intro W hW T hT hne
  rcases Finset.mem_insert.mp hW with rfl | hW
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (hne rfl).elim
    · exact hnew T hT
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (hnew W hW).symm
    · exact hfamily (Finset.mem_of_mem_erase hW) (Finset.mem_of_mem_erase hT) hne

/-- The clean choice prevents overlapping current sets, including when a
short path could otherwise pass through a third current component. -/
theorem Section15Select2Step.pairwise_disjoint
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next)
    (h : (↑family : Set (Finset M.Atom)).Pairwise Disjoint) :
    (↑next : Set (Finset M.Atom)).Pairwise Disjoint := by
  cases step with
  | merge step =>
      cases step with
      | merge _ hU hV _ _ _ clean =>
          exact M.section15Select2Merge_pairwise_disjoint h hU hV clean
  | excursion _ hU _ _ _ _ clean _ =>
      exact M.section15Select2Excursion_pairwise_disjoint h hU clean

/-- A termination measure only, not the circuit-rank potential used in
Proposition 15.8. -/
def section15Select2Measure (M : RawIncidence) (A : Finset M.Atom)
    (family : M.Section15Select2Family) : ℕ :=
  (A \ M.section15Select2Support family).card + family.card

private theorem section15Select2Merge_card_lt (M : RawIncidence)
    {family : M.Section15Select2Family} {U V fresh : Finset M.Atom}
    (hU : U ∈ family) (hV : V ∈ family) (hne : U ≠ V) :
    (M.section15Select2Merge family U V fresh).card < family.card := by
  have hu := Finset.card_erase_add_one hU
  have hv := Finset.card_erase_add_one
    (Finset.mem_erase.mpr ⟨hne.symm, hV⟩ : V ∈ family.erase U)
  have hi := Finset.card_insert_le (U ∪ V ∪ fresh) ((family.erase U).erase V)
  unfold section15Select2Merge
  omega

private theorem section15Select2Excursion_card_le (M : RawIncidence)
    {family : M.Section15Select2Family} {U fresh : Finset M.Atom}
    (hU : U ∈ family) :
    (M.section15Select2Excursion family U fresh).card ≤ family.card := by
  have hu := Finset.card_erase_add_one hU
  have hi := Finset.card_insert_le (U ∪ fresh) (family.erase U)
  unfold section15Select2Excursion
  omega

theorem Section15Select2Step.measure_lt
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next) :
    M.section15Select2Measure A next < M.section15Select2Measure A family := by
  have hcomp := Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl A) step.support_mono)
  cases step with
  | merge step =>
      cases step with
      | merge path hU hV hne _ _ _ =>
          have hc := M.section15Select2Merge_card_lt (fresh := path.interior) hU hV hne
          unfold section15Select2Measure
          omega
  | @excursion U path hU _ _ _ hfresh hclean _ =>
      have hc := M.section15Select2Excursion_card_le (fresh := path.interior) hU
      have hlt : (A \ M.section15Select2Support
          (M.section15Select2Excursion family U path.interior)).card <
          (A \ M.section15Select2Support family).card := by
        apply Finset.card_lt_card
        rw [M.section15Select2Excursion_support family hU]
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl A)
            Finset.subset_union_left)]
        obtain ⟨a, ha⟩ := hfresh
        refine ⟨a, Finset.mem_sdiff.mpr ⟨path.interior_subset ha,
          fun hmem => Finset.disjoint_left.mp hclean ha hmem⟩, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
        exact fun _ => Or.inr ha
      unfold section15Select2Measure
      omega

/-- Finite legal choices, with the list retaining every intermediate family. -/
inductive Section15Select2Run (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.Section15Select2Family → List M.Section15Select2Family →
      M.Section15Select2Family → Prop
  | nil (family) : Section15Select2Run M orientation A family [] family
  | cons {family next final} {steps}
      (step : M.Section15Select2Step orientation A family next)
      (tail : Section15Select2Run M orientation A next steps final) :
      Section15Select2Run M orientation A family (next :: steps) final

/-- This is deliberately named `CleanTerminal`: its equivalence with the
printed condition is proved separately in `Section15Select2Complete`. -/
def Section15Select2CleanTerminal (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family) : Prop :=
  ∀ next, ¬ M.Section15Select2Step orientation A family next

/-- Clean termination rules out every clean shortest merge. -/
theorem Section15Select2CleanTerminal.no_merge
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family : M.Section15Select2Family}
    (terminal : M.Section15Select2CleanTerminal orientation A family) :
    ∀ next, ¬ M.Section15Select2MergeStep orientation A family next := by
  intro next step
  exact terminal next (.merge step)

/-- Exact saturation against every source nontrivial same-set excursion:
if its interior avoids the selected support, there are no new atoms on it.
The distinct-component terminal bridge is proved separately in
`Section15Select2Complete`. -/
theorem Section15Select2CleanTerminal.excursion_saturated
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family : M.Section15Select2Family}
    (terminal : M.Section15Select2CleanTerminal orientation A family)
    (path : M.Section15BondPath orientation A) {U : Finset M.Atom}
    (hU : U ∈ family) (first : path.first ∈ U) (last : path.last ∈ U)
    (short : path.length ≤ 4)
    (clean : Disjoint path.interior (M.section15Select2Support family)) :
    path.interior = ∅ := by
  by_contra hne
  exact terminal _ (.excursion path hU first last short
    (Finset.nonempty_iff_ne_empty.mpr hne) clean terminal.no_merge)

theorem section15Select2_exists_clean_terminal (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family) :
    ∃ steps final, M.Section15Select2Run orientation A family steps final ∧
      M.Section15Select2CleanTerminal orientation A final := by
  by_cases terminal : M.Section15Select2CleanTerminal orientation A family
  · exact ⟨[], family, .nil family, terminal⟩
  · have hex : ∃ next, M.Section15Select2Step orientation A family next := by
      simpa only [Section15Select2CleanTerminal, not_forall, not_not] using terminal
    obtain ⟨next, step⟩ := hex
    obtain ⟨steps, final, run, done⟩ :=
      M.section15Select2_exists_clean_terminal orientation A next
    exact ⟨next :: steps, final, .cons step run, done⟩
termination_by M.section15Select2Measure A family
decreasing_by exact step.measure_lt

theorem Section15Select2Run.support_mono
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final) :
    M.section15Select2Support family ⊆ M.section15Select2Support final := by
  induction run with
  | nil => exact Finset.Subset.refl _
  | cons step _ ih => exact step.support_mono.trans ih

theorem Section15Select2Run.support_subset
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final)
    (h : M.section15Select2Support family ⊆ A) :
    M.section15Select2Support final ⊆ A := by
  induction run with
  | nil => exact h
  | cons step _ ih => exact ih (step.support_subset h)

theorem Section15Select2Run.pairwise_disjoint
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final)
    (h : (↑family : Set (Finset M.Atom)).Pairwise Disjoint) :
    (↑final : Set (Finset M.Atom)).Pairwise Disjoint := by
  induction run with
  | nil => exact h
  | cons step _ ih => exact ih (step.pairwise_disjoint h)

/-- Actual selected-set growth along the constructed choices. Controlling
the number of choices by `|Y| + |Z| + rho(A)` remains a separate obligation. -/
theorem Section15Select2Run.support_card_le
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final) :
    (M.section15Select2Support final).card ≤
      (M.section15Select2Support family).card + 3 * steps.length := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      have h := step.support_card_le
      simp only [List.length_cons]
      omega

/-- An a priori finite execution-length bound from the termination
measure. This deliberately is not the sharper cycle-budget bound in the
proof of Proposition 15.8. -/
theorem Section15Select2Run.length_le_measure
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final) :
    steps.length ≤ M.section15Select2Measure A family := by
  induction run with
  | nil => exact Nat.zero_le _
  | cons step _ ih =>
      have h := step.measure_lt
      simp only [List.length_cons]
      omega

/-- An actual clean execution from the source seed has a terminal selected
set containing both `Y` and `Z`, on the original atom carrier. -/
theorem section15Select2_seed_execution (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y Z : Finset M.Atom)
    (hY : Y ⊆ A) (hZ : Z ⊆ A) :
    ∃ steps final,
      M.Section15Select2Run orientation A
        (M.section15Select2Initial (Z ∪ Y)) steps final ∧
      M.Section15Select2CleanTerminal orientation A final ∧
      Z ∪ Y ⊆ M.section15Select2Support final ∧
      M.section15Select2Support final ⊆ A := by
  obtain ⟨steps, final, run, done⟩ :=
    M.section15Select2_exists_clean_terminal orientation A
      (M.section15Select2Initial (Z ∪ Y))
  refine ⟨steps, final, run, done, ?_, ?_⟩
  · simpa only [M.section15Select2Initial_support] using run.support_mono
  · apply run.support_subset
    rw [M.section15Select2Initial_support]
    exact Finset.union_subset hZ hY

end
end Boltzmann.Molecule.RawIncidence
