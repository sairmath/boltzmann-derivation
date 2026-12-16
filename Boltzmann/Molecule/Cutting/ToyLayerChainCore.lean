module

public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.Cutting.ToyLayerRoots
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# A numerical layer-route diagnostic family: actual incidence carrier

The family has two ordered chains of `n` C-atoms on a common spine line,
one additional line meeting the corresponding pair of atoms in the two
chains, and one separate bottom C-atom on two through-root lines. All edge,
port and line names below are explicit arithmetic positions in their actual
finite identity carriers. This file constructs incidence data; it does not
claim F-membership or physical phase-space goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

abbrev raw (n : ℕ) : RawIncidence where
  atomCount := 2 * n + 1
  edgeCount := 5 * n + 5
  portCount := 4 * (2 * n + 1)
  lineCount := n + 3
  linkCount := 0
  atomKind := fun _ => .C
  edgeForm := fun e => if (0 < e.val.val ∧ e.val.val < 2 * n) ∨
      (2 * n + 1 ≤ e.val.val ∧ e.val.val < 5 * n + 1 ∧ (e.val.val - (2 * n + 1)) % 3 = 1)
    then .bond else .nonemptyEnd .free
  portAtom := fun p => ⟨⟨p.val.val / 4, by have := p.val.isLt; omega⟩⟩
  portSide := fun p => if p.val.val % 4 < 2 then .top else .bottom
  portEdge := fun p =>
    let a := p.val.val / 4
    let s := p.val.val % 4
    if ha : a < 2 * n then
      if s = 0 then ⟨⟨a + 1, by omega⟩⟩
      else if s = 2 then ⟨⟨a, by omega⟩⟩
      else if hd : a < n then
        ⟨⟨2 * n + 1 + 3 * a + (if s = 1 then 1 else 0), by split_ifs <;> omega⟩⟩
      else
        ⟨⟨2 * n + 1 + 3 * (a - n) + (if s = 1 then 2 else 1), by split_ifs <;> omega⟩⟩
    else ⟨⟨5 * n + 1 + s, by have : s < 4 := Nat.mod_lt _ (by omega); omega⟩⟩
  lineOfEdge := fun e =>
    if e.val.val ≤ 2 * n then ⟨⟨0, by omega⟩⟩
    else if e.val.val < 5 * n + 1 then
      ⟨⟨(e.val.val - (2 * n + 1)) / 3 + 1, by omega⟩⟩
    else ⟨⟨n + 1 + (e.val.val - (5 * n + 1)) % 2, by have := Nat.mod_lt (e.val.val - (5 * n + 1)) (by omega : 0 < 2); omega⟩⟩

def bounds : LayerBounds := ⟨1, 2, by omega⟩

def layers (n : ℕ) : LayerData (raw n) where
  bounds := bounds
  atomLayer := fun a => if a.val.val < n ∨ a.val.val = 2 * n then bounds.bottom else bounds.top
  startLayer := fun _ => bounds.bottom
  finishLayer := fun line => if 1 ≤ line.val.val ∧ line.val.val ≤ n then .physical bounds.top else .rootSentinel

theorem full (n : ℕ) : (raw n).IsFull := by
  apply (raw n).isFull_iff_no_fixedEnd.mpr
  intro edge
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) ≠ .nonemptyEnd .fixed
  split_ifs <;> simp

theorem cmolecule (n : ℕ) : (raw n).IsCMolecule := fun _ => rfl

theorem bond_iff (n : ℕ) (edge : (raw n).Edge) :
    (raw n).edgeForm edge = .bond ↔
      (0 < edge.val.val ∧ edge.val.val < 2 * n) ∨
        (2 * n + 1 ≤ edge.val.val ∧ edge.val.val < 5 * n + 1 ∧
          (edge.val.val - (2 * n + 1)) % 3 = 1) := by
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) = .bond ↔ _
  split_ifs <;> simp_all

theorem spine_top_fiber (n : ℕ) {i : ℕ} (hi : 0 < i) (hi' : i < 2 * n) :
    (raw n).portsOfEdgeOnSide ⟨⟨i, by dsimp [raw]; omega⟩⟩ .top =
      {⟨⟨4 * (i - 1), by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem spine_bottom_fiber (n : ℕ) {i : ℕ} (hi : 0 < i) (hi' : i < 2 * n) :
    (raw n).portsOfEdgeOnSide ⟨⟨i, by dsimp [raw]; omega⟩⟩ .bottom =
      {⟨⟨4 * i + 2, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem side_top_fiber (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).portsOfEdgeOnSide ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ .top =
      {⟨⟨4 * i + 1, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem side_bottom_fiber (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).portsOfEdgeOnSide ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ .bottom =
      {⟨⟨4 * (n + i) + 3, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem orientation (n : ℕ) : (raw n).BondOrientationWellFormed := by
  have fibers (edge : (raw n).Edge) (he : (raw n).edgeForm edge = .bond) :
      ((raw n).portsOfEdgeOnSide edge .bottom).card = 1 ∧
        ((raw n).portsOfEdgeOnSide edge .top).card = 1 := by
    rcases (bond_iff n edge).mp he with hspine | hside
    · obtain ⟨⟨e, he⟩⟩ := edge
      rw [spine_bottom_fiber n hspine.1 hspine.2, spine_top_fiber n hspine.1 hspine.2]
      simp
    · let i := (edge.val.val - (2 * n + 1)) / 3
      have hi : i < n := by dsimp [i]; omega
      have heq : edge = ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change edge.val.val = 2 * n + 2 + 3 * i
        dsimp [i]
        omega
      rw [heq, side_bottom_fiber n hi, side_top_fiber n hi]
      simp
  exact ⟨fun edge he => (fibers edge he).1, fun edge he => (fibers edge he).2⟩

theorem spine_lower_end_fiber (n : ℕ) (hn : 0 < n) :
    (raw n).portsOfEdge ⟨⟨0, by dsimp [raw]; omega⟩⟩ =
      {⟨⟨2, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem spine_upper_end_fiber (n : ℕ) (hn : 0 < n) :
    (raw n).portsOfEdge ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ =
      {⟨⟨4 * (2 * n - 1), by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem side_lower_end_fiber (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).portsOfEdge ⟨⟨2 * n + 1 + 3 * i, by dsimp [raw]; omega⟩⟩ =
      {⟨⟨4 * i + 3, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem side_upper_end_fiber (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).portsOfEdge ⟨⟨2 * n + 3 + 3 * i, by dsimp [raw]; omega⟩⟩ =
      {⟨⟨4 * (n + i) + 1, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem bad_end_fiber (n : ℕ) {s : ℕ} (hs : s < 4) :
    (raw n).portsOfEdge ⟨⟨5 * n + 1 + s, by dsimp [raw]; omega⟩⟩ =
      {⟨⟨8 * n + s, by dsimp [raw]; omega⟩⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  change p < 4 * (2 * n + 1) at hp
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton]
  simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem oneArity (n : ℕ) (hn : 0 < n) : (raw n).NonemptyEndsHaveOnePort := by
  intro edge status hform
  have hnot : ¬ (raw n).edgeForm edge = .bond := by rw [hform]; simp
  have hnot' := (bond_iff n edge).not.mp hnot
  by_cases hspine : edge.val.val ≤ 2 * n
  · have heither : edge.val.val = 0 ∨ edge.val.val = 2 * n := by omega
    rcases heither with he | he
    · have heq : edge = ⟨⟨0, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext he)
      rw [heq, spine_lower_end_fiber n hn]
      exact Finset.card_singleton _
    · have heq : edge = ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext he)
      rw [heq, spine_upper_end_fiber n hn]
      exact Finset.card_singleton _
  · by_cases hside : edge.val.val < 5 * n + 1
    · let i := (edge.val.val - (2 * n + 1)) / 3
      have hi : i < n := by dsimp [i]; omega
      have hrem : (edge.val.val - (2 * n + 1)) % 3 = 0 ∨
          (edge.val.val - (2 * n + 1)) % 3 = 2 := by omega
      rcases hrem with hrem | hrem
      · have heq : edge = ⟨⟨2 * n + 1 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
          apply Identity.equivFin.injective; apply Fin.ext
          change edge.val.val = 2 * n + 1 + 3 * i
          dsimp [i]; omega
        rw [heq, side_lower_end_fiber n hi]
        exact Finset.card_singleton _
      · have heq : edge = ⟨⟨2 * n + 3 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
          apply Identity.equivFin.injective; apply Fin.ext
          change edge.val.val = 2 * n + 3 + 3 * i
          dsimp [i]; omega
        rw [heq, side_upper_end_fiber n hi]
        exact Finset.card_singleton _
    · let s := edge.val.val - (5 * n + 1)
      have hs : s < 4 := by have hb := edge.val.isLt; change edge.val.val < 5 * n + 5 at hb; dsimp [s]; omega
      have heq : edge = ⟨⟨5 * n + 1 + s, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective; apply Fin.ext
        change edge.val.val = 5 * n + 1 + s
        dsimp [s]; omega
      rw [heq, bad_end_fiber n hs]
      exact Finset.card_singleton _

theorem emptyArity (n : ℕ) : (raw n).EmptyEndsHaveNoPorts := by
  intro edge hform
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) = .emptyEnd at hform
  split_ifs at hform

theorem twoTop (n : ℕ) : (raw n).AtomsHaveTwoTopPorts := by
  intro atom
  have hfiber : (raw n).topPortsAt atom =
      {⟨⟨4 * atom.val.val, by have h := atom.val.isLt; dsimp [raw] at h ⊢; omega⟩⟩,
       ⟨⟨4 * atom.val.val + 1, by have h := atom.val.isLt; dsimp [raw] at h ⊢; omega⟩⟩} := by
    ext p
    rcases p with ⟨⟨p, hp⟩⟩
    rcases atom with ⟨⟨a, ha⟩⟩
    simp only [RawIncidence.topPortsAt, RawIncidence.portsAtAtomOnSide,
      Finset.mem_filter, RawIncidence.mem_portFinset, true_and, Finset.mem_insert,
      Finset.mem_singleton, raw, Identity.mk.injEq, Fin.mk.injEq]
    split_ifs <;> simp_all <;> omega
  rw [hfiber, Finset.card_pair_eq_two_iff]
  intro heq
  have hval := congrArg (fun p : (raw n).Port => p.val.val) heq
  dsimp at hval
  omega

theorem twoBottom (n : ℕ) : (raw n).AtomsHaveTwoBottomPorts := by
  intro atom
  have hfiber : (raw n).bottomPortsAt atom =
      {⟨⟨4 * atom.val.val + 2, by have h := atom.val.isLt; dsimp [raw] at h ⊢; omega⟩⟩,
       ⟨⟨4 * atom.val.val + 3, by have h := atom.val.isLt; dsimp [raw] at h ⊢; omega⟩⟩} := by
    ext p
    rcases p with ⟨⟨p, hp⟩⟩
    rcases atom with ⟨⟨a, ha⟩⟩
    simp only [RawIncidence.bottomPortsAt, RawIncidence.portsAtAtomOnSide,
      Finset.mem_filter, RawIncidence.mem_portFinset, true_and, Finset.mem_insert,
      Finset.mem_singleton, raw, Identity.mk.injEq, Fin.mk.injEq]
    split_ifs <;> simp_all <;> omega
  rw [hfiber, Finset.card_pair_eq_two_iff]
  intro heq
  have hval := congrArg (fun p : (raw n).Port => p.val.val) heq
  dsimp at hval
  omega

theorem spine_bottom_at (n : ℕ) {a : ℕ} (ha : a < 2 * n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨a, by dsimp [raw]; omega⟩⟩ .bottom
      ⟨⟨a, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (a) + 2, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem spine_top_at (n : ℕ) {a : ℕ} (ha : a < 2 * n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨a, by dsimp [raw]; omega⟩⟩ .top
      ⟨⟨a + 1, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (a) + 0, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all)

theorem side_lower_bottom_at (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨i, by dsimp [raw]; omega⟩⟩ .bottom
      ⟨⟨2 * n + 1 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (i) + 3, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem side_lower_top_at (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨i, by dsimp [raw]; omega⟩⟩ .top
      ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (i) + 1, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem side_upper_bottom_at (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨n + i, by dsimp [raw]; omega⟩⟩ .bottom
      ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (n + i) + 3, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem side_upper_top_at (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).EdgeAtAtomOnSide ⟨⟨n + i, by dsimp [raw]; omega⟩⟩ .top
      ⟨⟨2 * n + 3 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨4 * (n + i) + 1, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem spine_serial (n : ℕ) {a : ℕ} (ha : a < 2 * n) :
    (raw n).SerialAt ⟨⟨a, by dsimp [raw]; omega⟩⟩
      ⟨⟨a, by dsimp [raw]; omega⟩⟩ ⟨⟨a + 1, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨spine_bottom_at n ha, spine_top_at n ha, ?_⟩
  simp only [raw]
  split_ifs <;> simp_all <;> omega

theorem spine_parentVia (n : ℕ) {a : ℕ} (ha : 0 < a) (ha' : a < 2 * n) :
    (raw n).ParentVia ⟨⟨a, by dsimp [raw]; omega⟩⟩
      ⟨⟨a, by dsimp [raw]; omega⟩⟩ ⟨⟨a - 1, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨(bond_iff n _).mpr (Or.inl ⟨ha, ha'⟩), spine_bottom_at n ha', ?_⟩
  convert spine_top_at n (a := a - 1) (by omega) using 1
  congr 2
  omega

theorem side_parentVia (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).ParentVia ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩
      ⟨⟨n + i, by dsimp [raw]; omega⟩⟩ ⟨⟨i, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨(bond_iff n _).mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩),
    side_upper_bottom_at n hi, side_lower_top_at n hi⟩

theorem side_lower_serial (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).SerialAt ⟨⟨i, by dsimp [raw]; omega⟩⟩
      ⟨⟨2 * n + 1 + 3 * i, by dsimp [raw]; omega⟩⟩
      ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨side_lower_bottom_at n hi, side_lower_top_at n hi, ?_⟩
  simp only [raw]
  split_ifs <;> simp_all <;> omega

theorem side_upper_serial (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).SerialAt ⟨⟨n + i, by dsimp [raw]; omega⟩⟩
      ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩
      ⟨⟨2 * n + 3 + 3 * i, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨side_upper_bottom_at n hi, side_upper_top_at n hi, ?_⟩
  simp only [raw]
  split_ifs <;> simp_all <;> omega

theorem bad_at (n : ℕ) {s : ℕ} (hs : s < 4) :
    (raw n).EdgeAtAtomOnSide ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩
      (if s < 2 then .top else .bottom) ⟨⟨5 * n + 1 + s, by dsimp [raw]; omega⟩⟩ := by
  apply (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mpr
  refine ⟨⟨⟨8 * n + s, by dsimp [raw]; omega⟩⟩, ?_, ?_, ?_⟩
  all_goals simp only [raw, Identity.mk.injEq, Fin.mk.injEq]
  all_goals first | omega | (split_ifs <;> simp_all <;> omega)

theorem bad_serial (n : ℕ) {j : ℕ} (hj : j < 2) :
    (raw n).SerialAt ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩
      ⟨⟨5 * n + 1 + (j + 2), by dsimp [raw]; omega⟩⟩
      ⟨⟨5 * n + 1 + j, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ite_eq_right (by omega : ¬ j + 2 < 2)] using bad_at n (by omega : j + 2 < 4)
  · simpa only [ite_eq_left hj] using bad_at n (by omega : j < 4)
  · simp only [raw]
    split_ifs <;> simp_all <;> omega

theorem bond_endpoints (n : ℕ) (edge : (raw n).BondEdge) :
    (0 < edge.1.val.val ∧ edge.1.val.val < 2 * n ∧
      ((orientation n).parentAtom edge).val.val = edge.1.val.val ∧
      ((orientation n).childAtom edge).val.val + 1 = edge.1.val.val) ∨
    ∃ i < n, edge.1.val.val = 2 * n + 2 + 3 * i ∧
      ((orientation n).parentAtom edge).val.val = n + i ∧
      ((orientation n).childAtom edge).val.val = i := by
  rcases (bond_iff n edge.1).mp edge.2 with hspine | hside
  · have via := spine_parentVia n hspine.1 hspine.2
    have hp := congrArg (fun a : (raw n).Atom => a.val.val)
      ((orientation n).eq_parentAtom_of_parentVia via)
    have hc := congrArg (fun a : (raw n).Atom => a.val.val)
      ((orientation n).eq_childAtom_of_parentVia via)
    dsimp at hp hc
    have hp' : ((orientation n).parentAtom edge).val.val = edge.1.val.val := hp.symm
    have hc' : ((orientation n).childAtom edge).val.val = edge.1.val.val - 1 := hc.symm
    exact Or.inl ⟨hspine.1, hspine.2, hp', by omega⟩
  · let i := (edge.1.val.val - (2 * n + 1)) / 3
    have hi : i < n := by dsimp [i]; omega
    have he : edge.1.val.val = 2 * n + 2 + 3 * i := by dsimp [i]; omega
    have heq : edge.1 = ⟨⟨2 * n + 2 + 3 * i, by dsimp [raw]; omega⟩⟩ :=
      Identity.equivFin.injective (Fin.ext he)
    have via : (raw n).ParentVia edge.1
        ⟨⟨n + i, by dsimp [raw]; omega⟩⟩ ⟨⟨i, by dsimp [raw]; omega⟩⟩ :=
      heq.symm ▸ side_parentVia n hi
    have hp := congrArg (fun a : (raw n).Atom => a.val.val)
      ((orientation n).eq_parentAtom_of_parentVia via)
    have hc := congrArg (fun a : (raw n).Atom => a.val.val)
      ((orientation n).eq_childAtom_of_parentVia via)
    exact Or.inr ⟨i, hi, he, hp.symm, hc.symm⟩

theorem parent_increases (n : ℕ) {parent child : (raw n).Atom}
    (hparent : (raw n).Parent parent child) :
    child.val.val < parent.val.val ∧ parent.val.val < 2 * n := by
  obtain ⟨edge, hp, hc⟩ := (orientation n).parent_iff_exists_bondEdge parent child |>.mp hparent
  rcases bond_endpoints n edge with hspine | ⟨i, hi, _, hpi, hci⟩
  · rw [hp, hc]
    exact ⟨by omega, by omega⟩
  · rw [hp, hc, hpi, hci]
    constructor <;> omega

theorem parentAcyclic (n : ℕ) : (raw n).ParentAcyclic := by
  have hchain : ∀ {parent child : (raw n).Atom},
      Relation.TransGen (raw n).Parent parent child → child.val.val < parent.val.val := by
    intro parent child path
    induction path with
    | single hp => exact (parent_increases n hp).1
    | tail _ hp ih => exact (parent_increases n hp).1.trans ih
  intro atom h
  exact Nat.lt_irrefl _ (hchain h)

theorem layerWellFormed (n : ℕ) : (layers n).WellFormed := by
  constructor
  · intro parent child hparent
    have hinc := parent_increases n hparent
    change (if _ then bounds.bottom else bounds.top).1 ≤
      (if _ then bounds.bottom else bounds.top).1
    split_ifs <;> simp_all [bounds, LayerBounds.bottom, LayerBounds.top]
    omega
  · intro atom line _
    constructor
    · exact ((layers n).atomLayer atom).lower_le
    · change (if _ then FinishLayer.physical bounds.top else .rootSentinel).Contains _
      split_ifs
      · exact ((layers n).atomLayer atom).le_upper
      · trivial

theorem portAtom_endpoint (n : ℕ) (edge : (raw n).BondEdge)
    (port : (raw n).Port) (hport : (raw n).portEdge port = edge.1) :
    (raw n).portAtom port = (orientation n).parentAtom edge ∨
      (raw n).portAtom port = (orientation n).childAtom edge := by
  have unique (side : Side) (hside : (raw n).portSide port = side) :
      port = (orientation n).portOnSide edge side := by
    have hcard : ((raw n).portsOfEdgeOnSide edge.1 side).card = 1 := by
      cases side
      · exact (orientation n).bottomPort_card edge.1 edge.2
      · exact (orientation n).topPort_card edge.1 edge.2
    exact Finset.card_le_one.mp (by omega : ((raw n).portsOfEdgeOnSide edge.1 side).card ≤ 1)
      port ((raw n).mem_portsOfEdgeOnSide edge.1 side port |>.mpr ⟨hport, hside⟩)
      ((orientation n).portOnSide edge side) ((orientation n).portOnSide_mem edge side)
  cases hs : (raw n).portSide port with
  | bottom => exact Or.inl (congrArg (raw n).portAtom (unique .bottom hs))
  | top => exact Or.inr (congrArg (raw n).portAtom (unique .top hs))

theorem two_distinct_atoms_edge_bond (n : ℕ) (hn : 0 < n)
    {a b : (raw n).Atom} (hne : a ≠ b) {edge : (raw n).Edge}
    (pa pb : (raw n).Port) (hpa : (raw n).portAtom pa = a) (hpb : (raw n).portAtom pb = b)
    (hpe : (raw n).portEdge pa = edge) (hqe : (raw n).portEdge pb = edge) :
    (raw n).edgeForm edge = .bond := by
  by_contra hnot
  have hform : (raw n).edgeForm edge = .nonemptyEnd .free := by
    change (if _ then EdgeForm.bond else .nonemptyEnd .free) = .nonemptyEnd .free
    change ¬ (if _ then EdgeForm.bond else .nonemptyEnd .free) = .bond at hnot
    split_ifs at hnot ⊢ <;> simp_all
  have hcard := oneArity n hn edge .free hform
  have heq : pa = pb := Finset.card_le_one.mp (by omega : ((raw n).portsOfEdge edge).card ≤ 1)
    pa ((raw n).mem_portsOfEdge edge pa |>.mpr hpe) pb ((raw n).mem_portsOfEdge edge pb |>.mpr hqe)
  exact hne (hpa.symm.trans ((congrArg (raw n).portAtom heq).trans hpb))

theorem noTwo (n : ℕ) (hn : 2 ≤ n) : (raw n).NoTwoOvSegments := by
  intro a b hab e f hae hbe haf hbf
  have port_at {atom : (raw n).Atom} {edge : (raw n).Edge}
      (h : atom ∈ (raw n).segmentAtoms edge) :
      ∃ port : (raw n).Port, (raw n).portAtom port = atom ∧ (raw n).portEdge port = edge := by
    obtain ⟨port, hport, hseg⟩ := (raw n).mem_segmentAtoms edge atom |>.mp h
    exact ⟨port, hport, ((raw n).toy_sameMaximalOvSegment_iff (cmolecule n)).mp hseg |>.symm⟩
  obtain ⟨pa, hpa, hpe⟩ := port_at hae
  obtain ⟨pb, hpb, hqe⟩ := port_at hbe
  obtain ⟨qa, hqa, hpf⟩ := port_at haf
  obtain ⟨qb, hqb, hqf⟩ := port_at hbf
  have heBond := two_distinct_atoms_edge_bond n (by omega) hab pa pb hpa hpb hpe hqe
  have hfBond := two_distinct_atoms_edge_bond n (by omega) hab qa qb hqa hqb hpf hqf
  let eb : (raw n).BondEdge := ⟨e, heBond⟩
  let fb : (raw n).BondEdge := ⟨f, hfBond⟩
  have haEnds := portAtom_endpoint n eb pa hpe
  have hbEnds := portAtom_endpoint n eb pb hqe
  have haEnds' := portAtom_endpoint n fb qa hpf
  have hbEnds' := portAtom_endpoint n fb qb hqf
  rw [hpa] at haEnds
  rw [hpb] at hbEnds
  rw [hqa] at haEnds'
  rw [hqb] at hbEnds'
  have hneval : a.val.val ≠ b.val.val := fun heq => hab (Identity.equivFin.injective (Fin.ext heq))
  have toVal {atom : (raw n).Atom} {edge : (raw n).BondEdge}
      (h : atom = (orientation n).parentAtom edge ∨ atom = (orientation n).childAtom edge) :
      atom.val.val = ((orientation n).parentAtom edge).val.val ∨
        atom.val.val = ((orientation n).childAtom edge).val.val :=
    h.imp (congrArg (fun atom : (raw n).Atom => atom.val.val)) (congrArg (fun atom : (raw n).Atom => atom.val.val))
  have hav := toVal haEnds
  have hbv := toVal hbEnds
  have hav' := toVal haEnds'
  have hbv' := toVal hbEnds'
  have hendE := bond_endpoints n eb
  have hendF := bond_endpoints n fb
  apply ((raw n).toy_sameMaximalOvSegment_iff (cmolecule n)).mpr
  apply Identity.equivFin.injective
  apply Fin.ext
  change e.val.val = f.val.val
  change ((0 < e.val.val ∧ e.val.val < 2 * n ∧ _ ∧ _) ∨ _) at hendE
  change ((0 < f.val.val ∧ f.val.val < 2 * n ∧ _ ∧ _) ∨ _) at hendF
  dsimp only [eb, fb] at hav hbv hav' hbv' hendE hendF
  rcases hendE with hE | ⟨i, hi, he, hEp, hEc⟩ <;>
    rcases hendF with hF | ⟨j, hj, hf, hFp, hFc⟩ <;> omega

end Boltzmann.Molecule.ToyLayerChainFixture
