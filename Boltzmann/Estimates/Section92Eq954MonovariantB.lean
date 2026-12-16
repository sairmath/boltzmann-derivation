module

public import Boltzmann.Estimates.Section92Eq954PortChargeB
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Estimates.Prop97ActualWholeRecollisionRhoBudget
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput

/-!
# The `3|M| − |E*|` monovariant of (9.54) on a leaf

Locked arXiv:2408.07818v3, proof of (9.53), Part 1 (printed pp. 85–86):
(9.55), (9.56) and (9.57), with Definition 3.13, Definition 7.1 and
Definitions 8.1, 8.3 and 8.11.

For a full molecule, `3|M| − |E|` equals `#atoms − #lines` (every edge lies on
one line, which has one more edge than atoms, and every atom lies on two
lines). Deleting an O-atom removes an atom and keeps every line, so it lowers
the quantity by one; its initial value is at most `ρ`, since
`#atoms − #lines = #bond − #atoms − #ee` and `#bond − #atoms` is at most the
recollision number of the whole molecule, at most the bare `ρ` of Definition
7.1 (`q97_actual_whole_recollision_le_bare_rho`). Cutting does not raise it
(`sum_charge_le_two_mul_card_bondEdges`). On an elementary final component
`X`, `2 (3|X| − |E*(X)|) = charge X − 2|X|` is at least `2` for `{2}` and `{33}`,
`0` for `{3}` and `−2` for `{4}` and `{44}`. Together:
`#{2} + #{33} + #deleted ≤ ρ + #ee + #{4} + #{44}`, the paper's (9.57) with the
deletions kept.

## Main statements

* `elementary_charge_bound`: `2|X| + 2·[{2} or {33}] ≤ charge X + 2·[{4} or {44}]`
  for an elementary component.
* `atomCount_add_sum_posShape_le`: on a cut molecule of a full molecule with
  pairwise disjoint elementary components covering the atoms and
  `DeadWitnessed`, `#atoms + #{2,33} ≤ #bond + #{4,44}`.
* `atomCount_le_lineCount_add_definition71Rho`: the initial bound (9.56).
* `sum_posShape_add_deleted_le`: for a deletion prefix of a full source
  followed by such a cut molecule,
  `#{2,33} + (#atoms(source) − #atoms(target)) ≤ ρ + #ee(target) + #{4,44}`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Eq954

open Classical
open scoped BigOperators

noncomputable section

variable {M : RawIncidence}

/-! ## Fixed and bond ports in the charge -/

theorem formCharge_ge (form : EdgeForm) :
    2 * (if form = .nonemptyEnd .fixed then 1 else 0) + (if form = .bond then 1 else 0) ≤
      formCharge form := by
  cases form with
  | bond => simp [formCharge]
  | nonemptyEnd status => cases status <;> simp [formCharge]
  | emptyEnd => simp [formCharge]

/-- The charge of a set of ports is at least twice its fixed ends plus its
bond ports. -/
theorem two_mul_card_fixed_add_card_bond_le (X : M.CutComponent) (s : Finset M.Port) :
    2 * (s.filter fun p => X.portForm p = .nonemptyEnd .fixed).card +
        (s.filter fun p => X.portForm p = .bond).card ≤
      ∑ p ∈ s, formCharge (X.portForm p) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => formCharge_ge (X.portForm p)

/-- The fixed ports and the degree of an atom add up to four. -/
theorem card_fixed_add_degree (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) (a : M.Atom) :
    ((M.portsAtAtom a).filter fun p => X.portForm p = .nonemptyEnd .fixed).card +
      X.degree a = 4 := by
  unfold CutComponent.degree CutComponent.nonFixedPortsAt
  rw [Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
    (fun p => X.portForm p = .nonemptyEnd .fixed)]
  exact M.card_portsAtAtom_eq_four htop hbottom a

/-- The charge carried at one atom: at least twice its fixed ports. -/
theorem atom_charge_ge (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (X : M.CutComponent) (a : M.Atom) :
    2 * (4 - X.degree a) ≤ ∑ p ∈ M.portsAtAtom a, formCharge (X.portForm p) := by
  have h1 := two_mul_card_fixed_add_card_bond_le X (M.portsAtAtom a)
  have h2 := card_fixed_add_degree htop hbottom X a
  omega

/-- The charge carried at one atom with a bond port: one more. -/
theorem atom_charge_ge_of_bond (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) {a : M.Atom} {p : M.Port}
    (hp : M.portAtom p = a) (hbond : X.portForm p = .bond) :
    2 * (4 - X.degree a) + 1 ≤ ∑ q ∈ M.portsAtAtom a, formCharge (X.portForm q) := by
  have h1 := two_mul_card_fixed_add_card_bond_le X (M.portsAtAtom a)
  have h2 := card_fixed_add_degree htop hbottom X a
  have h3 : 1 ≤ ((M.portsAtAtom a).filter fun q => X.portForm q = .bond).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom a p).mpr hp, hbond⟩⟩
  omega

theorem charge_of_singleton (X : M.CutComponent) {n : M.Atom} (hn : X.atoms = {n}) :
    charge X = ∑ p ∈ M.portsAtAtom n, formCharge (X.portForm p) := by
  unfold charge
  rw [hn, Finset.sum_singleton]

theorem charge_of_pair (X : M.CutComponent) {m n : M.Atom} (hmn : m ≠ n)
    (hpair : X.atoms = {m, n}) :
    charge X = ∑ p ∈ M.portsAtAtom m, formCharge (X.portForm p) +
      ∑ p ∈ M.portsAtAtom n, formCharge (X.portForm p) := by
  unfold charge
  rw [hpair, Finset.sum_pair hmn]

/-! ## The elementary values -/

/-- The indicator of a `{2}` or `{33}` component (value `+1` of `3|X| − |E*(X)|`). -/
def posShape (X : M.CutComponent) : ℕ := if X.IsTwo ∨ X.IsThirtyThree then 1 else 0

/-- The indicator of a `{4}` or `{44}` component (value `−1` of `3|X| − |E*(X)|`). -/
def negShape (X : M.CutComponent) : ℕ := if X.IsFour ∨ X.IsFortyFour then 1 else 0

theorem charge_ge_of_isTwo (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {X : M.CutComponent} (h : X.IsTwo) : 2 * X.atoms.card + 2 ≤ charge X := by
  obtain ⟨n, hn, two⟩ := h
  rw [charge_of_singleton X hn, hn, Finset.card_singleton]
  have := atom_charge_ge htop hbottom X n
  rw [two.1] at this
  omega

theorem charge_ge_of_isThree (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {X : M.CutComponent} (h : X.IsThree) :
    2 * X.atoms.card ≤ charge X := by
  obtain ⟨n, hn, three⟩ := h
  rw [charge_of_singleton X hn, hn, Finset.card_singleton]
  have := atom_charge_ge htop hbottom X n
  rw [three] at this
  omega

theorem charge_ge_of_isFour {X : M.CutComponent} (h : X.IsFour) :
    2 * X.atoms.card ≤ charge X + 2 := by
  obtain ⟨n, hn, _⟩ := h
  rw [hn, Finset.card_singleton]
  omega

theorem charge_ge_of_isThirtyThree (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {X : M.CutComponent} (h : X.IsThirtyThree) :
    2 * X.atoms.card + 2 ≤ charge X := by
  obtain ⟨m, n, hmn, hpair, ⟨p, q, hp, hq, hpb, hqb, _, _⟩, hm3, hn3⟩ := h
  rw [charge_of_pair X hmn hpair, hpair, Finset.card_pair hmn]
  have h1 := atom_charge_ge_of_bond htop hbottom X hp hpb
  have h2 := atom_charge_ge_of_bond htop hbottom X hq hqb
  rw [hm3] at h1
  rw [hn3] at h2
  omega

theorem charge_ge_of_isFortyFour (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {X : M.CutComponent} (h : X.IsFortyFour) :
    2 * X.atoms.card ≤ charge X + 2 := by
  obtain ⟨m, n, hmn, hpair, ⟨p, q, hp, hq, hpb, hqb, _, _⟩, _, _⟩ := h
  rw [charge_of_pair X hmn hpair, hpair, Finset.card_pair hmn]
  have h1 := atom_charge_ge_of_bond htop hbottom X hp hpb
  have h2 := atom_charge_ge_of_bond htop hbottom X hq hqb
  omega

/-- **The elementary values of `2 (3|X| − |E*(X)|)`**: at least `2` for `{2}` and
`{33}`, `0` for `{3}`, `−2` for `{4}` and `{44}`. -/
theorem elementary_charge_bound (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {X : M.CutComponent} (hX : X.IsElementary) :
    2 * X.atoms.card + 2 * posShape X ≤ charge X + 2 * negShape X := by
  unfold posShape negShape
  by_cases hpos : X.IsTwo ∨ X.IsThirtyThree
  · rw [ite_eq_left hpos]
    rcases hpos with two | thirtyThree
    · have := charge_ge_of_isTwo htop hbottom two
      omega
    · have := charge_ge_of_isThirtyThree htop hbottom thirtyThree
      omega
  · rw [ite_eq_right hpos]
    rcases hX with two | three | four | thirtyThree | fortyFour
    · exact absurd (Or.inl two) hpos
    · have := charge_ge_of_isThree htop hbottom three
      omega
    · rw [ite_eq_left (Or.inl four)]
      have := charge_ge_of_isFour four
      omega
    · exact absurd (Or.inr thirtyThree) hpos
    · rw [ite_eq_left (Or.inr fortyFour)]
      have := charge_ge_of_isFortyFour htop hbottom fortyFour
      omega

/-! ## The molecule-level monovariant after cutting -/

theorem mem_atomsUnion {mol : M.CutMolecule} {a : M.Atom} :
    a ∈ CutMolecule.atomsUnion mol ↔ ∃ X ∈ mol, a ∈ X.atoms := by
  induction mol with
  | nil => simp [CutMolecule.atomsUnion]
  | cons X rest ih =>
      change a ∈ X.atoms ∪ CutMolecule.atomsUnion rest ↔ _
      rw [Finset.mem_union, ih]
      simp

theorem card_atomsUnion_le (mol : M.CutMolecule) :
    (CutMolecule.atomsUnion mol).card ≤ (mol.map fun X => X.atoms.card).sum := by
  induction mol with
  | nil => simp [CutMolecule.atomsUnion]
  | cons X rest ih =>
      change (X.atoms ∪ CutMolecule.atomsUnion rest).card ≤ _
      rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- **The monovariant after cutting** (the cut half of (9.57)): on a cut
molecule of a full molecule whose components are pairwise disjoint,
elementary, cover all atoms and satisfy `DeadWitnessed`,
`#atoms + #{2,33} ≤ #bond + #{4,44}`. -/
theorem atomCount_add_sum_posShape_le (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hfull : M.IsFull) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (mol : M.CutMolecule)
    (hpair : mol.Pairwise fun X Y => Disjoint X.atoms Y.atoms) (hwit : mol.DeadWitnessed)
    (hunion : CutMolecule.atomsUnion mol = Finset.univ)
    (helem : ∀ X ∈ mol, X.IsElementary) :
    M.atomCount + (mol.map posShape).sum ≤ M.bondEdges.card + (mol.map negShape).sum := by
  have hcover : ∀ a : M.Atom, ∃ X ∈ mol, a ∈ X.atoms := fun a =>
    mem_atomsUnion.mp (hunion ▸ Finset.mem_univ a)
  have hcharge := sum_charge_le_two_mul_card_bondEdges hpath hacyclic hfull mol hpair hwit hcover
  have helemsum := List.sum_le_sum (l := mol) fun X hX =>
    elementary_charge_bound htop hbottom (helem X hX)
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left] at helemsum
  have hatoms : M.atomCount ≤ (mol.map fun X => X.atoms.card).sum := by
    have := card_atomsUnion_le mol
    rw [hunion, Finset.card_univ, Identity.card] at this
    exact this
  omega

/-! ## Lines, the initial bound and deletions -/

/-- `#bond + #lines = 2 #atoms + #ee`, i.e. `3|M| − |E| = #atoms − #lines =
#bond − #atoms − #ee`, which is (9.55). -/
theorem bondEdges_card_add_lineCount {data : MoleculeData} (wf : data.WellFormed) :
    data.incidence.bondEdges.card + data.incidence.lineCount =
      2 * data.incidence.atomCount + GoodnessContext.emptyEndCount data.incidence := by
  have h := data.incidence.card_bondEdges_add_card_line wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
  simp only [Identity.card] at h
  have hee : data.incidence.emptyEndEdges.card =
      GoodnessContext.emptyEndCount data.incidence := by
    unfold GoodnessContext.emptyEndCount RawIncidence.emptyEndEdges
    congr 1
  rw [hee] at h
  exact h

/-- **The initial value (9.56)**: `#atoms − #lines ≤ ρ` on a source, i.e.
`3|M| − |E| ≤ ρ` for the full molecule. -/
theorem atomCount_le_lineCount_add_definition71Rho (source : InitialGainMolecule) :
    source.molecule.data.incidence.atomCount ≤
      source.molecule.data.incidence.lineCount + source.definition71Rho := by
  have hrec := Boltzmann.HardSphere.Proposition97Qualified.q97_actual_whole_recollision_le_bare_rho
    source.molecule
  have hrho := source.definition71Rho_eq
  have hbw := source.molecule.data.incidence.bondNumberWithin_univ
    source.molecule.wellFormed.bondOrientation
  have hbc : source.molecule.data.incidence.bondCount =
      source.molecule.data.incidence.bondEdges.card := by
    unfold RawIncidence.bondCount RawIncidence.bondEdges
    congr 1
  have hlines := bondEdges_card_add_lineCount source.molecule.wellFormed
  have hdef : source.molecule.data.incidence.recollisionNumber
      source.molecule.wellFormed.bondOrientation Finset.univ =
      (source.molecule.data.incidence.bondEdges.card : ℤ) -
        (source.molecule.data.incidence.atomCount : ℤ) +
          (source.molecule.data.incidence.bondComponentNumber Finset.univ : ℤ) := by
    unfold RawIncidence.recollisionNumber
    rw [hbw, hbc, Finset.card_univ, Identity.card]
  have hle := Int.self_le_toNat (source.molecule.data.incidence.recollisionNumber
    source.molecule.wellFormed.bondOrientation Finset.univ)
  have hcast : ((source.molecule.data.incidence.recollisionNumber
      source.molecule.wellFormed.bondOrientation Finset.univ).toNat : ℤ) ≤
      (source.molecule.definition71Rho : ℤ) := by exact_mod_cast hrec
  have hcomp : (0 : ℤ) ≤ (source.molecule.data.incidence.bondComponentNumber Finset.univ : ℤ) :=
    Int.natCast_nonneg _
  omega

/-- **The deletion half and the full monovariant**: after a deletion prefix of
a full source and a cut molecule of its target with pairwise disjoint
elementary components covering the atoms and `DeadWitnessed`,
`#{2,33} + #deleted ≤ ρ + #ee + #{4,44}` (the paper's (9.57), with the deleted
O-atoms, each of which lowers `3|M| − |E*|` by one). -/
theorem sum_posShape_add_deleted_le (source : InitialGainMolecule) {T : MoleculeData}
    (trace : ODeletionPrefix source.molecule.data T) (hfull : source.molecule.data.IsFull)
    (mol : T.incidence.CutMolecule)
    (hpair : mol.Pairwise fun X Y => Disjoint X.atoms Y.atoms) (hwit : mol.DeadWitnessed)
    (hunion : CutMolecule.atomsUnion mol = Finset.univ)
    (helem : ∀ X ∈ mol, X.IsElementary) :
    (mol.map posShape).sum +
        (source.molecule.data.incidence.atomCount - T.incidence.atomCount) ≤
      source.definition71Rho + GoodnessContext.emptyEndCount T.incidence +
        (mol.map negShape).sum := by
  have twf := trace.target_wellFormed
  have hTfull : T.IsFull := trace.target_isFull hfull
  have hmono := atomCount_add_sum_posShape_le twf.linePathWellFormed twf.parentAcyclic hTfull
    twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts mol hpair hwit hunion helem
  have hT := bondEdges_card_add_lineCount twf
  have hlines : source.molecule.data.incidence.lineCount = T.incidence.lineCount := by
    simpa only [Identity.card] using Fintype.card_congr trace.lineEquiv
  have hatoms : T.incidence.atomCount ≤ source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_le_of_embedding trace.retainedAtomEmbedding
  have hS := atomCount_le_lineCount_add_definition71Rho source
  omega

end

end Boltzmann.Molecule.RawIncidence.Eq954
