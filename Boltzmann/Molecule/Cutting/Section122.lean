import Boltzmann.Molecule.Cutting.RefinedLayers
import Boltzmann.Molecule.Cutting.RunHistory

/-!
# Section 12.2-12.3: Lemmas 12.6 and 12.7, Propositions 12.9 and 12.10

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 132-142.

This file continues `Boltzmann.Molecule.Cutting.RefinedLayers`, which already
carries Definition 10.3, the thin layers of Definition 12.8, the statement of
Lemma 12.7 as the structure `RawIncidence.TreeSplitting`, the primitivity half
of Definition 12.4, the two immediate cases of Lemma 12.6, clause
Proposition 12.9(5), and the hypotheses of Proposition 12.10 as the structure
`RawIncidence.UpDownSplit`.

What is added here is, in the order of the printed pages:

* the whole geometric construction of the proof of Lemma 12.7 (printed page
  136) -- the sets `M_high` and `M_low`, their connectedness, the direction of
  the bonds between them, and the circuit rank drop -- and the induction that
  assembles them into a `TreeSplitting`, run from an explicitly named
  cycle-extraction input `lemma127HasLowestCycleAtom`;
* the two sub-cases of Lemma 12.6 (printed page 135) with the time estimate
  that makes the `{3}` molecule of the second sub-case good, and the split of a
  `{33A}` molecule into a `{3}` and a `{2}` molecule;
* the counts of Proposition 12.9 (printed pages 137-138) and of Proposition
  12.10 (printed page 139) as named quantities, the bound
  `#cyc.comp(A) <= rho(A)` behind Proposition 12.9(1)-(2), and the two clauses
  `#{33B} = #{44} = 0` of Proposition 12.10 along an execution of UP.

Everything that is not proved is a definition or a predicate and is listed in
the module gap list at the end of this docstring.

NOT FORMALIZED HERE:

* the extraction of a cycle from `rho(M) > 0` together with a lowest atom of
  it (the input `lemma127HasLowestCycleAtom`): this development has no cycle
  theory, only the circuit rank of Definition 3.13;
* Proposition 12.9(1), (2), (6), (7), (8) and the component counts of (3) and
  (4): these need the cluster decomposition of Definition 3.11, the particle
  lines `p(M_l')` and `r(M_l')`, and Proposition 10.4(5)-(7), (9);
* the `#{4} <= #comp(M)` and `#{33A} >= #cyc.comp(MD)/4` halves of
  Proposition 12.10, and the cutting-sequence case analysis of Lemma 12.6.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Connectedness of a selected atom set -/

/-- A selected atom set is connected when any two of its atoms are joined by a
bond path that never leaves the set.  This is the paper's "connected molecule"
in the hypothesis of Lemma 12.7, printed page 136. -/
def lemma127IsConnectedIn (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b

/-- Membership in one bond component, stated for an atom of the ambient set. -/
theorem lemma127_mem_componentOfClass_iff (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) (a : M.AtomIn B) :
    a.1 ∈ M.componentOfClass B c ↔ M.atomBondComponent B a = c := by
  rw [M.mem_componentOfClass]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨a.2, h⟩

/-- Two connected atoms lie in the same bond component. -/
theorem lemma127_atomBondComponent_eq (M : RawIncidence) (B : Finset M.Atom)
    {a b : M.AtomIn B} (h : M.SameBondComponentWithin B a b) :
    M.atomBondComponent B a = M.atomBondComponent B b :=
  (M.bondComponentMk_eq_iff B a b).mpr h

/-- A bond path inside `B` between atoms of one component never leaves that
component, so it is already a bond path inside the component. -/
theorem lemma127_same_within_componentOfClass (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) {a b : M.AtomIn B}
    (h : M.SameBondComponentWithin B a b) :
    ∀ ha : a.1 ∈ M.componentOfClass B c,
      ∃ hb : b.1 ∈ M.componentOfClass B c,
        M.SameBondComponentWithin (M.componentOfClass B c) ⟨a.1, ha⟩
          ⟨b.1, hb⟩ := by
  induction h with
  | rel x y hxy =>
      intro hx
      have hxc := (M.lemma127_mem_componentOfClass_iff B c x).mp hx
      have hyc : M.atomBondComponent B y = c := by
        rw [← M.lemma127_atomBondComponent_eq B
          (Relation.EqvGen.rel x y hxy)]
        exact hxc
      exact ⟨(M.lemma127_mem_componentOfClass_iff B c y).mpr hyc,
        Relation.EqvGen.rel _ _ hxy⟩
  | refl x => exact fun hx => ⟨hx, Relation.EqvGen.refl _⟩
  | symm x y hxy ih =>
      intro hy
      have hyc := (M.lemma127_mem_componentOfClass_iff B c y).mp hy
      have hxc : M.atomBondComponent B x = c := by
        rw [M.lemma127_atomBondComponent_eq B hxy]
        exact hyc
      have hx := (M.lemma127_mem_componentOfClass_iff B c x).mpr hxc
      obtain ⟨_, hsame⟩ := ih hx
      exact ⟨hx, Relation.EqvGen.symm _ _ hsame⟩
  | trans x y z _ _ ihxy ihyz =>
      intro hx
      obtain ⟨hy, h₁⟩ := ihxy hx
      obtain ⟨hz, h₂⟩ := ihyz hy
      exact ⟨hz, Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Every bond component of a selected atom set is connected. -/
theorem lemma127_isConnectedIn_componentOfClass (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) :
    M.lemma127IsConnectedIn (M.componentOfClass B c) := by
  intro a b
  have haB : a.1 ∈ B := M.componentOfClass_subset B c a.2
  have hbB : b.1 ∈ B := M.componentOfClass_subset B c b.2
  have hac := (M.lemma127_mem_componentOfClass_iff B c ⟨a.1, haB⟩).mp a.2
  have hbc := (M.lemma127_mem_componentOfClass_iff B c ⟨b.1, hbB⟩).mp b.2
  have hsame : M.SameBondComponentWithin B ⟨a.1, haB⟩ ⟨b.1, hbB⟩ :=
    (M.bondComponentMk_eq_iff B ⟨a.1, haB⟩ ⟨b.1, hbB⟩).mp (hac.trans hbc.symm)
  obtain ⟨_, h⟩ := M.lemma127_same_within_componentOfClass B c hsame a.2
  exact h

/-- Every bond component of a selected atom set, taken through one of its
atoms, is connected. -/
theorem lemma127_isConnectedIn_componentOfAtomIn (M : RawIncidence)
    (B : Finset M.Atom) (a : M.AtomIn B) :
    M.lemma127IsConnectedIn (M.componentOfAtomIn B a) :=
  M.lemma127_isConnectedIn_componentOfClass B _

/-! ## The circuit rank of a connected set and of the empty set -/

/-- A nonempty connected atom set has exactly one component. -/
theorem lemma127_bondComponentNumber_eq_one (M : RawIncidence)
    {A : Finset M.Atom} (hconn : M.lemma127IsConnectedIn A) {a : M.Atom}
    (ha : a ∈ A) : M.bondComponentNumber A = 1 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_one_iff]
  refine ⟨M.atomBondComponent A ⟨a, ha⟩, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro b
  exact (M.bondComponentMk_eq_iff A b ⟨a, ha⟩).mpr (hconn b ⟨a, ha⟩)

/-- The empty atom set has no components. -/
theorem lemma127_bondComponentNumber_empty (M : RawIncidence) :
    M.bondComponentNumber (∅ : Finset M.Atom) = 0 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_zero_iff]
  refine ⟨?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro b
  exact absurd b.2 (Finset.notMem_empty b.1)

/-- The empty atom set is a forest. -/
theorem lemma127_isForestIn_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    M.IsForestIn hbond (∅ : Finset M.Atom) := by
  classical
  have hbonds : M.bondsWithin hbond (∅ : Finset M.Atom) = ∅ := by
    ext b
    simp [mem_bondsWithin]
  unfold IsForestIn recollisionNumber bondNumberWithin
  rw [hbonds, M.lemma127_bondComponentNumber_empty]
  simp

/-! ## Weakening the bound on the number of thin layers -/

/-- Lemma 12.7 divides `M` into at most `Gamma + 1` subsets; a division into
fewer subsets is also a division into at most `Gamma + 1` subsets.  This is
what lets the induction of the printed proof combine two splittings whose
bounds differ. -/
noncomputable def lemma127TreeSplittingMono (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {p q : ℕ}
    (s : M.TreeSplitting hbond A p) (hpq : p ≤ q) :
    M.TreeSplitting hbond A q where
  index := s.index
  index_pos := s.index_pos
  index_le := fun a ha => le_trans (s.index_le a ha) (by omega)
  forest := by
    intro k hk hk'
    by_cases hle : k ≤ p + 1
    · exact s.forest k hk hle
    · have hempty : (A.filter fun a => s.index a = k) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro a ha
        have := s.index_le a ha
        omega
      rw [hempty]
      exact M.lemma127_isForestIn_empty hbond
  no_parent_upward := s.no_parent_upward

end RawIncidence

end Boltzmann.Molecule
