module

public import Boltzmann.Molecule.Cutting.NoDegTwo
public import Boltzmann.Molecule.Cutting.TreeCount

/-!
# Proposition 12.2(3): the counts of a counted execution

Locked source: arXiv:2408.07818v3, Proposition 12.2(3), printed page 127:

> "(3) If `M` contains a cycle or contains at least two deg 3 atoms, then
> `#{33A} ≥ 1`.  If not (i.e. `M` is a tree and contains at most one deg 3
> atom), then all the elementary molecules are `{3}` molecules with at most one
> exception which might be a `{4}` molecule."

This module connects a counted execution to the two clauses of Proposition
12.2(2) that the argument on printed page 129 uses: a counted execution that
produces a `{4}` molecule comes from a full molecule, and it produces at most
one of them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- A counted execution is in particular an execution counting its `{4}`
molecules. -/
theorem upTrace_of_countedRun (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {st fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun st fin t f p) : M.UpTrace st fin f := by
  classical
  induction hrun with
  | nil st => exact UpTrace.nil st
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      refine UpTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, _⟩
      rw [hA] at hx
      exact absurd hx.symm (Finset.singleton_ne_empty x)
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ ih =>
      refine UpTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, hdegx⟩
      have hxn : x = n := Finset.singleton_inj.mp (hx.symm.trans hA)
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hx]; simp), hxn,
        hdeg] at hdegx
      omega
  | @cutThree st st' fin A t f p n hstep hA hdeg _ ih =>
      refine UpTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, hdegx⟩
      have hxn : x = n := Finset.singleton_inj.mp (hx.symm.trans hA)
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hx]; simp), hxn,
        hdeg] at hdegx
      omega
  | @cutFour st st' fin A t f p n hstep hA hdeg _ ih =>
      refine UpTrace.consFour hstep ⟨n, hA, ?_⟩ ih
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hA]; simp)]
      exact hdeg
  | @cutPair st st' fin A t f p m k hstep hA hmk _ ih =>
      refine UpTrace.consOther hstep ?_ ih
      rintro ⟨x, hx, _⟩
      have hcard : A.card = 2 := by rw [hA]; exact Finset.card_pair hmk
      rw [hx, Finset.card_singleton] at hcard
      omega

/-- **Proposition 12.2(2) for a counted execution.**  At most one `{4}` molecule
is produced. -/
theorem countFour_le_one (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun st fin t f p) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) : f ≤ 1 :=
  M.upTrace_count_le_one hpath hacyclic hreg htop hbottom hconn
    (M.upTrace_of_countedRun hpath hreg hrun) hinv hmono

/-- **Proposition 12.2(2) for a counted execution.**  A `{4}` molecule is
produced only from a full molecule. -/
theorem isFull_of_countFour_pos (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {st fin : UpState M} {t f p : ℕ} (hrun : M.CountedRun st fin t f p) :
    M.UpInvariant st → M.MonoProperty st → 0 < f → M.IsFull := by
  classical
  induction hrun with
  | nil _ => intro _ _ hf; omega
  | @bookkeeping st st' fin A t f p hstep _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        hf
  | @cutTwo st st' fin A t f p n hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        hf
  | @cutThree st st' fin A t f p n hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        hf
  | @cutFour st st' fin A t f p n hstep hA hdeg _ _ =>
      intro hinv hmono _
      refine M.isFull_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
        hstep hinv hmono ⟨n, hA, ?_⟩
      rw [M.pieceDegree_eq_degreeIn hpath hreg (by rw [hA]; simp)]
      exact hdeg
  | @cutPair st st' fin A t f p m k hstep _ _ _ ih =>
      intro hinv hmono hf
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        hf

/-! ## Proposition 12.2(3) -/

/-- All atoms have degree 4 exactly when no atom has degree 3, given that every
degree is 3 or 4. -/
theorem allDegreeFour_of_degreeThreeAtoms_empty (M : RawIncidence)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hzero : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card = 0)
    (a : M.Atom) : M.degreeIn Finset.univ a = 4 := by
  classical
  rcases hdeg a with h3 | h4
  · exfalso
    have hmem : a ∈ M.degreeThreeAtoms (Finset.univ : Finset M.Atom) := by
      unfold degreeThreeAtoms
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h3⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    exact Finset.notMem_empty a hmem
  · exact h4

/-- **Proposition 12.2(3), second half.**  On a tree with at most one degree-3
atom, every piece is a `{3}` molecule except for at most one `{4}` molecule: no
`{2}` and no `{33}` molecule is produced.

The hypothesis `htree` is the paper's "`|M| − #bond = 1`, with equality if and
only if `M` is a tree" for a connected molecule. -/
theorem counts_of_tree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcTop : M.NoCTopFixedEnd) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    {fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (htree : ((Finset.univ : Finset M.Atom).card : ℤ) =
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1)
    (hthree : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) :
    t = 0 ∧ p = 0 ∧ f ≤ 1 := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoProperty_initialUpState hcTop
  have hid := M.identity_twelve_one_initial hpath hacyclic hreg h104 hrun hfin
    hdeg
  have hfle := M.countFour_le_one hpath hacyclic hreg htop hbottom hconn hrun
    hinv hmono
  rcases Nat.eq_zero_or_pos
    (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card with hz | hpos
  · -- no degree-3 atom: the molecule is full and the run produces one {4}
    have hfull : M.IsFull :=
      (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp
        (fun a => by
          rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
          exact M.allDegreeFour_of_degreeThreeAtoms_empty hdeg hz a)
    have hone := M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop
      hbottom hconn hfull hne hcTop (M.upTrace_of_countedRun hpath hreg hrun)
      hfin
    rw [hz] at hid
    refine ⟨?_, ?_, by omega⟩ <;> omega
  · -- exactly one degree-3 atom: no {4} molecule is produced
    have hcard : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card = 1 :=
      by omega
    have hfzero : f = 0 := by
      by_contra hfne
      have hfull := M.isFull_of_countFour_pos hpath hacyclic hreg htop hbottom
        hconn hrun hinv hmono (Nat.pos_of_ne_zero hfne)
      obtain ⟨a, ha⟩ :=
        Finset.card_pos.mp (by rw [hcard]; omega :
          0 < (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card)
      have h3 : M.degreeIn Finset.univ a = 3 := by
        unfold degreeThreeAtoms at ha
        exact (Finset.mem_filter.mp ha).2
      have h4 : M.degree a = 4 :=
        (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr
          hfull a
      rw [M.degreeIn_univ_eq_degree hpath hacyclic a, h4] at h3
      omega
    rw [hcard, hfzero] at hid
    refine ⟨?_, ?_, by omega⟩ <;> omega

/-- **Proposition 12.2(3), first half.**  If the molecule carries a cycle, or at
least two degree-3 atoms, then a `{33}` molecule is produced.

The hypotheses `hle` and `hcycle` are the paper's "`|M| − #bond ≤ 1`, with
equality if and only if `M` is a tree" for a connected molecule. -/
theorem countPair_pos (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcTop : M.NoCTopFixedEnd) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    {fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hle : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1)
    (hcycle : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) ∨
      2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) :
    1 ≤ p := by
  classical
  by_contra hp
  have hp0 : p = 0 := by omega
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoProperty_initialUpState hcTop
  have hall : M.AllDegreeAtLeastThree (M.initialUpState).remaining := by
    intro a _
    rcases hdeg a with h3 | h4
    · exact le_of_eq h3.symm
    · exact h4 ▸ (by omega)
  have ht0 : t = 0 := M.countTwo_eq_zero_of_countPair_eq_zero hpath hacyclic
    hreg htop hbottom h104 hrun hinv hall hp0
  have hid := M.identity_twelve_one_initial hpath hacyclic hreg h104 hrun hfin
    hdeg
  rcases hcycle with hcyc | htwo
  · -- a cycle forces no degree-3 atom and no {4} molecule, contradicting (2)
    have hzero : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card = 0 ∧
        f = 0 := by
      constructor <;> omega
    have hfull : M.IsFull :=
      (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp
        (fun a => by
          rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
          exact M.allDegreeFour_of_degreeThreeAtoms_empty hdeg hzero.1 a)
    have hone := M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop
      hbottom hconn hfull hne hcTop (M.upTrace_of_countedRun hpath hreg hrun)
      hfin
    omega
  · omega


/-! ## Proposition 12.2(3), with the tree count discharged -/

/-- **Proposition 12.2(3), first half.**  If the molecule carries a cycle, or at
least two degree-3 atoms, then a `{33}` molecule is produced. -/
theorem proposition1223_first (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcTop : M.NoCTopFixedEnd) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    {fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (hcycle : ¬ M.IsTreeMolecule ∨
      2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) :
    1 ≤ p := by
  classical
  have hle := M.card_le_bondCount_add_one hpath hconn
  have hle' : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1 := by
    exact_mod_cast hle
  refine M.countPair_pos hpath hacyclic hreg htop hbottom h104 hconn hcTop hne
    hrun hfin hdeg hle' ?_
  rcases hcycle with hnotree | htwo
  · left
    have hiff := M.bondCount_add_one_eq_card_iff_isTree hpath hconn
    have hne' : M.stateBondCount (Finset.univ : Finset M.Atom) + 1 ≠
        (Finset.univ : Finset M.Atom).card := fun hEq => hnotree (hiff.mp hEq)
    have : ((Finset.univ : Finset M.Atom).card : ℤ) ≤
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) := by
      have : (Finset.univ : Finset M.Atom).card ≤
          M.stateBondCount (Finset.univ : Finset M.Atom) := by omega
      exact_mod_cast this
    exact this
  · exact Or.inr htwo

/-- **Proposition 12.2(3), second half.**  On a tree with at most one degree-3
atom every piece is a `{3}` molecule, except for at most one `{4}` molecule. -/
theorem proposition1223_second (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hcTop : M.NoCTopFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : UpState M}
    {t f p : ℕ} (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    (htree : M.IsTreeMolecule)
    (hthree : (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) :
    t = 0 ∧ p = 0 ∧ f ≤ 1 := by
  classical
  have hEq := (M.bondCount_add_one_eq_card_iff_isTree hpath hconn).mpr htree
  have hEq' : ((Finset.univ : Finset M.Atom).card : ℤ) =
      (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) + 1 := by
    exact_mod_cast hEq.symm
  exact M.counts_of_tree hpath hacyclic hreg htop hbottom h104 hconn hcTop hne
    hrun hfin hdeg hEq' hthree


end RawIncidence

end Boltzmann.Molecule
