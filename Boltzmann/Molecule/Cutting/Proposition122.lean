module

public import Boltzmann.Molecule.Cutting.RunHistory

/-!
# Proposition 12.2, bundled

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "Let `M` be any molecule as in Definition 12.1.  We may assume `M` is
> connected (otherwise consider each component of `M`).  Then after applying
> algorithm UP to `M` (and same for DOWN):
>   (1) We have the following monotonicity property (MONO) ...  In particular,
>       the molecule `M` is cut into elementary molecules, and
>       `#{33B} = #{44} = 0`.
>   (2) We have `#{4} ≤ 1`, and `#{4} = 1` if and only if `M` is full.
> In (3)–(4) below we assume `M` has no deg 2 atoms.
>   (3) If `M` contains a cycle or contains at least two deg 3 atoms, then
>       `#{33A} ≥ 1`.  If not (i.e. `M` is a tree and contains at most one deg 3
>       atom), then all the elementary molecules are `{3}` molecules with at most
>       one exception which might be a `{4}` molecule."

This module packages clauses (1) to (3) for one complete execution of UP, so
that Section 13 can consume a single statement.  Clause (4) is in
`Prop124.lean`, per sub-case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- **Proposition 12.2(1), (2) and (3) for one complete execution of UP.**

The degree hypothesis is the paper's standing assumption for (3), "we assume
`M` has no deg 2 atoms", together with the fact that every atom has degree at
most 4; (MONO) supplies the lower bound 2, so the remaining possibilities are
3 and 4. -/
theorem proposition122_of_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hcTop : M.NoCTopFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : UpState M}
    {t f p : ℕ} (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    (∀ {st₀ st₀' : UpState M} {A : Finset M.Atom},
        M.StepOccursIn (M.initialUpState) fin st₀ A st₀' → A.Nonempty →
        M.PieceIsElementary st₀.remaining A) ∧
      f ≤ 1 ∧ (f = 1 ↔ M.IsFull) ∧
      ((¬ M.IsTreeMolecule ∨
        2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) →
        1 ≤ p) ∧
      ((M.IsTreeMolecule ∧
        (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) →
        t = 0 ∧ p = 0 ∧ f ≤ 1) := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoProperty_initialUpState hcTop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st₀ st₀' A hocc hA
    exact M.upRun_pieceIsElementary hpath hacyclic hreg htop hbottom h104 hocc
      hinv hmono hA
  · exact M.countFour_le_one hpath hacyclic hreg htop hbottom hconn hrun hinv
      hmono
  · constructor
    · intro hf
      exact M.isFull_of_countFour_pos hpath hacyclic hreg htop hbottom hconn
        hrun hinv hmono (by omega)
    · intro hfull
      exact M.upTrace_count_eq_one_of_isFull hpath hacyclic hreg htop hbottom
        hconn hfull hne hcTop (M.upTrace_of_countedRun hpath hreg hrun) hfin
  · intro hcycle
    exact M.proposition1223_first hpath hacyclic hreg htop hbottom h104 hconn
      hcTop hne hrun hfin hdeg hcycle
  · rintro ⟨htree, hthree⟩
    exact M.proposition1223_second hpath hacyclic hreg htop hbottom h104 hconn
      hcTop hne hrun hfin hdeg htree hthree

/-- **Proposition 12.2 on a molecule as in Definition 12.1.**  UP has a complete
execution, and it satisfies clauses (1), (2) and (3). -/
theorem proposition122 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcTop : M.NoCTopFixedEnd) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    ∃ (fin : UpState M) (t f p : ℕ),
      M.CountedRun (M.initialUpState) fin t f p ∧ fin.remaining = ∅ ∧
      f ≤ 1 ∧ (f = 1 ↔ M.IsFull) ∧
      ((¬ M.IsTreeMolecule ∨
        2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) →
        1 ≤ p) ∧
      ((M.IsTreeMolecule ∧
        (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) →
        t = 0 ∧ p = 0 ∧ f ≤ 1) := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  obtain ⟨fin, t, f, p, hrun, hfin⟩ := M.exists_countedRun hpath hacyclic hreg
    htop hbottom (M.initialUpState) hinv (M.monoProperty_initialUpState hcTop)
  obtain ⟨_, h2, h2', h3, h3'⟩ := M.proposition122_of_countedRun hpath hacyclic
    hreg htop hbottom h104 hconn hcTop hne hrun hfin hdeg
  exact ⟨fin, t, f, p, hrun, hfin, h2, h2', h3, h3'⟩

end RawIncidence

end Boltzmann.Molecule
