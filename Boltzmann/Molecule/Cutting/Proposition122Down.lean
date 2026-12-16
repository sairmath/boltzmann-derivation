module

public import Boltzmann.Molecule.Cutting.Prop122Down
public import Boltzmann.Molecule.Cutting.Proposition122

/-!
# Proposition 12.2 for the dual algorithm DOWN, bundled

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "Then after applying algorithm UP to `M` (and same for DOWN)"

and Definition 12.1, printed page 127:

> "We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc.  It applies to any molecule that
> has no C-bottom fixed end."

This module packages clauses (2) and (3) of Proposition 12.2 for one complete
execution of DOWN, mirroring `Proposition122.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- **Proposition 12.2(2) and (3) for one complete execution of DOWN.** -/
theorem proposition122Down_of_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) {fin : DownState M}
    {t f p : ℕ} (hrun : M.DownCountedRun (M.initialDownState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    f ≤ 1 ∧ (f = 1 ↔ M.IsFull) ∧
      ((¬ M.IsTreeMolecule ∨
        2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) →
        1 ≤ p) ∧
      ((M.IsTreeMolecule ∧
        (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) →
        t = 0 ∧ p = 0 ∧ f ≤ 1) := by
  classical
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono := M.monoDownProperty_initialDownState hcBottom
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact M.downCountFour_le_one hpath hacyclic hreg htop hbottom hconn hrun
      hinv hmono
  · constructor
    · intro hf
      exact M.downIsFull_of_countFour_pos hpath hacyclic hreg htop hbottom
        hconn hrun hinv hmono (by omega)
    · intro hfull
      exact M.downTrace_count_eq_one_of_isFull hpath hacyclic hreg htop hbottom
        hconn hfull hne hcBottom (M.downTrace_of_countedRun hpath hreg hrun)
        hfin
  · intro hcycle
    exact M.downProposition1223_first hpath hacyclic hreg htop hbottom h104
      hconn hcBottom hne hrun hfin hdeg hcycle
  · rintro ⟨htree, hthree⟩
    exact M.downProposition1223_second hpath hacyclic hreg htop hbottom h104
      hconn hcBottom hne hrun hfin hdeg htree hthree

/-- **Proposition 12.2 for DOWN.**  On a molecule with no C-bottom fixed end,
DOWN has a complete execution satisfying clauses (2) and (3). -/
theorem proposition122Down (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hconn : M.IsOvConnected Finset.univ)
    (hcBottom : M.NoCBottomFixedEnd)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    ∃ (fin : DownState M) (t f p : ℕ),
      M.DownCountedRun (M.initialDownState) fin t f p ∧ fin.remaining = ∅ ∧
      f ≤ 1 ∧ (f = 1 ↔ M.IsFull) ∧
      ((¬ M.IsTreeMolecule ∨
        2 ≤ (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card) →
        1 ≤ p) ∧
      ((M.IsTreeMolecule ∧
        (M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card ≤ 1) →
        t = 0 ∧ p = 0 ∧ f ≤ 1) := by
  classical
  have hinv : M.DownInvariant (M.initialDownState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  obtain ⟨fin, t, f, p, hrun, hfin⟩ := M.downExists_countedRun hpath hacyclic
    hreg htop hbottom (M.initialDownState) hinv
    (M.monoDownProperty_initialDownState hcBottom)
  obtain ⟨h2, h2', h3, h3'⟩ := M.proposition122Down_of_countedRun hpath
    hacyclic hreg htop hbottom h104 hconn hcBottom hne hrun hfin hdeg
  exact ⟨fin, t, f, p, hrun, hfin, h2, h2', h3, h3'⟩

end RawIncidence

end Boltzmann.Molecule
