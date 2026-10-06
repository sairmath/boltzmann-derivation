module

public import Boltzmann.Molecule.Cutting.Proposition1210MarkedUnionRealization
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# The actual `{4}` count in one Proposition 12.10 run

The component budget here is the original bond-component quotient of the
whole incidence, including isolated atoms.  A `{4}` step can occur only when
every surviving atom has degree four.  Thus the original component of the
atom cut at that step is still wholly present, and that same component cannot
support a later `{4}` step.  This argument uses the given indexed UP run and
works for both C- and O-atoms.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- At a real `{4}` step, the cut atom's entire original bond component is
still present in the pre-cut state. -/
private theorem p1210_four_original_component_in_remaining (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    {i : ℕ} (hi : i < R.length) {a : M.Atom}
    (hfour : M.PieceIsFour (R.state i).remaining (R.piece i))
    (ha : a ∈ R.piece i) :
    M.toyBondComponentAtoms Finset.univ
        (M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩) ⊆
      (R.state i).remaining := by
  classical
  have hcTop : M.NoCTopFixedEnd :=
    M.p1210_noCTopFixedEnd_of_isFull h.split.full
  have hinv := R.invariants h.linePath h.acyclic h.regular
    h.topPorts h.bottomPorts hcTop (Nat.le_of_lt hi)
  have step := R.isStep i hi
  have hall := M.toyUpStep_allDegreeFour_of_pieceIsFour
    h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
    step hinv.1 hinv.2 hfour
  have haRemaining : a ∈ (R.state i).remaining :=
    toyUpStep_cut_subset step hinv.1 ha
  exact (M.toy_allDegreeFour_original_component
    h.linePath h.regular h.topPorts h.bottomPorts hall haRemaining).1

/-- Two actual `{4}` atoms in the same original bond component coincide.
This derives the formerly assumed `hfours` for the very same UP run. -/
theorem p1210_actual_four_atoms_unique_same_component (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    (a : M.Atom)
    (ha : a ∈ M.p1210FourAtoms
      (p1210StepState R.length R.state) (p1210StepPiece R.length R.piece))
    (b : M.Atom)
    (hb : b ∈ M.p1210FourAtoms
      (p1210StepState R.length R.state) (p1210StepPiece R.length R.piece))
    (hsame : M.SameBondComponentWithin Finset.univ
      ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩) :
    a = b := by
  classical
  obtain ⟨i, hfourI, haPiece⟩ :=
    (M.mem_p1210FourAtoms (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece) a).mp ha
  obtain ⟨j, hfourJ, hbPiece⟩ :=
    (M.mem_p1210FourAtoms (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece) b).mp hb
  change M.PieceIsFour (R.state i.1).remaining (R.piece i.1) at hfourI
  change M.PieceIsFour (R.state j.1).remaining (R.piece j.1) at hfourJ
  change a ∈ R.piece i.1 at haPiece
  change b ∈ R.piece j.1 at hbPiece
  have hclass : M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩ =
      M.atomBondComponent Finset.univ ⟨b, Finset.mem_univ b⟩ :=
    (M.bondComponentMk_eq_iff Finset.univ _ _).mpr hsame
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hremaining := M.p1210_four_original_component_in_remaining
      h R j.2 hfourJ hbPiece
    have haComponent : a ∈ M.toyBondComponentAtoms Finset.univ
        (M.atomBondComponent Finset.univ ⟨b, Finset.mem_univ b⟩) :=
      (M.toy_mem_bondComponentAtoms Finset.univ _
        ⟨a, Finset.mem_univ a⟩).mpr hclass
    have haLater : a ∈ (R.state j.1).remaining := hremaining haComponent
    have hbetween : M.UpRun (R.state (i.1 + 1)) (R.state j.1) :=
      R.upRunBetween (by omega) (Nat.le_of_lt j.2)
    have haAfter : a ∈ (R.state (i.1 + 1)).remaining :=
      M.upRun_remaining_subset hbetween haLater
    exact False.elim ((R.isStep i.1 i.2).notMem_remaining_of_mem_cut
      haPiece haAfter)
  · have hindices : i = j := Fin.ext hij
    rw [← hindices] at hbPiece
    obtain ⟨x, hsingleton, _⟩ := hfourI
    rw [hsingleton] at haPiece hbPiece
    exact (Finset.mem_singleton.mp haPiece).trans
      (Finset.mem_singleton.mp hbPiece).symm
  · have hremaining := M.p1210_four_original_component_in_remaining
      h R i.2 hfourI haPiece
    have hbComponent : b ∈ M.toyBondComponentAtoms Finset.univ
        (M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩) :=
      (M.toy_mem_bondComponentAtoms Finset.univ _
        ⟨b, Finset.mem_univ b⟩).mpr hclass.symm
    have hbLater : b ∈ (R.state i.1).remaining := hremaining hbComponent
    have hbetween : M.UpRun (R.state (j.1 + 1)) (R.state i.1) :=
      R.upRunBetween (by omega) (Nat.le_of_lt i.2)
    have hbAfter : b ∈ (R.state (j.1 + 1)).remaining :=
      M.upRun_remaining_subset hbetween hbLater
    exact False.elim ((R.isStep j.1 j.2).notMem_remaining_of_mem_cut
      hbPiece hbAfter)

/-- Proposition 12.10's actual `{4}` atoms are bounded by the original
whole-molecule component count, on the supplied legal run. -/
theorem p1210_actual_four_le_bondComponentNumber (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run) :
    (M.p1210FourAtoms (p1210StepState R.length R.state)
      (p1210StepPiece R.length R.piece)).card ≤
      M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
  apply M.p1210_four_le_bondComponentNumber
  intro a ha b hb hsame
  exact M.p1210_actual_four_atoms_unique_same_component h R a ha b hb hsame

/-- The first three clauses of (12.13), now all proved for the same complete
UP run, with no external `hfours` assumption. -/
theorem p1210_actual_complete_run_first_three (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run)
    (hfin : R.finalState.remaining = ∅) :
    (∀ a : M.Atom, ∃ i : Fin R.length,
        a ∈ p1210StepPiece R.length R.piece i) ∧
      (M.p1210ShapedPieces (p1210StepState R.length R.state)
        (p1210StepPiece R.length R.piece) M.PieceIsThirtyThreeB).card = 0 ∧
      (M.p1210ShapedPieces (p1210StepState R.length R.state)
        (p1210StepPiece R.length R.piece) M.PieceIsFortyFour).card = 0 ∧
      (M.p1210FourAtoms (p1210StepState R.length R.state)
        (p1210StepPiece R.length R.piece)).card ≤
        M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
  exact M.p1210_conclusion h R.length R.state R.piece R.start R.isStep hfin
    (M.p1210_actual_four_atoms_unique_same_component h R)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- For the actual marked free output, the `{4}` count of its one complete
legal UP run is bounded by the *source* component number of the marked union.
The split hypothesis can be supplied by the marked-cut realization lemmas. -/
theorem p1211MarkedFreeOutput_actual_four_le_original_components
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    {hbond : (data.p1211MarkedFreeOutput wf A X).incidence.BondOrientationWellFormed}
    {up down : Finset (data.p1211MarkedFreeOutput wf A X).incidence.Atom}
    (h : (data.p1211MarkedFreeOutput wf A X).incidence.p1210Hypotheses
      hbond up down)
    (R : (data.p1211MarkedFreeOutput wf A X).incidence.p1210Run)
    (hfin : R.finalState.remaining = ∅) :
    ((data.p1211MarkedFreeOutput wf A X).incidence.p1210FourAtoms
      (RawIncidence.p1210StepState R.length R.state)
      (RawIncidence.p1210StepPiece R.length R.piece)).card ≤
      data.incidence.bondComponentNumber
        (data.incidence.p1211MarkedUnion A X) := by
  let F := (data.p1211MarkedFreeOutput wf A X).incidence
  have hcount := F.p1210_actual_complete_run_first_three h R hfin
  rw [← data.p1211MarkedFreeOutput_componentNumber wf A X]
  simpa only [RawIncidence.atomFinset] using hcount.2.2.2

end
end Boltzmann.Molecule.MoleculeData
