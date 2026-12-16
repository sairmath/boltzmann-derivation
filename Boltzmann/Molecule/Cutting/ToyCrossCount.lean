module

public import Boltzmann.Molecule.Cutting.ToyMainInvariant
public import Boltzmann.Molecule.Cutting.ToyCrossEffects

/-!
# First breaking of the original cross bonds

Locked source: arXiv:2408.07818v3, printed pages 104--107 and 113.
Original `BondEdge` identities are retained throughout the main execution.
A bond is charged precisely at the first macro removing one of its endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The original upper/lower bonds whose two actual endpoints still survive. -/
noncomputable def toyLiveCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S : Finset M.Atom) :
    Finset M.BondEdge :=
  (M.toyCrossBonds orientation U D).filter fun e =>
    orientation.parentAtom e ∈ S ∧ orientation.childAtom e ∈ S

@[simp] theorem mem_toyLiveCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S : Finset M.Atom)
    (e : M.BondEdge) :
    e ∈ M.toyLiveCrossBonds orientation U D S ↔
      e ∈ M.toyCrossBonds orientation U D ∧
      orientation.parentAtom e ∈ S ∧ orientation.childAtom e ∈ S := by
  simp only [toyLiveCrossBonds, Finset.mem_filter]

/-- The actual original cross bonds broken by the displayed macro cut. -/
noncomputable def toyBrokenCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S A : Finset M.Atom) :
    Finset M.BondEdge :=
  M.toyLiveCrossBonds orientation U D S \
    M.toyLiveCrossBonds orientation U D (S \ A)

/-- The charge is made only while both endpoints survive, and at least one
is removed in this macro. A bond cut at both endpoints is still counted once. -/
theorem mem_toyBrokenCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S A : Finset M.Atom)
    (e : M.BondEdge) :
    e ∈ M.toyBrokenCrossBonds orientation U D S A ↔
      e ∈ M.toyLiveCrossBonds orientation U D S ∧
      (orientation.parentAtom e ∈ A ∨ orientation.childAtom e ∈ A) := by
  simp only [toyBrokenCrossBonds, Finset.mem_sdiff, mem_toyLiveCrossBonds]
  tauto

/-- Surviving bond identities decrease when the surviving atom carrier does. -/
theorem toyLiveCrossBonds_mono (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    {S T : Finset M.Atom} (h : T ⊆ S) :
    M.toyLiveCrossBonds orientation U D T ⊆ M.toyLiveCrossBonds orientation U D S := by
  intro e he
  obtain ⟨hc, hp, ht⟩ := (M.mem_toyLiveCrossBonds orientation U D T e).mp he
  exact (M.mem_toyLiveCrossBonds orientation U D S e).mpr ⟨hc, h hp, h ht⟩

@[simp] theorem toyLiveCrossBonds_univ (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    M.toyLiveCrossBonds orientation U D Finset.univ = M.toyCrossBonds orientation U D := by
  ext e
  simp

@[simp] theorem toyLiveCrossBonds_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    M.toyLiveCrossBonds orientation U D ∅ = ∅ := by
  ext e
  simp

/-- Exact local deletion accounting on the original bond identity carrier. -/
theorem toyBrokenCrossBonds_card (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S A : Finset M.Atom) :
    (M.toyBrokenCrossBonds orientation U D S A).card +
      (M.toyLiveCrossBonds orientation U D (S \ A)).card =
      (M.toyLiveCrossBonds orientation U D S).card := by
  exact Finset.card_sdiff_add_card_eq_card
    (M.toyLiveCrossBonds_mono orientation U D Finset.sdiff_subset)

/-- Each original bond is charged at most once. More precisely, its number
of charge events is one exactly if it was live initially and is no longer live. -/
theorem ToyMainRun.crossBond_first_break {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (e : M.BondEdge) :
    (steps.filter fun entry => e ∈ M.toyBrokenCrossBonds orientation U D
      entry.1.up.remaining entry.2.atoms).length =
      if e ∈ M.toyLiveCrossBonds orientation U D st.up.remaining \
          M.toyLiveCrossBonds orientation U D fin.up.remaining then 1 else 0 := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      have hnext := M.toyLiveCrossBonds_mono orientation U D hstep.remaining_subset
      have hfin := M.toyLiveCrossBonds_mono orientation U D tail.remaining_subset
      have hmem : e ∈ M.toyBrokenCrossBonds orientation U D st.up.remaining op.atoms ↔
          e ∈ M.toyLiveCrossBonds orientation U D st.up.remaining ∧
          e ∉ M.toyLiveCrossBonds orientation U D st'.up.remaining := by
        rw [toyBrokenCrossBonds, ← hstep.remaining_eq, Finset.mem_sdiff]
      by_cases hs : e ∈ M.toyLiveCrossBonds orientation U D st.up.remaining
      · by_cases hn : e ∈ M.toyLiveCrossBonds orientation U D st'.up.remaining
        · by_cases hf : e ∈ M.toyLiveCrossBonds orientation U D fin.up.remaining
          all_goals simp [hmem, hs, hn, hf, ih]
        · have hf : e ∉ M.toyLiveCrossBonds orientation U D fin.up.remaining :=
            fun he => hn (hfin he)
          simp [hmem, hs, hn, hf, ih]
      · have hn : e ∉ M.toyLiveCrossBonds orientation U D st'.up.remaining :=
          fun he => hs (hnext he)
        have hf : e ∉ M.toyLiveCrossBonds orientation U D fin.up.remaining :=
          fun he => hn (hfin he)
        simp [hmem, hs, hn, hf, ih]

/-- Summing actual first-break charges telescopes to the decrease in the
number of live original cross bonds. -/
theorem ToyMainRun.crossBond_count {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) :
    (steps.map fun entry => (M.toyBrokenCrossBonds orientation U D
      entry.1.up.remaining entry.2.atoms).card).sum +
      (M.toyLiveCrossBonds orientation U D fin.up.remaining).card =
      (M.toyLiveCrossBonds orientation U D st.up.remaining).card := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep _ ih =>
      have hlocal := M.toyBrokenCrossBonds_card orientation U D st.up.remaining op.atoms
      rw [← hstep.remaining_eq] at hlocal
      simp only [List.map_cons, List.sum_cons]
      omega

/-- In a completed main execution every original cross-bond identity is
charged at exactly one actual macro operation. -/
theorem ToyMainRun.crossBond_first_break_complete {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X (M.toyMainInitial) steps fin)
    (hfin : fin.up.remaining = ∅) {e : M.BondEdge}
    (he : e ∈ M.toyCrossBonds orientation U D) :
    (steps.filter fun entry => e ∈ M.toyBrokenCrossBonds orientation U D
      entry.1.up.remaining entry.2.atoms).length = 1 := by
  simpa [toyMainInitial, initialUpState, hfin, he] using run.crossBond_first_break orientation e

/-- The completed charge sum is the cardinality of the original cross-bond
carrier, with no loss from two endpoints removed in the same macro. -/
theorem ToyMainRun.crossBond_count_complete {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X (M.toyMainInitial) steps fin)
    (hfin : fin.up.remaining = ∅) :
    (steps.map fun entry => (M.toyBrokenCrossBonds orientation U D
      entry.1.up.remaining entry.2.atoms).card).sum =
      (M.toyCrossBonds orientation U D).card := by
  simpa [toyMainInitial, initialUpState, hfin] using run.crossBond_count orientation

end Boltzmann.Molecule.RawIncidence
