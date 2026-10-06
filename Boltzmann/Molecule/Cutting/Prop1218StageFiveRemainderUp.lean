module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFinishing

/-!
# Actual UP on the remaining upper carrier with the original Four budget

The remaining state need only lie inside the original upper layer and have
no C-top fixed end. Construct its actual complete general C/O UP trace and
tally. The existing global full-component injection charges its Four cuts
to the original upper full-component counter, even after earlier cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Execute the remaining upper state and retain its literal UP records.
The original upper full budget and zero exceptional counts are derived
from this same execution, without any assumed output tally or budget. -/
theorem p1218_stageFive_remainder_up_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (inside : S ⊆ U.upper) (noTop : M.NoCTopFixedEndIn S S) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M)
      (T : M.proposition1217Tally),
      M.ToyUpRun (⟨S, ∅, ∅⟩ : UpState M) steps fin ∧ fin.remaining = ∅ ∧
      T.start = S ∧ T.steps = M.proposition1218UpCutSteps steps ∧
      T.fourCount = M.toyUpCount M.PieceIsFour steps ∧
      T.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      ∀ (d : ℕ) (D : M.SplittingData d),
        T.goodCount D = M.toyUpCount (fun Q A => M.IsGoodPiece Q A D) steps := by
  classical
  obtain ⟨steps, fin, T, trace, terminal, start, recorded, four, good⟩ :=
    proposition1218_up_exists_complete_tally path acyclic regular top bottom noTwo S noTop
  have inv : M.UpInvariant (⟨S, ∅, ∅⟩ : UpState M) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoProperty (⟨S, ∅, ∅⟩ : UpState M) := by
    constructor
    · intro p member
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have exceptional := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    path acyclic regular top bottom noTwo trace inv mono recorded
  refine ⟨steps, fin, T, trace, terminal, start, recorded, four, ?_,
    exceptional.1, exceptional.2, good⟩
  rw [four]
  exact proposition1218_upTrace_count_le_fullComponentNumber path acyclic regular top
    bottom trace.upTrace inv mono inside

end Boltzmann.Molecule.RawIncidence
