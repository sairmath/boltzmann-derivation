module

public import Boltzmann.Molecule.Cutting.ToyLayerChainGoodness

/-!
# The explicit chain reader fails local momentum conservation

At each original lower-chain atom `i < n`, the existing incidence fibers identify its
two incoming edges and two outgoing edges. Every actual Definition 7.3
branch presentation lists these same edges, possibly in the opposite order.
For the existing `chainGoodnessReader`, the outgoing velocity sum minus the
incoming sum has coordinate zero equal to twice the positive edge spacing.

The result concerns this particular reader and every presentation of each
lower-chain atom `i < n`. It does not rule out another reader or trajectory for the chain,
and it does not imply that the separately defined input Q vanishes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open scoped NNReal

noncomputable section

private theorem sum_eq_of_pair_exhaustion
    {α β : Type*} [AddCommMonoid β] (f : α → β)
    {first second actualFirst actualSecond : α}
    (hne : actualFirst ≠ actualSecond)
    (hfirst : actualFirst = first ∨ actualFirst = second)
    (hsecond : actualSecond = first ∨ actualSecond = second) :
    f first + f second = f actualFirst + f actualSecond := by
  rcases hfirst with rfl | rfl <;> rcases hsecond with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact add_comm _ _
  · exact (hne rfl).elim

private theorem incoming_sum_eq_of_actual_edges
    {M : RawIncidence} {atom : M.Atom} (d : ℕ)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (z : Definition73AllEdgePhaseConfiguration d M)
    {first second : M.Edge}
    (hfirst : M.EdgeAtAtomOnSide atom .bottom first)
    (hsecond : M.EdgeAtAtomOnSide atom .bottom second)
    (hne : first ≠ second) :
    (presentation.incomingPhasePair z).1.2 +
      (presentation.incomingPhasePair z).2.2 = (z first).2 + (z second).2 := by
  have exhausted (edge : M.Edge) (he : M.EdgeAtAtomOnSide atom .bottom edge) :
      edge = M.portEdge presentation.bottomFirst ∨
        edge = M.portEdge presentation.bottomSecond := by
    obtain ⟨port, hatom, hside, hedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp he
    have hport := (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
    rcases presentation.bottom_exhaustive port hport with h | h
    · exact Or.inl (hedge.symm.trans (congrArg M.portEdge h))
    · exact Or.inr (hedge.symm.trans (congrArg M.portEdge h))
  exact sum_eq_of_pair_exhaustion (fun edge => (z edge).2)
    hne (exhausted first hfirst) (exhausted second hsecond)

private theorem outgoing_sum_eq_of_actual_edges
    {M : RawIncidence} {atom : M.Atom} (d : ℕ)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (z : Definition73AllEdgePhaseConfiguration d M)
    {first second : M.Edge}
    (hfirst : M.EdgeAtAtomOnSide atom .top first)
    (hsecond : M.EdgeAtAtomOnSide atom .top second)
    (hne : first ≠ second) :
    (presentation.outgoingPhasePair z).1.2 +
      (presentation.outgoingPhasePair z).2.2 = (z first).2 + (z second).2 := by
  have exhausted (edge : M.Edge) (he : M.EdgeAtAtomOnSide atom .top edge) :
      edge = M.portEdge presentation.topFirst ∨
        edge = M.portEdge presentation.topSecond := by
    obtain ⟨port, hatom, hside, hedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp he
    have hport := (M.mem_topPortsAt atom port).mpr ⟨hatom, hside⟩
    rcases presentation.top_exhaustive port hport with h | h
    · exact Or.inl (hedge.symm.trans (congrArg M.portEdge h))
    · exact Or.inr (hedge.symm.trans (congrArg M.portEdge h))
  exact sum_eq_of_pair_exhaustion (fun edge => (z edge).2)
    hne (exhausted first hfirst) (exhausted second hsecond)

/-- Each original lower-chain atom `i < n` admits the existing complete
four-port branch presentation. Its membership is not postulated. -/
theorem chain_lower_branchPresentation_nonempty
    (n : ℕ) {i : ℕ} (hi : i < n) :
    Nonempty ((raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) :=
  RawIncidence.Definition73AtomBranchPresentation.nonempty
    (raw n) (linePathWellFormed n (by omega)) (twoBottom n) _

/-- In every actual presentation of a lower-chain atom `i < n`, the original reader's
outgoing-minus-incoming velocity has the exact nonzero first coordinate. -/
theorem chainGoodnessReader_lower_momentum_defect
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) :
    (((presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1).1.2 +
        (presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1).2.2) -
      ((presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1).1.2 +
        (presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1).2.2))
      (⟨0, hd⟩ : Fin d) =
      2 * ((tau.1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
  have hin := incoming_sum_eq_of_actual_edges d presentation
    (chainGoodnessReader n tau d hd).1
    (spine_bottom_at n (a := i) (by omega)) (side_lower_bottom_at n hi)
    (by
      intro h
      have hv := congrArg (fun edge : (raw n).Edge => edge.val.val) h
      dsimp at hv
      omega)
  have hout := outgoing_sum_eq_of_actual_edges d presentation
    (chainGoodnessReader n tau d hd).1
    (spine_top_at n (a := i) (by omega)) (side_lower_top_at n hi)
    (by
      intro h
      have hv := congrArg (fun edge : (raw n).Edge => edge.val.val) h
      dsimp at hv
      omega)
  rw [hin, hout]
  simp only [chainGoodnessReader, chainGoodnessVelocity, PiLp.sub_apply,
    PiLp.add_apply, PiLp.single_apply, ite_true]
  push_cast
  ring

/-- The same original reader violates the necessary velocity-sum equality
at every lower-chain atom `i < n`, independently of its presentation order. -/
theorem chainGoodnessReader_lower_momentum_ne
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) :
    (presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1).1.2 +
      (presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1).2.2 ≠
    (presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1).1.2 +
      (presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1).2.2 := by
  intro heq
  have hdefect := chainGoodnessReader_lower_momentum_defect n hi tau d hd presentation
  rw [heq, sub_self] at hdefect
  have hpositive : 0 < 2 * ((tau.1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    have htau : (0 : ℝ) < tau.1 := tau.2
    positivity
  have hzero : 0 = 2 * ((tau.1 : ℝ) / (2 * ((n : ℝ) + 1))) := hdefect
  linarith

end
end Boltzmann.Molecule.ToyLayerChainFixture
