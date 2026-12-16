module

public import Boltzmann.Estimates.Prop1217NoneForestEntry
public import Boltzmann.Molecule.Cutting.Prop1215InnerSweepTwoReplay

/-!
# The none case sweeps only the actual upper boundary

The retained none-forest has a no-top-fixed guard on its whole carrier.
The genuine local degree-two erase law preserves that guard. Replay the
literal upper-only trace as elementary two-pieces, without introducing a
lower-boundary sweep or supposing the lowest thin fiber is empty.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Replay the same chosen degree-two atoms with a derived global no-top
guard. The allowed set is untouched, so this applies to upper-only cuts. -/
theorem q1217_noTop_degreeTwo_replay
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    M.NoCTopFixedEndIn S S →
      ∃ P : M.proposition1217Run, P.start = S ∧ P.remaining = T ∧
        P.steps = M.proposition1218DegreeTwoSteps S cuts ∧
        (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2) ∧ M.NoCTopFixedEndIn T T := by
  induction trace with
  | nil S =>
      intro noTop
      exact ⟨M.p1218_emptyRun S, rfl, rfl, rfl, by simp [p1218_emptyRun], noTop⟩
  | @cons S T n rest member degree tail ih =>
      intro noTop
      have alive := (Finset.mem_inter.mp member).2
      have next := M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
        (Finset.Subset.refl S) alive degree noTop
      rw [Finset.erase_eq] at next
      obtain ⟨tailRun, tailStart, tailRemaining, tailSteps, tailTwo, finalTop⟩ := ih next
      have sameSide (kind : M.atomKind n = .C) :
          ∃ s : Side, ∀ p : M.Port, M.portAtom p = n →
            M.portForm S p = .nonemptyEnd .fixed → M.portSide p = s := by
        refine ⟨.bottom, ?_⟩
        intro p owner fixed
        cases side : M.portSide p with
        | bottom => rfl
        | top => exact False.elim (noTop p (owner.symm ▸ alive) (owner.symm ▸ kind) side fixed)
      have two : M.PieceIsTwo S {n} :=
        ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic regular alive degree sameSide⟩
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let P := M.p1218_prependSingleton S n tailRun tailStart alive elementary
      refine ⟨P, rfl, ?_, ?_, ?_, finalTop⟩
      · exact (p1218_prependSingleton_remaining S n tailRun tailStart alive elementary).trans tailRemaining
      · change (S, {n}) :: tailRun.steps =
          (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest
        rw [tailSteps]
      · intro sa entry
        change sa ∈ (S, {n}) :: tailRun.steps at entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact two
        · exact tailTwo sa entry

/-- Execute exactly the upper-only terminal sweep prescribed when the
lower selection is none. Every actual step is Two and costs zero Four/33A. -/
theorem q1217_none_upper_degreeTwo_exists
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement) (upper : ThinLayer layers.bounds)
    (S : Finset M.Atom) (noTop : M.NoCTopFixedEndIn S S) :
    ∃ (cuts : List M.Atom) (T : Finset M.Atom) (P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper) S cuts T ∧
      (∀ a ∈ R.atomsAtThin upper ∩ T, M.degreeIn T a ≠ 2) ∧
      P.start = S ∧ P.remaining = T ∧ P.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.fourCount = 0 ∧ P.thirtyThreeACount = 0 ∧ M.NoCTopFixedEndIn T T := by
  obtain ⟨cuts, T, trace, terminal⟩ :=
    M.section15MaintrDegreeTwo_exists_terminal (R.atomsAtThin upper) S
  obtain ⟨P, start, remaining, steps, two, finalTop⟩ :=
    q1217_noTop_degreeTwo_replay path acyclic regular top bottom trace noTop
  exact ⟨cuts, T, P, trace, terminal, start, remaining, steps, two,
    p1218_run_fourCount_eq_zero_of_two P two,
    p1218_run_thirtyThreeACount_eq_zero_of_two P two, finalTop⟩

end Boltzmann.HardSphere
