module

public import Boltzmann.Estimates.Prop1215ActualUpperSweepGuard
public import Boltzmann.Molecule.Cutting.Prop1215InnerSweepTwoReplay

/-!
# Replay the actual boundary-only degree-two sweep

The selected atoms belong to the upper or lower thin boundary, exactly as
in the original Option 1 sweep. Actual thin order preserves both directional
endpoint guards. Each recorded deletion is therefore a genuine elementary
two-piece, with its literal chronological state and no Four cost.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Replay a supplied actual boundary trace using only thin order and the
two endpoint guards. No segment-zone closure or assumption about Y is used. -/
theorem q1215_actual_boundary_degreeTwo_replay
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun
      (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T) :
    M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper) →
      M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower) →
      ∃ P : M.proposition1217Run, P.start = S ∧ P.remaining = T ∧
        P.steps = M.proposition1218DegreeTwoSteps S cuts ∧
        (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2) ∧
        M.NoCTopFixedEndIn T (T ∩ R.atomsAtThin upper) ∧
        M.NoCBottomFixedEndIn T (T ∩ R.atomsAtThin lower) := by
  induction trace with
  | nil S =>
      intro noTop noBottom
      exact ⟨M.p1218_emptyRun S, rfl, rfl, rfl, by simp [p1218_emptyRun], noTop, noBottom⟩
  | @cons S T n rest member degree tail ih =>
      intro noTop noBottom
      obtain ⟨boundary, alive⟩ := Finset.mem_inter.mp member
      have nextTop := q1215_thin_upper_noTop_erase_two path acyclic regular top bottom
        R ordered lower upper whole alive degree noTop
      have nextBottom := q1215_thin_lower_noBottom_erase_two M R path acyclic regular
        top bottom ordered lower upper whole alive degree noBottom
      rw [Finset.erase_eq] at nextTop nextBottom
      obtain ⟨tailRun, tailStart, tailRemaining, tailSteps, tailTwo, finalTop, finalBottom⟩ :=
        ih nextTop nextBottom
      have sameSide (kind : M.atomKind n = .C) :
          ∃ s : Side, ∀ p : M.Port, M.portAtom p = n →
            M.portForm S p = .nonemptyEnd .fixed → M.portSide p = s := by
        rcases Finset.mem_union.mp boundary with inUpper | inLower
        · refine ⟨.bottom, ?_⟩
          intro p owner fixed
          cases side : M.portSide p with
          | bottom => rfl
          | top =>
              exact False.elim (noTop p (owner.symm ▸ Finset.mem_inter.mpr ⟨alive, inUpper⟩)
                (owner.symm ▸ kind) side fixed)
        · refine ⟨.top, ?_⟩
          intro p owner fixed
          cases side : M.portSide p with
          | top => rfl
          | bottom =>
              exact False.elim (noBottom p (owner.symm ▸ Finset.mem_inter.mpr ⟨alive, inLower⟩)
                (owner.symm ▸ kind) side fixed)
      have two : M.PieceIsTwo S {n} :=
        ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic regular alive degree sameSide⟩
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let P := M.p1218_prependSingleton S n tailRun tailStart alive elementary
      refine ⟨P, rfl, ?_, ?_, ?_, finalTop, finalBottom⟩
      · exact (p1218_prependSingleton_remaining S n tailRun tailStart alive elementary).trans
          tailRemaining
      · change (S, {n}) :: tailRun.steps =
          (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest
        rw [tailSteps]
      · intro sa entry
        change sa ∈ (S, {n}) :: tailRun.steps at entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact two
        · exact tailTwo sa entry

/-- Construct a terminal actual boundary sweep, recording the same cuts,
literal elementary run, zero Four/33A cost, and both final endpoint guards. -/
theorem q1215_actual_boundary_degreeTwo_exists
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    (S : Finset M.Atom)
    (noTop : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower)) :
    ∃ (cuts : List M.Atom) (T : Finset M.Atom) (P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T ∧
      (∀ a ∈ (R.atomsAtThin upper ∪ R.atomsAtThin lower) ∩ T, M.degreeIn T a ≠ 2) ∧
      P.start = S ∧ P.remaining = T ∧
      P.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.fourCount = 0 ∧ P.thirtyThreeACount = 0 ∧
      M.NoCTopFixedEndIn T (T ∩ R.atomsAtThin upper) ∧
      M.NoCBottomFixedEndIn T (T ∩ R.atomsAtThin lower) := by
  obtain ⟨cuts, T, trace, terminal⟩ :=
    M.section15MaintrDegreeTwo_exists_terminal (R.atomsAtThin upper ∪ R.atomsAtThin lower) S
  obtain ⟨P, start, remaining, steps, two, finalTop, finalBottom⟩ :=
    q1215_actual_boundary_degreeTwo_replay path acyclic regular top bottom R ordered
      lower upper whole trace noTop noBottom
  exact ⟨cuts, T, P, trace, terminal, start, remaining, steps, two,
    p1218_run_fourCount_eq_zero_of_two P two,
    p1218_run_thirtyThreeACount_eq_zero_of_two P two, finalTop, finalBottom⟩

end Boltzmann.HardSphere
