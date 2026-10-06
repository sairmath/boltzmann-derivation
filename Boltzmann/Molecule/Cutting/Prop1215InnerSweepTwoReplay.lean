module

public import Boltzmann.Molecule.Cutting.Prop1215IsolatedSweepEntry
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseCleanup

/-!
# The literal inner sweep consists of elementary two-pieces

The upper-or-Y zone keeps its no-top-fixed guard by the original segment
closure and local degree-two erase lemma. The lower thin boundary keeps
its no-bottom-fixed guard by actual thin order. Together these cover the
three-part band, so each chosen degree-two singleton is a genuine {2}.
Replay the same recorded cuts as an original chronological elementary run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The full source and upper-zone segment closure derive its initial
no-top-fixed guard after the middle-outside cut. -/
theorem q1215_option1_upZone_noTop_after_middle
    (M : RawIncidence) (path : M.LinePathWellFormed) (full : M.IsFull)
    (C : M.Opt1Setup)
    (segments : ∀ p : M.Port, M.portAtom p ∈ C.upZone → M.portSide p = .top →
      M.segmentAtoms (M.portEdge p) ⊆ C.upZone) :
    let S := Finset.univ \ C.outside
    M.NoCTopFixedEndIn S (S ∩ C.upZone) := by
  intro S
  apply M.opt1NoCTop_off_zone path (Finset.subset_univ S) segments
  · intro a member _
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro outside
    obtain ⟨middle, notY⟩ := Finset.mem_sdiff.mp outside
    rcases Finset.mem_union.mp member with inY | upper
    · exact notY inY
    · have same := (C.refinement.mem_atomsAtThin C.zetaU a).mp upper
      have strict := (C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp middle
      rw [same.2] at strict
      exact ThinLayer.lt_irrefl _ strict.2.2
  · intro p _ _ _ fixed
    rw [M.portForm_univ] at fixed
    exact M.isFull_iff_no_fixedEnd.mp full _ fixed

/-- A degree-two deletion anywhere preserves the upper-or-Y guard:
inside the zone use its local erase lemma, outside use segment closure. -/
theorem q1215_option1_upZone_noTop_erase_two
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup)
    (segments : ∀ p : M.Port, M.portAtom p ∈ C.upZone → M.portSide p = .top →
      M.segmentAtoms (M.portEdge p) ⊆ C.upZone)
    {S : Finset M.Atom} {n : M.Atom} (alive : n ∈ S) (degree : M.degreeIn S n = 2)
    (before : M.NoCTopFixedEndIn S (S ∩ C.upZone)) :
    M.NoCTopFixedEndIn (S.erase n) (S.erase n ∩ C.upZone) := by
  by_cases inZone : n ∈ C.upZone
  · have kept := M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
      Finset.inter_subset_left (Finset.mem_inter.mpr ⟨alive, inZone⟩) degree before
    have equal : (S ∩ C.upZone).erase n = S.erase n ∩ C.upZone := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_inter, and_assoc]
    rw [equal] at kept
    exact kept
  · apply M.opt1NoCTop_off_zone path (Finset.erase_subset n S) segments ?_ before
    intro a zone member
    exact Finset.mem_erase.mpr ⟨fun equal => inZone (equal ▸ zone), member⟩

/-- Both derived directional guards prove the shape of every recorded
degree-two singleton, preserving the exact chronological list. -/
theorem q1215_option1_inner_degreeTwo_run_two
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup)
    (ordered : ∀ a b : M.Atom, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (segments : ∀ p : M.Port, M.portAtom p ∈ C.upZone → M.portSide p = .top →
      M.segmentAtoms (M.portEdge p) ⊆ C.upZone)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    S ⊆ C.band → M.NoCTopFixedEndIn S (S ∩ C.upZone) →
      M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD) →
      ∃ R : M.proposition1217Run, R.start = S ∧ R.remaining = T ∧
        R.steps = M.proposition1218DegreeTwoSteps S cuts ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧
        M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
        M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) := by
  induction trace with
  | nil S =>
      intro _ noTop noBottom
      exact ⟨M.p1218_emptyRun S, rfl, rfl, rfl, by simp [p1218_emptyRun], noTop, noBottom⟩
  | @cons S T n rest member degree tail ih =>
      intro inBand noTop noBottom
      have alive := (Finset.mem_inter.mp member).2
      have nextTop := q1215_option1_upZone_noTop_erase_two M path acyclic regular top bottom
        C segments alive degree noTop
      have nextBottom := q1215_thin_lower_noBottom_erase_two M C.refinement path acyclic regular
        top bottom ordered C.zetaD C.zetaU whole alive degree noBottom
      rw [Finset.erase_eq] at nextTop nextBottom
      obtain ⟨tailRun, tailStart, tailRemaining, tailSteps, tailTwo, finalTop, finalBottom⟩ :=
        ih (Finset.sdiff_subset.trans inBand) nextTop nextBottom
      have sameSide (kind : M.atomKind n = .C) :
          ∃ s : Side, ∀ p : M.Port, M.portAtom p = n →
            M.portForm S p = .nonemptyEnd .fixed → M.portSide p = s := by
        have upperSide (zone : n ∈ C.upZone) :
            ∀ p : M.Port, M.portAtom p = n →
              M.portForm S p = .nonemptyEnd .fixed → M.portSide p = .bottom := by
          intro p owner fixed
          cases side : M.portSide p with
          | bottom => rfl
          | top =>
              exact False.elim (noTop p (owner.symm ▸ Finset.mem_inter.mpr ⟨alive, zone⟩)
                (owner.symm ▸ kind) side fixed)
        have lowerSide (zone : n ∈ C.refinement.atomsAtThin C.zetaD) :
            ∀ p : M.Port, M.portAtom p = n →
              M.portForm S p = .nonemptyEnd .fixed → M.portSide p = .top := by
          intro p owner fixed
          cases side : M.portSide p with
          | top => rfl
          | bottom =>
              exact False.elim (noBottom p (owner.symm ▸ Finset.mem_inter.mpr ⟨alive, zone⟩)
                (owner.symm ▸ kind) side fixed)
        rcases Finset.mem_union.mp (inBand alive) with boundary | inY
        · rcases Finset.mem_union.mp boundary with upper | lower
          · exact ⟨.bottom, upperSide (Finset.mem_union_right _ upper)⟩
          · exact ⟨.top, lowerSide lower⟩
        · exact ⟨.bottom, upperSide (Finset.mem_union_left _ inY)⟩
      have two : M.PieceIsTwo S {n} :=
        ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic regular alive degree sameSide⟩
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let R := M.p1218_prependSingleton S n tailRun tailStart alive elementary
      refine ⟨R, rfl, ?_, ?_, ?_, finalTop, finalBottom⟩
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

end Boltzmann.Molecule.RawIncidence
