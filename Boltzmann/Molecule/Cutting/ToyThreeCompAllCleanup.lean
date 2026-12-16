module

public import Boltzmann.Molecule.Cutting.ToyThreeCompLoop

/-!
# Every actual degree-two cleanup segment

The existing cleanup invariant is propagated along a supplied legal trace,
rather than only along the trace constructed by the termination theorem.
The projected UP trace preserves the original ordered states and cuts.
Once the selected region and all degree-two atoms are gone, its remaining
carrier is exactly the complement of the existing marked closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A step staying in the cleanup stage is exactly a degree-two UP step;
its cut preserves the existing marked-closure complement. -/
theorem toyThreeComp_cleanup_step_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hinv : M.ToyThreeCompCleanupInvariant S A st)
    (hstep : M.ToyThreeCompStep st cut next) (hnext : next.stage = .cleanup) :
    M.UpStep st.up cut next.up ∧ M.ToyThreeCompCleanupInvariant S A next := by
  have hs := hinv.stage
  cases hstep with
  | select => contradiction
  | chooseThree hstage => simp [hs] at hstage
  | chooseAnyInOne hstage => simp [hs] at hstage
  | cutActive hstage => simp [hs] at hstage
  | finishSweep hstage => simp [hs] at hstage
  | chooseOneComponent => contradiction
  | finishCleanup => contradiction
  | @cutTwo n hstage hfocus hn hd =>
    have hup : M.UpStep st.up {n} ⟨st.up.remaining.erase n, ∅, ∅⟩ :=
      UpStep.degTwo hfocus hn hd
    have hcut := M.toyThreeComp_upStep_cut_subset_closure hpath hacyclic hC h104
      hAS hforest hA hAconn hdeg hup hinv.up (by rw [hinv.focus]; simp)
      hinv.remaining hinv.complement
    refine ⟨hup, hs, rfl, (Finset.erase_subset _ _).trans hinv.remaining, ?_,
      hup.upInvariant hinv.up,
      M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
        htop hbottom hup hinv.up hinv.mono⟩
    intro atom ha
    exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp ha).2
      (heq ▸ hcut (Finset.mem_singleton_self n)), hinv.complement ha⟩

/-- An arbitrary legal trace entirely in the cleanup stage has the exact
projected UP trace and preserves the invariant at every recorded state. -/
theorem ToyThreeCompRun.cleanup_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hinv : M.ToyThreeCompCleanupInvariant S A st)
    (hstage : ∀ entry ∈ steps, entry.1.stage = .cleanup)
    (hfinStage : fin.stage = .cleanup) :
    M.ToyUpRun st.up (steps.map fun e => (e.1.up, e.2)) fin.up ∧
      M.ToyThreeCompCleanupInvariant S A fin ∧
      ∀ entry ∈ steps, M.ToyThreeCompCleanupInvariant S A entry.1 := by
  induction hrun with
  | nil => exact ⟨ToyUpRun.nil _, hinv, by simp⟩
  | @cons st next fin cut rest hstep hrest ih =>
    have hnext : next.stage = .cleanup := by
      cases hrest with
      | nil => exact hfinStage
      | cons => exact hstage _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨hup, hinext⟩ := M.toyThreeComp_cleanup_step_spec hpath hacyclic hC
      htop hbottom h104 hAS hforest hA hAconn hdeg hinv hstep hnext
    obtain ⟨hraw, hfinal, hentries⟩ := ih hinext
      (fun entry he => hstage entry (List.mem_cons_of_mem _ he)) hfinStage
    refine ⟨ToyUpRun.cons hup hraw, hfinal, ?_⟩
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact hinv
    · exact hentries entry he

/-- The exact closure-complement conclusion uses the supplied final state,
the absence of the selected region, and the actual cleanup stopping rule. -/
theorem toyThreeComp_cleanup_remaining_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} (hAS : A ⊆ S) {fin : ToyThreeCompState M}
    (hinv : M.ToyThreeCompCleanupInvariant S A fin)
    (hregion : fin.up.remaining ∩ A = ∅)
    (hnoTwo : ∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2) :
    fin.up.remaining = S \ M.toyThreeClosure S A := by
  have hremoved : ∀ n ∈ A, n ∉ fin.up.remaining := by
    intro n hn hrem
    exact Finset.notMem_empty n (hregion ▸ Finset.mem_inter.mpr ⟨hrem, hn⟩)
  have hdegree : ∀ n ∈ fin.up.remaining, 3 ≤ M.degreeIn fin.up.remaining n := by
    intro n hn
    have hlo := M.two_le_degreeIn_of_monoProperty hpath hacyclic
      (M.isRegular_of_isCMolecule hC) htop hbottom hinv.mono hn
    have hne := hnoTwo n hn
    omega
  have hclosed := M.toyThreeClosure_removed_after_region_and_twos hpath hacyclic hC
    hAS hinv.remaining hremoved hdegree
  apply Finset.Subset.antisymm _ hinv.complement
  intro n hn
  exact Finset.mem_sdiff.mpr ⟨hinv.remaining hn, fun hc => hclosed n hc hn⟩

end Boltzmann.Molecule.RawIncidence
