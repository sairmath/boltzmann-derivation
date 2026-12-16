module

public import Boltzmann.Molecule.Cutting.Prop1215IsolatedSweepEntry

/-!
# Y is retained and free along the same two actual inner sweeps

Use the existing local Option 1 degree-two step laws on each recorded
singleton. They preserve the full two-zone MONO invariant and all-port
freedom of Y, so no degree-two choice removes a Y atom. Middle-outside and
isolated bulk selections miss both zones. Consequently the exact two
traces returned by the actual inner prefix retain all of Y and its no-fixed
property, without assuming a legacy bulk UP/DOWN reachability witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

private theorem bulk_preserves
    (M : RawIncidence) (path : M.LinePathWellFormed) (C : M.Opt1Setup)
    (geometry : M.Opt1Geometry C) (S E : Finset M.Atom)
    (upOutside : ∀ a ∈ C.upZone, a ∉ E) (downOutside : ∀ a ∈ C.downZone, a ∉ E)
    (mono : M.Opt1MonoInvariant C ⟨S, .sweep⟩)
    (free : M.yfeNoFixedEndIn S (S ∩ C.Ycomp)) :
    M.Opt1MonoInvariant C ⟨S \ E, .sweep⟩ ∧
      M.yfeNoFixedEndIn (S \ E) ((S \ E) ∩ C.Ycomp) ∧ S ∩ C.Ycomp ⊆ S \ E := by
  have keepUp : ∀ a ∈ C.upZone, a ∈ S → a ∈ S \ E :=
    fun a zone alive => Finset.mem_sdiff.mpr ⟨alive, upOutside a zone⟩
  have keepDown : ∀ a ∈ C.downZone, a ∈ S → a ∈ S \ E :=
    fun a zone alive => Finset.mem_sdiff.mpr ⟨alive, downOutside a zone⟩
  refine ⟨⟨M.opt1NoCTop_off_zone path Finset.sdiff_subset geometry.topSegment keepUp mono.noTop,
    M.opt1NoCBottom_off_zone path Finset.sdiff_subset geometry.bottomSegment keepDown mono.noBottom⟩,
    M.yfe_noFixedEndIn_off_zones geometry Finset.sdiff_subset keepUp keepDown free, ?_⟩
  intro a member
  exact keepUp a (yfe_mem_upZone C (Finset.mem_inter.mp member).2) (Finset.mem_inter.mp member).1

/-- Every recorded degree-two sweep preserves both original zones and
all-port freedom of Y, and retains every Y atom present at its start. -/
theorem q1215_degreeTwoRun_Y_invariants
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (geometry : M.Opt1Geometry C)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    M.Opt1MonoInvariant C ⟨S, .sweep⟩ → M.yfeNoFixedEndIn S (S ∩ C.Ycomp) →
      M.Opt1MonoInvariant C ⟨T, .sweep⟩ ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧ S ∩ C.Ycomp ⊆ T := by
  induction trace with
  | nil S =>
      intro mono free
      exact ⟨mono, free, Finset.inter_subset_left⟩
  | @cons S T n rest member degree tail ih =>
      intro mono free
      have step : M.Opt1Step C ⟨S, .sweep⟩ {n} ⟨S.erase n, .sweep⟩ :=
        .sweepCut rfl (Finset.mem_inter.mp member).2 degree
      have nextMono := step.opt1MonoInvariant M path acyclic regular top bottom geometry mono
      have nextFree := M.yfe_step_noFixedEndIn path acyclic regular top bottom geometry step mono free
      have kept := M.yfe_step_ycomp_subset top bottom geometry step free
      rw [Finset.erase_eq] at nextMono nextFree kept
      obtain ⟨finalMono, finalFree, finalKept⟩ := ih nextMono nextFree
      refine ⟨finalMono, finalFree, ?_⟩
      intro a alive
      exact finalKept (Finset.mem_inter.mpr ⟨kept alive, (Finset.mem_inter.mp alive).2⟩)

/-- On the exact first and closing traces of the actual inner prefix,
Y stays whole and free and the terminal state has the full two-zone MONO invariant. -/
theorem q1215_option1_inner_traces_Y_invariants
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup) (geometry : M.Opt1Geometry C)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T) :
    M.Opt1MonoInvariant C ⟨T, .finished⟩ ∧
      M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧ C.Ycomp ⊆ T := by
  have oldFree (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  have initialMono : M.Opt1MonoInvariant C ⟨Finset.univ, .sweep⟩ :=
    ⟨fun p _ _ _ => oldFree p, fun p _ _ _ => oldFree p⟩
  have initialFree : M.yfeNoFixedEndIn Finset.univ (Finset.univ ∩ C.Ycomp) :=
    fun p _ => oldFree p
  obtain ⟨outsideMono, outsideFree, outsideKeeps⟩ := bulk_preserves M path C geometry Finset.univ C.outside
    (fun a member => (opt1_upZone_not_mem_cuts C geometry member).2.2.1)
    (fun a member => (opt1_downZone_not_mem_cuts C geometry member).2.2.1) initialMono initialFree
  obtain ⟨firstMono, firstFree, firstKeeps⟩ :=
    q1215_degreeTwoRun_Y_invariants M path acyclic regular top bottom C geometry first outsideMono outsideFree
  obtain ⟨isolatedMono, isolatedFree, isolatedKeeps⟩ := bulk_preserves M path C geometry S C.isolated
    (fun a member => (opt1_upZone_not_mem_cuts C geometry member).2.2.2)
    (fun a member => (opt1_downZone_not_mem_cuts C geometry member).2.2.2) firstMono firstFree
  obtain ⟨finalMono, finalFree, finalKeeps⟩ :=
    q1215_degreeTwoRun_Y_invariants M path acyclic regular top bottom C geometry last isolatedMono isolatedFree
  refine ⟨⟨finalMono.noTop, finalMono.noBottom⟩, finalFree, ?_⟩
  intro a inY
  have afterOutside := outsideKeeps (Finset.mem_inter.mpr ⟨Finset.mem_univ a, inY⟩)
  have afterFirst := firstKeeps (Finset.mem_inter.mpr ⟨afterOutside, inY⟩)
  have afterIsolated := isolatedKeeps (Finset.mem_inter.mpr ⟨afterFirst, inY⟩)
  exact finalKeeps (Finset.mem_inter.mpr ⟨afterIsolated, inY⟩)

end Boltzmann.Molecule.RawIncidence
