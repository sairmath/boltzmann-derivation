module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveFirstMono

/-!
# Geometry of a frozen Stage 5 upper focus

The phase invariant contains only current carrier inclusion, closure under
surviving children and the two local fixed-end conditions. The actual first
cut produces it. The initial live focus remains frozen while its surviving
part shrinks; its original paths bound every later highest degree by three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Local geometric conditions of a current upper phase, with no assumed
run, selected next step, terminal state or output count. -/
structure proposition1218StageFivePhaseInvariant (M : RawIncidence)
    (S F : Finset M.Atom) : Prop where
  focus_subset : F ⊆ S
  closed : ∀ m ∈ F, ∀ k ∈ S, M.OvParentIn S m k → k ∈ F
  noBottom : M.NoCBottomFixedEndIn S F
  noTop : M.NoCTopFixedEndIn S (S \ F)

/-- Restriction preserves inclusion and actual child closure; the cut's
port geometry supplies its two new fixed-end conditions. -/
theorem proposition1218StageFivePhaseInvariant.after_cut
    {S F B : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    (fixed : M.NoCBottomFixedEndIn (S \ B) (F \ B) ∧
      M.NoCTopFixedEndIn (S \ B) ((S \ B) \ (F \ B))) :
    M.proposition1218StageFivePhaseInvariant (S \ B) (F \ B) := by
  refine ⟨?_, ?_, fixed.1, fixed.2⟩
  · intro a member
    obtain ⟨inF, notCut⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨inv.focus_subset inF, notCut⟩
  · intro m member k alive child
    exact Finset.mem_sdiff.mpr
      ⟨inv.closed m (Finset.mem_sdiff.mp member).1 k (Finset.mem_sdiff.mp alive).1
        (p1218_ovParentIn_mono Finset.sdiff_subset child), (Finset.mem_sdiff.mp alive).2⟩

/-- The same first cut supplies the complete local phase geometry on its
actual whole-state remainder and frozen initial live focus. -/
theorem p1218_stageFive_phaseInvariant_after_firstCut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S B : Finset M.Atom}
    (noTop : M.NoCTopFixedEndIn S S) {n : M.Atom} (alive : n ∈ S)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    M.proposition1218StageFivePhaseInvariant (S \ B)
      (M.proposition1218StageFiveLiveFocus S n \ B) := by
  classical
  obtain ⟨noBottom, noTopAfter⟩ := p1218_stageFive_firstCut_mono path acyclic regular
    top bottom noTop alive fullFocus cut
  refine ⟨?_, ?_, noBottom, noTopAfter⟩
  · intro a member
    obtain ⟨inFocus, notCut⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp inFocus).1, notCut⟩
  · intro m member k alive child
    exact Finset.mem_sdiff.mpr
      ⟨p1218_stageFive_focus_of_ovChildIn path (Finset.mem_sdiff.mp member).1
        (p1218_ovParentIn_mono Finset.sdiff_subset child), (Finset.mem_sdiff.mp alive).2⟩

/-- Once the original live focus is exhausted, the local top condition is
the global no-C-top condition needed for degree-two cleanup. -/
theorem proposition1218StageFivePhaseInvariant.noTop_of_focus_empty
    {S F : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    (empty : F = ∅) : M.NoCTopFixedEndIn S S := by
  simpa only [empty, Finset.sdiff_empty] using inv.noTop

/-- The last bond on the original live path supplies an already removed
parent of a highest remaining focus atom. Its degree is therefore at most
three in the actual current state, regardless of any later path breakage. -/
theorem p1218_stageFive_phase_highest_degree_le_three
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {S T : Finset M.Atom} {n m : M.Atom} (anchorCut : n ∉ T)
    (highest : M.IsHighestIn (M.proposition1218StageFiveLiveFocus S n ∩ T) m) :
    M.degreeIn T m ≤ 3 := by
  classical
  obtain ⟨inFocus, alive⟩ := Finset.mem_inter.mp highest.1
  have chain := (Finset.mem_filter.mp inFocus).2
  rcases Relation.ReflTransGen.cases_tail chain with equal | ⟨c, initialPath, edge⟩
  · exact False.elim (anchorCut (equal ▸ alive))
  · have missing : c ∉ T := by
      intro cAlive
      have inFocusC : c ∈ M.proposition1218StageFiveLiveFocus S n :=
        Finset.mem_filter.mpr ⟨(M.p1218_mem_of_liveParent edge).1, initialPath⟩
      exact highest.2 c (Finset.mem_inter.mpr ⟨inFocusC, cAlive⟩)
        (p1218_precedes_of_liveDown (Relation.TransGen.single edge))
    obtain ⟨e, _, via⟩ := edge
    obtain ⟨p, owner, _, pEdge⟩ := M.exists_port_of_edgeAtAtomOnSide via.2.2
    apply M.degreeIn_le_three_of_broken path top bottom owner
    intro intact
    apply missing
    apply intact
    rw [pEdge]
    exact (M.r106_mem_segmentAtoms_of_parentVia via).1

/-- The current selected atom has degree at least two under the local
bottom condition, including at O-atoms by regularity. -/
theorem p1218_stageFive_phase_two_le_degree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S F : Finset M.Atom}
    (inv : M.proposition1218StageFivePhaseInvariant S F) {m : M.Atom} (member : m ∈ F) :
    2 ≤ M.degreeIn S m :=
  M.opt1_two_le_degreeIn path acyclic regular top bottom (inv.focus_subset member) member inv.noBottom

/-- The exact Two shape follows from current degree and local fixed-end
geometry, without a certificate for an elementary output. -/
theorem p1218_stageFive_phase_singleton_two
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {S F : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    {m : M.Atom} (member : m ∈ F) (degree : M.degreeIn S m = 2) :
    M.PieceIsTwo S {m} := by
  refine ⟨m, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic regular
    (inv.focus_subset member) degree ?_⟩
  intro kind
  refine ⟨.top, fun p owner fixed => ?_⟩
  cases side : M.portSide p with
  | top => rfl
  | bottom => exact False.elim (inv.noBottom p (owner ▸ member) (owner ▸ kind) side fixed)

end Boltzmann.Molecule.RawIncidence
