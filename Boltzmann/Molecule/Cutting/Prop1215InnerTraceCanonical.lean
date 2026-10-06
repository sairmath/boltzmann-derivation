module

public import Boltzmann.Molecule.Cutting.Prop1215FullOneBondAttachment
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceStrongCleanup

/-!
# Source forests give a canonical UD partition on the actual trace terminal

Unique attachment descends to retained subsets. Apply that to the original
Y-to-thin-U attachment and use the full-one-bond theorem for the added part.
Together with the three source forests, the two exact traces' bookkeeping
and MONO laws prove every canonical UD clause on their terminal partition.
No terminal forest, terminal attachment or legacy reachability is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- Restricting both disjoint parts preserves their unique attachment;
any path in a retained component is still a path in its original component. -/
theorem q1215_unique_attachment_restrict
    (hbond : M.BondOrientationWellFormed) {A B X Y : Finset M.Atom}
    (apart : Disjoint A B) (unique : M.ForestUnionUniqueAttachment hbond A B)
    (left : X ⊆ A) (right : Y ⊆ B) : M.ForestUnionUniqueAttachment hbond X Y := by
  have restrictedApart : Disjoint X Y := apart.mono left right
  have lift (e : M.BondEdge) (member : e ∈ M.forestUnionCrossing hbond X Y) :
      e ∈ M.forestUnionCrossing hbond A B ∧
        M.forestUnionSideAtom hbond X e = M.forestUnionSideAtom hbond A e := by
    rcases (M.forestUnion_mem_crossing_iff hbond restrictedApart e).mp member with
      ⟨parent, child⟩ | ⟨parent, child⟩
    · refine ⟨(M.forestUnion_mem_crossing_iff hbond apart e).mpr
        (Or.inl ⟨left parent, right child⟩), ?_⟩
      rw [M.forestUnion_sideAtom_of_mem hbond X parent,
        M.forestUnion_sideAtom_of_mem hbond A (left parent)]
    · refine ⟨(M.forestUnion_mem_crossing_iff hbond apart e).mpr
        (Or.inr ⟨right parent, left child⟩), ?_⟩
      rw [M.forestUnion_sideAtom_of_not_mem hbond X (Finset.disjoint_right.mp restrictedApart parent),
        M.forestUnion_sideAtom_of_not_mem hbond A (Finset.disjoint_right.mp apart (right parent))]
  intro e₁ member₁ e₂ member₂ h₁ h₂ connected
  obtain ⟨original₁, equal₁⟩ := lift e₁ member₁
  obtain ⟨original₂, equal₂⟩ := lift e₂ member₂
  have present₁ : M.forestUnionSideAtom hbond A e₁ ∈ A := by rw [← equal₁]; exact left h₁
  have present₂ : M.forestUnionSideAtom hbond A e₂ ∈ A := by rw [← equal₂]; exact left h₂
  apply unique e₁ original₁ e₂ original₂ present₁ present₂
  have path := M.forestUnion_sameBondComponentWithin_mono left connected
  simpa only [equal₁, equal₂] using path

/-- The literal Proposition 12.15 upper/lower partition of a supplied state. -/
noncomputable def q1215_option1_terminal_partition (C : M.Opt1Setup) (S : Finset M.Atom) :
    M.proposition1217UD :=
  { state := S
    upper := C.upSet S
    lower := C.downSet S
    union_eq := opt1_upSet_union_downSet C S
    disjoint_parts := M.ud_disjoint_udUpSet_udDownSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp S }

private theorem source_upper_forest
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (geometry : M.Opt1Geometry C) (T : Finset M.Atom)
    (forestUpper : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (forestLower : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (forestY : M.IsForestIn C.hbond C.Ycomp)
    (attachedY : M.ForestUnionUniqueAttachment C.hbond C.Ycomp (C.refinement.atomsAtThin C.zetaU)) :
    M.IsForestIn C.hbond (C.upSet T) := by
  have apart : Disjoint C.Ycomp (C.refinement.atomsAtThin C.zetaU) := by
    apply Finset.disjoint_left.mpr
    intro a inY upper
    exact (opt1_ycomp_not_mem_thin C geometry inY).1 upper
  have currentY := q1215_unique_attachment_restrict C.hbond apart attachedY
    (show T ∩ C.Ycomp ⊆ C.Ycomp from Finset.inter_subset_right)
    (show T ∩ C.refinement.atomsAtThin C.zetaU ⊆ C.refinement.atomsAtThin C.zetaU from Finset.inter_subset_right)
  have currentAdded := q1215_option1_added_part_unique_attachment path top bottom C geometry T
  have lowerForest : M.IsForestIn C.hbond (C.downPart T) :=
    M.opt1_isForestIn_of_subset C.hbond
      (show C.downPart T ⊆ C.refinement.atomsAtThin C.zetaD from Finset.inter_subset_right) forestLower
  have upperForest : M.IsForestIn C.hbond (C.upSet T) :=
    M.opt1_upSet_isForestIn (C := C) (state := T) geometry
      (M.opt1_isForestIn_of_subset C.hbond
        (show T ∩ C.refinement.atomsAtThin C.zetaU ⊆ C.refinement.atomsAtThin C.zetaU from Finset.inter_subset_right) forestUpper)
      (M.opt1_isForestIn_of_subset C.hbond
        (show T ∩ C.Ycomp ⊆ C.Ycomp from Finset.inter_subset_right) forestY)
      (M.opt1_addedPart_isForestIn (C := C) (state := T) lowerForest) currentY currentAdded
  exact upperForest

private theorem canonical_of_invariants
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (geometry : M.Opt1Geometry C) (T : Finset M.Atom)
    (hinv : M.Opt1Invariant C ⟨T, .finished⟩) (mono : M.Opt1MonoInvariant C ⟨T, .finished⟩)
    (forestLower : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (upperForest : M.IsForestIn C.hbond (C.upSet T)) :
    M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) := by
  dsimp only [proposition1217IsCanonicalUD, proposition1217IsUDMolecule, q1215_option1_terminal_partition]
  constructor
  · constructor
    · exact upperForest
    · constructor
      · apply M.opt1_downSet_isForestIn (C := C) (state := T) geometry
        · exact opt1_remaining_subset_band (M := M) C (st := ⟨T, .finished⟩) hinv (Or.inr (Or.inr (Or.inr rfl)))
        · exact M.opt1_isForestIn_of_subset C.hbond
            (show C.downPart T ⊆ C.refinement.atomsAtThin C.zetaD from Finset.inter_subset_right) forestLower
      · constructor
        · intro a member
          exact hinv.noDegTwo rfl a (M.ud_udUpSet_subset C.hbond C.refinement C.zetaD C.zetaU C.Ycomp T member)
        · constructor
          · intro a member
            exact hinv.noDegTwo rfl a (Finset.sdiff_subset (s := T) (t := C.upSet T) member)
          · exact M.opt1_downSet_not_parent_upSet (C := C) (state := T) geometry
              (opt1_remaining_subset_band (M := M) C (st := ⟨T, .finished⟩) hinv (Or.inr (Or.inr (Or.inr rfl))))
  · constructor
    · exact M.opt1_upSet_noCTopFixedEnd (C := C) (state := T) top bottom mono.noTop
    · exact opt1_downSet_noCBottomFixedEnd (M := M) C geometry (st := ⟨T, .finished⟩) hinv mono rfl

/-- Original thin-boundary/Y forests and original Y attachment derive
canonical UD geometry on the same actual inner-trace terminal. -/
theorem q1215_inner_traces_canonical
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (forestUpper : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (forestLower : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (forestY : M.IsForestIn C.hbond C.Ycomp)
    (attachedY : M.ForestUnionUniqueAttachment C.hbond C.Ycomp (C.refinement.atomsAtThin C.zetaU))
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) := by
  have hinv := q1215_option1_inner_traces_invariant C whole first last terminal
  obtain ⟨mono, _freeY, _keepY⟩ := q1215_option1_inner_traces_Y_invariants
    M path acyclic regular top bottom full C geometry first last
  have upperForest := source_upper_forest path top bottom geometry T forestUpper forestLower forestY attachedY
  exact canonical_of_invariants top bottom geometry T hinv mono forestLower upperForest

end Boltzmann.Molecule.RawIncidence
