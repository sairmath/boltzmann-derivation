module

public import Boltzmann.Molecule.Cutting.Prop1218FullComponents
public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocess

/-!
# Section 13.5, Stage 1: degree-two cleanup on the actual partition

Source: arXiv:2408.07818v3, printed pages 166--167.  After cutting the
selected two-connection atoms, Stage 1 repeatedly cuts any degree-two atom
in the entire surviving UD state.  The input below records the forest,
direction and fixed-end properties available before that cleanup, but does
not assume that degree-two atoms are absent or that the output is canonical.

The cross-layer argument uses the actual intact ov-segment: its intermediate
O-atoms all survive, and hence lie in one of the two parts.  A parent path
cannot travel from the lower part to the upper part without violating the
input prohibition on a lower-to-upper parent bond.  The same-layer degree-two
argument is reused from Option 1 and covers both C- and O-atoms.

The finite cleanup trace and its termination are the already existing
`Section15MaintrDegreeTwoRun`; no second execution relation is introduced.
The selected two-connection prefix and its charging estimates are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The Stage 1 invariants before degree-two cleanup.  Unlike canonical UD
structure, this allows degree-two atoms that the cleanup must actually remove. -/
structure proposition1218StageOneInvariant
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD) : Prop where
  upperForest : M.IsForestIn hbond U.upper
  lowerForest : M.IsForestIn hbond U.lower
  noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b
  noTop : M.NoCTopFixedEndIn U.state U.upper
  noBottom : M.NoCBottomFixedEndIn U.state U.lower

/-- Canonical structure supplies the cleanup invariant; the converse only
becomes available once the actual cleanup has terminated. -/
theorem proposition1218StageOneInvariant_of_canonical
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (h : M.proposition1217IsCanonicalUD hbond U) :
    M.proposition1218StageOneInvariant hbond U :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.2.2, h.2.1, h.2.2⟩

/-- A surviving child of a lower atom is lower: the two-part partition and
the prohibition on lower-to-upper parent bonds decide its part. -/
theorem p1218_lower_of_parent_in_state
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.state)
    (hab : M.Parent a b) : b ∈ U.lower := by
  have hparts : b ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ hb
  exact (Finset.mem_union.mp hparts).elim
    (fun hbU => False.elim (hno a ha b hbU hab)) id

/-- An intact serial chain cannot leave the lower part.  Intactness provides
membership in the state for every intermediate O-atom. -/
theorem p1218_lower_of_intact_oSerialChain
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ c a : M.Atom, M.EdgeAtAtomOnSide c .top e →
      M.EdgeAtAtomOnSide a .bottom f → M.SegmentIntact U.state f →
      a ∈ U.lower → c ∈ U.lower := by
  induction chain with
  | refl =>
      intro c a hc ha intact haLower
      obtain ⟨p, hpAtom, _, hpEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hc
      have hcState : c ∈ U.state := by
        apply intact
        exact (M.mem_segmentAtoms _ _).mpr
          ⟨p, hpAtom, by rw [hpEdge]; exact M.sameMaximalOvSegment_refl _⟩
      exact p1218_lower_of_parent_in_state hno haLower hcState
        ⟨_, M.parentVia_of_edgeAtAtomOnSide hpath ha hc⟩
  | @tail g f' _ step ih =>
      intro c a hc ha intact haLower
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
      obtain ⟨p, hpAtom, _, hpEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hoTop
      have hoState : o ∈ U.state := by
        apply intact
        exact (M.mem_segmentAtoms _ _).mpr
          ⟨p, hpAtom, by rw [hpEdge]; exact M.sameMaximalOvSegment_refl _⟩
      have hoLower := p1218_lower_of_parent_in_state hno haLower hoState
        ⟨_, M.parentVia_of_edgeAtAtomOnSide hpath ha hoTop⟩
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      exact ih c o hc hoBottom intactPrefix hoLower

/-- The no-reverse parent condition also forbids an intact ov-parent from
the lower part to the upper part.  No all-C restriction is needed. -/
theorem p1218_not_ovParentIn_lower_upper
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.upper) :
    ¬ M.OvParentIn U.state a b := by
  rintro ⟨p, hpAtom, hpSide, intact, _, sees⟩
  rcases sees with ⟨_, low, hlow, chain⟩ | ⟨hside, _⟩
  · have haSide : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpAtom, hpSide, rfl⟩
    have hbLower := p1218_lower_of_intact_oSerialChain hpath hno chain
      b a hlow haSide intact ha
    exact Finset.disjoint_left.mp U.disjoint_parts hb hbLower
  · exact Side.noConfusion (hpSide.symm.trans hside)

/-- Cutting a lower atom cannot create a C-top fixed end in the upper part. -/
theorem p1218_noTop_erase_lower
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (htop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.lower) :
    M.NoCTopFixedEndIn (U.state.erase n) (U.upper.erase n) := by
  intro p member kind side fixed
  have hpUpper : M.portAtom p ∈ U.upper := Finset.mem_of_mem_erase member
  have hpState : M.portAtom p ∈ U.state.erase n :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp member).1,
      proposition1217_upper_subset_state U hpUpper⟩
  obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath (Finset.erase_subset n U.state)
      kind side hpState (htop p hpUpper kind side) fixed
  have hbn : b = n := by
    by_contra hne
    exact hbRemoved (Finset.mem_erase.mpr ⟨hne, hbState⟩)
  subst b
  exact p1218_not_ovParentIn_lower_upper hpath hno hn hpUpper parent

/-- Cutting an upper atom cannot create a C-bottom fixed end in the lower part. -/
theorem p1218_noBottom_erase_upper
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hbottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (hn : n ∈ U.upper) :
    M.NoCBottomFixedEndIn (U.state.erase n) (U.lower.erase n) := by
  intro p member kind side fixed
  have hpLower : M.portAtom p ∈ U.lower := Finset.mem_of_mem_erase member
  have hpState : M.portAtom p ∈ U.state.erase n :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp member).1,
      proposition1217_lower_subset_state U hpLower⟩
  obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath (Finset.erase_subset n U.state)
      kind side hpState (hbottom p hpLower kind side) fixed
  have hbn : b = n := by
    by_contra hne
    exact hbRemoved (Finset.mem_erase.mpr ⟨hne, hbState⟩)
  subst b
  exact p1218_not_ovParentIn_lower_upper hpath hno hpLower hn parent

/-- Restricting a part of the state after one singleton cut is exactly erase. -/
theorem p1218_inter_sdiff_singleton_eq_erase
    {S X : Finset M.Atom} (hXS : X ⊆ S) (n : M.Atom) :
    X ∩ (S \ {n}) = X.erase n := by
  classical
  ext a
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hXS h.2, h.1⟩⟩

/-- Each actual degree-two cut preserves the forest, direction and fixed-end
properties, with both new layers constructed by restricting the old layers. -/
theorem proposition1218StageOneInvariant.erase_degreeTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {n : M.Atom} (hn : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    M.proposition1218StageOneInvariant hbond (U.afterFreeCut {n}) := by
  classical
  have upper : (U.afterFreeCut {n}).upper = U.upper.erase n :=
    p1218_inter_sdiff_singleton_eq_erase (proposition1217_upper_subset_state U) n
  have lower : (U.afterFreeCut {n}).lower = U.lower.erase n :=
    p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U) n
  have state : (U.afterFreeCut {n}).state = U.state.erase n :=
    Finset.sdiff_singleton_eq_erase _ _
  have fixed : M.NoCTopFixedEndIn (U.state.erase n) (U.upper.erase n) ∧
      M.NoCBottomFixedEndIn (U.state.erase n) (U.lower.erase n) := by
    have parts : n ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ hn
    rcases Finset.mem_union.mp parts with hnUpper | hnLower
    · exact ⟨M.opt1NoCTopFixedEndIn_erase hpath hacyclic hreg htop hbottom
        (proposition1217_upper_subset_state U) hnUpper degree inv.noTop,
        p1218_noBottom_erase_upper hpath inv.noReverse inv.noBottom hnUpper⟩
    · exact ⟨p1218_noTop_erase_lower hpath inv.noReverse inv.noTop hnLower,
        M.opt1NoCBottomFixedEndIn_erase hpath hacyclic hreg htop hbottom
          (proposition1217_lower_subset_state U) hnLower degree inv.noBottom⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [upper]
    exact M.opt1_isForestIn_of_subset hbond (Finset.erase_subset n U.upper) inv.upperForest
  · rw [lower]
    exact M.opt1_isForestIn_of_subset hbond (Finset.erase_subset n U.lower) inv.lowerForest
  · intro a ha b hb
    rw [lower] at ha
    rw [upper] at hb
    exact inv.noReverse a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
  · simpa only [state, upper] using fixed.1
  · simpa only [state, lower] using fixed.2

/-- Replay an existing degree-two cleanup on the actual UD partition.  The
output partition is built by the sequence of singleton free cuts, and the
layer identities record its exact original atoms. -/
theorem proposition1218_stageOneInvariant_of_degreeTwoRun
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S →
      M.proposition1218StageOneInvariant hbond U →
      ∃ V : M.proposition1217UD, V.state = T ∧ V.upper = U.upper ∩ T ∧
        V.lower = U.lower ∩ T ∧ M.proposition1218StageOneInvariant hbond V := by
  classical
  induction run with
  | nil S =>
      intro U state inv
      refine ⟨U, state, ?_, ?_, inv⟩
      · exact (Finset.inter_eq_left.mpr (state ▸ proposition1217_upper_subset_state U)).symm
      · exact (Finset.inter_eq_left.mpr (state ▸ proposition1217_lower_subset_state U)).symm
  | @cons S T n rest member degree tail ih =>
      intro U state inv
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      have nextInv : M.proposition1218StageOneInvariant hbond next :=
        inv.erase_degreeTwo hpath hacyclic hreg htop hbottom
          (state.symm ▸ (Finset.mem_inter.mp member).2) (state.symm ▸ degree)
      obtain ⟨V, finalState, finalUpper, finalLower, finalInv⟩ :=
        ih next nextState nextInv
      have keep : T ⊆ U.state \ {n} := state.symm ▸ tail.remaining_subset
      have inter (X : Finset M.Atom) : (X ∩ (U.state \ {n})) ∩ T = X ∩ T := by
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, keep h.2⟩, h.2⟩⟩
      refine ⟨V, finalState, ?_, ?_, finalInv⟩
      · exact finalUpper.trans (inter U.upper)
      · exact finalLower.trans (inter U.lower)

/-- Stage 1 cleanup is constructed by finite cardinal descent and internally
produces a canonical UD output.  Neither a terminal trace nor canonical
post-cut structure is an input.  The prefix invariant may contain degree-two
atoms in either layer, and the loop considers the entire surviving state. -/
theorem proposition1218_stageOneCleanup_exists_canonical
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ (cuts : List M.Atom) (V : M.proposition1217UD),
      M.Section15MaintrDegreeTwoRun U.state U.state cuts V.state ∧
      V.state = U.state \ cuts.toFinset ∧ V.upper = U.upper ∩ V.state ∧
      V.lower = U.lower ∩ V.state ∧ M.proposition1217IsCanonicalUD hbond V ∧
      cuts.Nodup ∧ cuts.length ≤ U.state.card := by
  classical
  obtain ⟨cuts, T, run, terminal⟩ :=
    M.section15MaintrDegreeTwo_exists_terminal U.state U.state
  obtain ⟨V, state, upper, lower, finalInv⟩ :=
    proposition1218_stageOneInvariant_of_degreeTwoRun hpath hacyclic hreg htop hbottom
      run U rfl inv
  have noTwo : ∀ a ∈ V.state, M.degreeIn V.state a ≠ 2 := by
    intro a member
    have memberT : a ∈ T := state ▸ member
    rw [state]
    exact terminal a (Finset.mem_inter.mpr ⟨run.remaining_subset memberT, memberT⟩)
  have canonical : M.proposition1217IsCanonicalUD hbond V :=
    ⟨⟨finalInv.upperForest, finalInv.lowerForest,
      fun a ha => noTwo a (proposition1217_upper_subset_state V ha),
      fun a ha => noTwo a (proposition1217_lower_subset_state V ha), finalInv.noReverse⟩,
      finalInv.noTop, finalInv.noBottom⟩
  refine ⟨cuts, V, ?_, state.trans run.remaining_eq, ?_, ?_, canonical,
    run.nodup, run.length_le⟩
  · exact state.symm ▸ run
  · exact upper.trans (congrArg (fun S => U.upper ∩ S) state.symm)
  · exact lower.trans (congrArg (fun S => U.lower ∩ S) state.symm)

end Boltzmann.Molecule.RawIncidence
