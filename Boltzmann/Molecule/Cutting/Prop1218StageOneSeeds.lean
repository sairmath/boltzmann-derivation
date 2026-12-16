module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# Section 13, Stage 1: the actual upper two-connection seed cut

Source: arXiv:2408.07818v3, Definition 13.1 and its dual, printed pages
151--152, and Stage 1, pages 166--167. The selected upper atoms see the lower
layer along two intact ov-segments on distinct particle lines. They are not
selected by two direct bonds. Since there are exactly two bottom ports, each
bottom port of a selected atom sees the lower layer. This prevents the seed
cut from creating a C-top fixed end upstairs; the original absence of
lower-to-upper parents prevents C-bottom fixed ends downstairs.

The selection and the resulting free-cut state are explicit. The two fixed-
end conclusions below are proved from this selection and the original UD
invariant; no post-cut canonical condition is supplied as a certificate.

On an arbitrary incidence carrier this port formulation allows coincident
lower witnesses on the two lines. `Prop1218StageOneSource` proves equality
with the distinct-witness source selection under the existing
`NoTwoOvSegments` property and the UD direction condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A port sees the lower layer along an intact segment of the current UD
molecule. The port's side and atom are specified by the selecting predicate. -/
def proposition1218PortToLower (M : RawIncidence)
    (U : M.proposition1217UD) (p : M.Port) : Prop :=
  M.SegmentIntact U.state (M.portEdge p) ∧
    ∃ b ∈ U.lower, M.SeesAtom p b

/-- The port form of Definition 13.1's upper-layer `M²₂conn`: two bottom ports
on different particle lines, each ov-adjacent to a lower atom in the actual
state. The lower atom need not be a direct bond neighbor. -/
def proposition1218UpperTwoConnection (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  n ∈ U.upper ∧ ∃ p ∈ M.bottomPortsAt n, ∃ q ∈ M.bottomPortsAt n,
    M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q) ∧
      M.proposition1218PortToLower U p ∧ M.proposition1218PortToLower U q

/-- Stage 1's original selected atom set, determined by actual port and
segment incidence. -/
noncomputable def proposition1218UpperTwoConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.upper.filter (M.proposition1218UpperTwoConnection U)

@[simp] theorem p1218_mem_upperTwoConnections (U : M.proposition1217UD)
    (n : M.Atom) :
    n ∈ M.proposition1218UpperTwoConnections U ↔
      M.proposition1218UpperTwoConnection U n := by
  classical
  simp only [proposition1218UpperTwoConnections, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem p1218_upperTwoConnections_subset (U : M.proposition1217UD) :
    M.proposition1218UpperTwoConnections U ⊆ U.upper := by
  intro n hn
  exact ((p1218_mem_upperTwoConnections U n).mp hn).1

/-- Restricting the current state cannot create a new two-connection: its
intact segments and lower witnesses already existed in the larger state. -/
theorem p1218_upperTwoConnection_of_restrict
    (U : M.proposition1217UD) {T : Finset M.Atom} (hT : T ⊆ U.state)
    {n : M.Atom}
    (hseed : M.proposition1218UpperTwoConnection (U.restrict T hT) n) :
    M.proposition1218UpperTwoConnection U n := by
  obtain ⟨hn, p, hp, q, hq, hline, ⟨hpIntact, b, hb, hpSees⟩,
    ⟨hqIntact, c, hc, hqSees⟩⟩ := hseed
  exact ⟨(Finset.mem_inter.mp hn).1, p, hp, q, hq, hline,
    ⟨hpIntact.mono hT, b, (Finset.mem_inter.mp hb).1, hpSees⟩,
    ⟨hqIntact.mono hT, c, (Finset.mem_inter.mp hc).1, hqSees⟩⟩

/-- In particular, a later free cut cannot restore a removed two-connection. -/
theorem p1218_upperTwoConnections_restrict_subset
    (U : M.proposition1217UD) {T : Finset M.Atom} (hT : T ⊆ U.state) :
    M.proposition1218UpperTwoConnections (U.restrict T hT) ⊆
      M.proposition1218UpperTwoConnections U := by
  intro n hn
  exact (p1218_mem_upperTwoConnections U n).mpr
    (p1218_upperTwoConnection_of_restrict U hT
      ((p1218_mem_upperTwoConnections _ n).mp hn))

/-- The seed cut actually eliminates the selected two-connections, with
selection recomputed from its own surviving ports and segments. -/
theorem p1218_upperTwoConnections_afterCutAllSeeds_empty
    (U : M.proposition1217UD) :
    M.proposition1218UpperTwoConnections
      (U.afterFreeCut (M.proposition1218UpperTwoConnections U)) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have old : n ∈ M.proposition1218UpperTwoConnections U :=
    p1218_upperTwoConnections_restrict_subset U Finset.sdiff_subset hn
  have kept := ((p1218_mem_upperTwoConnections _ n).mp hn).1
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp kept).2).2 old

/-- The two selected ports exhaust the actual two bottom ports. Thus every
bottom port of a selected atom, including the one exposed by a newly fixed
end, has its own original lower-layer witness. -/
theorem p1218_upperTwoConnection_every_bottom
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    {n : M.Atom} (hseed : M.proposition1218UpperTwoConnection U n)
    {r : M.Port} (hr : r ∈ M.bottomPortsAt n) :
    M.proposition1218PortToLower U r := by
  classical
  obtain ⟨_, p, hp, q, hq, hline, hpLower, hqLower⟩ := hseed
  have hpq : p ≠ q := by
    intro heq
    exact hline (congrArg (fun s : M.Port => M.lineOfEdge (M.portEdge s)) heq)
  have hpair : ({p, q} : Finset M.Port) = M.bottomPortsAt n := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hp
      · obtain rfl := Finset.mem_singleton.mp hs
        exact hq
    · rw [Finset.card_pair hpq, M.card_bottomPortsAt hbottom n]
  rw [← hpair] at hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact hpLower
  · obtain rfl := Finset.mem_singleton.mp hr
    exact hqLower

/-- Cutting any part of the genuine upper two-connection set cannot create
C-top fixed ends in the retained upper layer. A supposed new end sees a cut
seed above it. The seed's same bottom port sees a lower atom as well, which
would make that lower atom an ov-parent of the retained upper C-atom. -/
theorem p1218_seed_noTop_afterFreeCut
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (U : M.proposition1217UD)
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hnoTop : M.NoCTopFixedEndIn U.state U.upper)
    {A : Finset M.Atom} (hA : A ⊆ M.proposition1218UpperTwoConnections U) :
    M.NoCTopFixedEndIn (U.afterFreeCut A).state (U.afterFreeCut A).upper := by
  classical
  intro p hp hC hside hfixed
  obtain ⟨hpUpper, hpRemaining⟩ := Finset.mem_inter.mp hp
  have hold := hnoTop p hpUpper hC hside
  obtain ⟨n, hnState, hnRemoved, _, hintact, _, hseen⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
      hC hside hpRemaining hold hfixed
  have hnA : n ∈ A := by
    by_contra hnA
    exact hnRemoved (Finset.mem_sdiff.mpr ⟨hnState, hnA⟩)
  have hseed := (p1218_mem_upperTwoConnections U n).mp (hA hnA)
  obtain ⟨r, hrAtom, hrSide, hsame, _⟩ :=
    M.exists_bottom_port_of_seesAtom_top hside hseen
  have hrBottom : r ∈ M.bottomPortsAt n :=
    (M.mem_bottomPortsAt n r).mpr ⟨hrAtom, hrSide⟩
  obtain ⟨_, b, hbLower, hbSeen⟩ :=
    p1218_upperTwoConnection_every_bottom hbottom hseed hrBottom
  have hbSegment : b ∈ M.segmentAtoms (M.portEdge p) := by
    rw [M.segmentAtoms_congr hsame]
    exact M.mem_segmentAtoms_of_seesAtom hbSeen
  have hbne : b ≠ M.portAtom p := by
    intro heq
    exact Finset.disjoint_left.mp U.disjoint_parts hpUpper (heq ▸ hbLower)
  have hpSees : M.SeesAtom p b :=
    M.seesAtom_of_cAtom_top hpath hside hC hbSegment hbne
  obtain ⟨t, htAtom, htSide, htSame, htSees⟩ :=
    M.exists_bottom_port_of_seesAtom_top hside hpSees
  have hreverse : M.OvParentIn U.state b (M.portAtom p) :=
    ⟨t, htAtom, htSide, (M.segmentIntact_congr U.state htSame).mp hintact,
      Ne.symm hbne, htSees⟩
  exact p1218_not_ovParentIn_lower_upper hpath hnoReverse hbLower hpUpper hreverse

/-- Removing upper seeds cannot create a lower C-bottom fixed end: its
newly cut ov-child would be upper, contrary to the original UD direction. -/
theorem p1218_seed_noBottom_afterFreeCut
    (hpath : M.LinePathWellFormed) (U : M.proposition1217UD)
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hnoBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {A : Finset M.Atom} (hA : A ⊆ M.proposition1218UpperTwoConnections U) :
    M.NoCBottomFixedEndIn (U.afterFreeCut A).state (U.afterFreeCut A).lower := by
  classical
  intro p hp hC hside hfixed
  obtain ⟨hpLower, hpRemaining⟩ := Finset.mem_inter.mp hp
  have hold := hnoBottom p hpLower hC hside
  obtain ⟨n, hnState, hnRemoved, hreverse, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
      hC hside hpRemaining hold hfixed
  have hnA : n ∈ A := by
    by_contra hnA
    exact hnRemoved (Finset.mem_sdiff.mpr ⟨hnState, hnA⟩)
  have hnUpper := p1218_upperTwoConnections_subset U (hA hnA)
  exact p1218_not_ovParentIn_lower_upper hpath hnoReverse hpLower hnUpper hreverse

/-- The seed cut produces the complete stage invariant internally. Degree
2 atoms are allowed here because the subsequent finite cleanup removes them. -/
theorem proposition1218StageOneInvariant.afterFreeCutSeeds
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (hinv : M.proposition1218StageOneInvariant hbond U)
    {A : Finset M.Atom} (hA : A ⊆ M.proposition1218UpperTwoConnections U) :
    M.proposition1218StageOneInvariant hbond (U.afterFreeCut A) where
  upperForest := M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left hinv.upperForest
  lowerForest := M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left hinv.lowerForest
  noReverse := fun a ha b hb =>
    hinv.noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  noTop := p1218_seed_noTop_afterFreeCut hpath hbottom U hinv.noReverse hinv.noTop hA
  noBottom := p1218_seed_noBottom_afterFreeCut hpath U hinv.noReverse hinv.noBottom hA

/-- The literal first part of Stage 1 removes its entire original selected
set. Its remainder has the invariant needed to run the degree-two cleanup. -/
theorem proposition1218StageOneInvariant.afterCutAllSeeds
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (hinv : M.proposition1218StageOneInvariant hbond U) :
    M.proposition1218StageOneInvariant hbond
      (U.afterFreeCut (M.proposition1218UpperTwoConnections U)) :=
  hinv.afterFreeCutSeeds hpath hbottom (Finset.Subset.refl _)

end Boltzmann.Molecule.RawIncidence
