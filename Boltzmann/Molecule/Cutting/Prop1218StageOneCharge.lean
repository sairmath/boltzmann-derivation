module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSeeds
public import Boltzmann.Molecule.Cutting.Prop1218GoodConnections
public import Boltzmann.Molecule.Cutting.OvAdjacentIn

/-!
# Section 13.5, Stage 1: the actual seed-cut connection charge

Source: arXiv:2408.07818v3, printed pages 166--167. Cutting the selected
upper atoms breaks at most two UD connections per selected atom. The count
below concerns the actual set of original UD bonds whose maximal ov-segments
cease to be intact after the cut.

In fact this estimate holds for any cut set contained in the upper part.
An intact maximal ov-segment contains at most one UD bond: after crossing
into the lower part, its surviving parent path cannot return to the upper
part. Every upper atom on such a segment has a bottom port on it. The two
bottom ports therefore bound the number of connections charged to an atom.
Neither a supplied loss certificate nor a no-two-ov-segments hypothesis is
used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The orientation condition decides the direction of an actual UD bond. -/
theorem p1218_udConnection_parent_from_upper
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (he : M.proposition1217IsUDConnection U e) :
    ∃ a ∈ U.upper, ∃ b ∈ U.lower, M.ParentVia e a b := by
  obtain ⟨_, a, ha, b, hb, hab | hba⟩ := he
  · exact ⟨a, ha, b, hb, hab⟩
  · exact False.elim (hno b hb a ha ⟨e, hba⟩)

/-- Lower membership also propagates between the top incidences of two
ordered edges of an intact segment. -/
theorem p1218_lower_of_intact_oSerialChain_top
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f)
    {c a : M.Atom} (hc : M.EdgeAtAtomOnSide c .top e)
    (ha : M.EdgeAtAtomOnSide a .top f)
    (intact : M.SegmentIntact U.state f) (haLower : a ∈ U.lower) :
    c ∈ U.lower := by
  rcases Relation.ReflTransGen.cases_tail chain with heq | ⟨g, chainPrefix, step⟩
  · have hc' : M.EdgeAtAtomOnSide c .top f := by simpa only [heq] using hc
    have hca := hpath.eq_atom_of_edgeAtAtomOnSide hc' ha
    exact hca.symm ▸ haLower
  · have same := M.sameMaximalOvSegment_of_oSerialNext step
    obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
    have hoa := hpath.eq_atom_of_edgeAtAtomOnSide hoTop ha
    have intactPrefix : M.SegmentIntact U.state g :=
      (M.segmentIntact_congr U.state same).mpr intact
    exact p1218_lower_of_intact_oSerialChain hpath hno chainPrefix c a hc
      (hoa ▸ hoBottom) intactPrefix haLower

/-- An intact maximal ov-segment contains at most one original UD bond.
This concerns edge identities, including distinct parallel bonds. -/
theorem p1218_udConnection_eq_of_sameMaximalOvSegment
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (he : M.proposition1217IsUDConnection U e)
    (hf : M.proposition1217IsUDConnection U f)
    (same : M.SameMaximalOvSegment e f) : e = f := by
  have core : ∀ {i j : M.Edge}, M.proposition1217IsUDConnection U i →
      M.proposition1217IsUDConnection U j →
      Relation.ReflTransGen M.OSerialNext i j → i = j := by
    intro i j hi hj chain
    by_contra hne
    obtain ⟨a, ha, _, _, hai⟩ := p1218_udConnection_parent_from_upper hno hi
    obtain ⟨_, _, b, hb, hbj⟩ := p1218_udConnection_parent_from_upper hno hj
    obtain ⟨w, hw, rest⟩ :=
      M.exists_top_edge_of_reflTransGen hpath chain hne hai.2.1
    have haLower := p1218_lower_of_intact_oSerialChain_top hpath hno rest
      hw hbj.2.2 hj.1 hb
    exact Finset.disjoint_left.mp U.disjoint_parts ha haLower
  rcases M.reflTransGen_oSerialNext_total hpath same with chain | chain
  · exact core he hf chain
  · exact (core hf he chain).symm

/-- Every upper atom on an intact crossing segment has a bottom port on
that very segment. Thus the charge uses the atom's actual two bottom ports. -/
theorem p1218_bottomPort_of_upper_mem_udConnection_segment
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (he : M.proposition1217IsUDConnection U e)
    {n : M.Atom} (hn : n ∈ U.upper) (hsegment : n ∈ M.segmentAtoms e) :
    ∃ p ∈ M.bottomPortsAt n, M.SameMaximalOvSegment e (M.portEdge p) := by
  obtain ⟨p, hpAtom, hpSame⟩ := (M.mem_segmentAtoms e n).mp hsegment
  cases hpSide : M.portSide p with
  | bottom => exact ⟨p, (M.mem_bottomPortsAt n p).mpr ⟨hpAtom, hpSide⟩, hpSame⟩
  | top =>
      have hpTop : M.EdgeAtAtomOnSide n .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpAtom, hpSide, rfl⟩
      obtain ⟨_, _, b, hb, hab⟩ := p1218_udConnection_parent_from_upper hno he
      rcases M.reflTransGen_oSerialNext_total hpath hpSame with chain | chain
      · have hne : e ≠ M.portEdge p := by
          intro heq
          have hnb := hpath.eq_atom_of_edgeAtAtomOnSide hpTop (heq ▸ hab.2.2)
          exact Finset.disjoint_left.mp U.disjoint_parts hn (hnb.symm ▸ hb)
        obtain ⟨z, hz, _, hzStep⟩ :=
          M.exists_bottom_edge_of_reflTransGen hpath chain hne hpTop
        obtain ⟨q, hqAtom, hqSide, hqEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hz
        refine ⟨q, (M.mem_bottomPortsAt n q).mpr ⟨hqAtom, hqSide⟩, ?_⟩
        rw [hqEdge]
        exact hpSame.trans
          (M.sameMaximalOvSegment_symm (M.sameMaximalOvSegment_of_oSerialNext hzStep))
      · have hnLower := p1218_lower_of_intact_oSerialChain_top hpath hno chain
          hpTop hab.2.2 he.1 hb
        exact False.elim (Finset.disjoint_left.mp U.disjoint_parts hn hnLower)

/-- Original connections charged to an atom are precisely the specified
edges whose maximal ov-segment contains that atom. -/
noncomputable def proposition1218UDConnectionsThrough (M : RawIncidence)
    (E : Finset M.Edge) (n : M.Atom) : Finset M.Edge := by
  classical
  exact E.filter fun e => n ∈ M.segmentAtoms e

/-- At most two actual original UD connections can be charged to one
upper atom, by injection into its two bottom ports. -/
theorem proposition1218_udConnectionsThrough_card_le_two
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {n : M.Atom} (hn : n ∈ U.upper) :
    (M.proposition1218UDConnectionsThrough E n).card ≤ 2 := by
  classical
  let C := M.proposition1218UDConnectionsThrough E n
  have witness : ∀ e : C, ∃ p ∈ M.bottomPortsAt n,
      M.SameMaximalOvSegment e.val (M.portEdge p) := by
    intro e
    have he : e.val ∈ E ∧ n ∈ M.segmentAtoms e.val := Finset.mem_filter.mp e.property
    exact p1218_bottomPort_of_upper_mem_udConnection_segment hpath hno
      (hE e.val he.1) hn he.2
  let f : C → M.bottomPortsAt n := fun e =>
    ⟨Classical.choose (witness e), (Classical.choose_spec (witness e)).1⟩
  have injective : Function.Injective f := by
    intro e g heq
    apply Subtype.ext
    have hport : (f e).val = (f g).val := congrArg Subtype.val heq
    have se : M.SameMaximalOvSegment e.val (M.portEdge (f e).val) :=
      (Classical.choose_spec (witness e)).2
    have sg : M.SameMaximalOvSegment g.val (M.portEdge (f g).val) :=
      (Classical.choose_spec (witness g)).2
    rw [hport] at se
    exact p1218_udConnection_eq_of_sameMaximalOvSegment hpath hno
      (hE e.val (Finset.mem_filter.mp e.property).1)
      (hE g.val (Finset.mem_filter.mp g.property).1)
      (se.trans (M.sameMaximalOvSegment_symm sg))
  have bound : C.card ≤ (M.bottomPortsAt n).card :=
    Finset.card_le_card_of_injective injective
  simpa only [C, M.card_bottomPortsAt hbottom n] using bound

/-- Every actual lost connection is charged to an atom actually removed
by the free cut. -/
theorem proposition1218_brokenUDConnections_subset_through_cut
    {U : M.proposition1217UD} {E : Finset M.Edge}
    (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e) (A : Finset M.Atom) :
    M.proposition1218BrokenUDConnections (U.afterFreeCut A) E ⊆
      A.biUnion (M.proposition1218UDConnectionsThrough E) := by
  classical
  intro e he
  obtain ⟨heE, hbroken⟩ := Finset.mem_filter.mp he
  by_contra hnot
  apply hbroken
  intro n hn
  refine Finset.mem_sdiff.mpr ⟨(hE e heE).1 hn, ?_⟩
  intro hnA
  apply hnot
  exact Finset.mem_biUnion.mpr ⟨n, hnA, Finset.mem_filter.mpr ⟨heE, hn⟩⟩

/-- Stage 1's factor-two loss estimate for an arbitrary upper-layer cut.
Both the broken-edge set and the removed-atom set are the actual finite sets. -/
theorem proposition1218_brokenUDConnections_after_upper_cut_card_le
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {A : Finset M.Atom} (hA : A ⊆ U.upper) :
    (M.proposition1218BrokenUDConnections (U.afterFreeCut A) E).card ≤ 2 * A.card := by
  classical
  calc
    (M.proposition1218BrokenUDConnections (U.afterFreeCut A) E).card ≤
        (A.biUnion (M.proposition1218UDConnectionsThrough E)).card :=
      Finset.card_le_card (proposition1218_brokenUDConnections_subset_through_cut hE A)
    _ ≤ ∑ n ∈ A, (M.proposition1218UDConnectionsThrough E n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ A, 2 := Finset.sum_le_sum fun n hn =>
      proposition1218_udConnectionsThrough_card_le_two hpath hbottom hno hE (hA hn)
    _ = 2 * A.card := by simp [Nat.mul_comm]

/-- In particular, the literal Stage 1 seed cut loses at most twice its
original selected two-connection atom count. -/
theorem proposition1218_brokenUDConnections_after_seed_cut_card_le
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (hE : ∀ e ∈ E, M.proposition1217IsUDConnection U e) :
    (M.proposition1218BrokenUDConnections
      (U.afterFreeCut (M.proposition1218UpperTwoConnections U)) E).card ≤
        2 * (M.proposition1218UpperTwoConnections U).card :=
  proposition1218_brokenUDConnections_after_upper_cut_card_le hpath hbottom hno hE
    (p1218_upperTwoConnections_subset U)

end Boltzmann.Molecule.RawIncidence
