module

public import Boltzmann.Molecule.Cutting.ToyThreeClosure

/-!
# Section 11: the local UP phases in 3COMPUP

Locked source: arXiv:2408.07818v3, printed pages 115–117,
Definition 11.17(2)–(4) and Proposition 11.19.

The chosen region is no-bottom in the current molecule. No top fixed ends
force every surviving ancestor to remain present. Consequently a lowest
marked atom in the region is also a lowest marked atom for the actual UP
relation. This supplies the structural bridge to the existing algorithm,
without replacing its degree or monotonicity conditions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A surviving atom without a top fixed end cannot have a missing parent:
its actual top bond port would then become fixed by the existing cut rule. -/
theorem toy_parent_mem_of_noTop (M : RawIncidence)
    (hC : M.IsCMolecule) {S : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) {p c : M.Atom}
    (hc : c ∈ S) (hparent : M.Parent p c) : p ∈ S := by
  obtain ⟨e, _, hpbottom, hctop⟩ := hparent
  obtain ⟨r, hratom, hrside, hredge⟩ := M.exists_port_of_edgeAtAtomOnSide hctop
  have hnonfixed := hnoTop r (hratom ▸ hc) (hC _) hrside
  have hintact : M.SegmentIntact S (M.portEdge r) := by
    by_contra hbroken
    exact hnonfixed (M.portForm_of_broken_cAtom hbroken (hC _))
  obtain ⟨s, hsatom, _, hsedge⟩ := M.exists_port_of_edgeAtAtomOnSide hpbottom
  apply hintact
  exact (M.mem_segmentAtoms _ p).mpr ⟨s, hsatom, by
    rw [hsedge, hredge]
    exact M.sameMaximalOvSegment_refl e⟩

/-- No-top closure extends to every ancestor along the original parent
relation, so surviving descendants never use a missing intermediate atom. -/
theorem toy_ancestor_mem_of_noTop (M : RawIncidence)
    (hC : M.IsCMolecule) {S : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) {p c : M.Atom}
    (hc : c ∈ S) (hdesc : M.IsDescendant c p) : p ∈ S := by
  induction hdesc with
  | refl => exact hc
  | @tail b c _ hbc ih => exact ih (M.toy_parent_mem_of_noTop hC hnoTop hc hbc)

/-- A no-bottom region contains every surviving descendant of one of its
atoms, with the missing-intermediate issue discharged by no-top closure. -/
theorem ToyNoBottomIn.mem_of_descendant (M : RawIncidence)
    (hC : M.IsCMolecule) {S A : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) (hbottom : M.ToyNoBottomIn S A)
    {n m : M.Atom} (hn : n ∈ A) (hm : m ∈ S) (hdesc : M.IsDescendant m n) :
    m ∈ A := by
  induction hdesc with
  | refl => exact hn
  | @tail b c _ hbc ih =>
      have hbS := M.toy_parent_mem_of_noTop hC hnoTop hm hbc
      exact hbottom.2 b (ih hbS) c hm hbc

/-- The descendants used by the existing UP implementation all lie in the
selected no-bottom region. -/
theorem toy_descendantsIn_subset_region (M : RawIncidence)
    (hC : M.IsCMolecule) {S A : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) (hbottom : M.ToyNoBottomIn S A)
    {n : M.Atom} (hn : n ∈ A) : M.descendantsIn S n ⊆ A := by
  intro m hm
  obtain ⟨hmS, hm⟩ := (M.mem_descendantsIn S n m).mp hm
  rcases hm with rfl | hm
  · exact hn
  · exact hbottom.mem_of_descendant M hC hnoTop hn hmS hm.to_reflTransGen

/-- A lowest marked atom in the selected region is genuinely a lowest
marked atom in the surviving molecule, because every lower marked atom
would have to belong to that same no-bottom region. -/
theorem toy_region_lowest_three_is_global (M : RawIncidence)
    (hC : M.IsCMolecule) {S A : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) (hbottom : M.ToyNoBottomIn S A)
    {n : M.Atom}
    (hlow : M.IsLowestIn (A.filter fun m => M.degreeIn S m = 3) n) :
    M.IsLowestIn (S.filter fun m => M.degreeIn S m = 3) n := by
  obtain ⟨hnA, hn3⟩ := Finset.mem_filter.mp hlow.1
  refine ⟨Finset.mem_filter.mpr ⟨hbottom.1 hnA, hn3⟩, ?_⟩
  intro m hm hmn
  obtain ⟨hmS, hm3⟩ := Finset.mem_filter.mp hm
  have hmA := hbottom.mem_of_descendant M hC hnoTop hnA hmS hmn.to_reflTransGen
  exact hlow.2 m (Finset.mem_filter.mpr ⟨hmA, hm3⟩) hmn

/-- Definition 11.17(2) is the actual existing UP selection step when the
selected no-bottom region and no-top invariant hold. -/
theorem toyThreeComp_chooseThree_is_upStep (M : RawIncidence)
    (hC : M.IsCMolecule) {st : ToyThreeCompState M} {n : M.Atom}
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining)
    (hbottom : M.ToyNoBottomIn st.up.remaining (st.up.remaining ∩ st.region))
    (hfocus : st.up.focus = ∅)
    (hnoTwo : ∀ m ∈ st.up.remaining, M.degreeIn st.up.remaining m ≠ 2)
    (hlow : M.IsLowestIn ((st.up.remaining ∩ st.region).filter fun m =>
      M.degreeIn st.up.remaining m = 3) n) :
    M.UpStep st.up ∅
      ⟨st.up.remaining, M.descendantsIn st.up.remaining n, {n}⟩ :=
  UpStep.chooseDegThree hfocus hnoTwo
    (M.toy_region_lowest_three_is_global hC hnoTop hbottom hlow)

/-- Removing atoms preserves local no-bottom closure of the surviving part
of a fixed region. The direction is unchanged by the cleanup steps. -/
theorem ToyNoBottomIn.shrink (M : RawIncidence)
    {S T A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A) (hTS : T ⊆ S) :
    M.ToyNoBottomIn T (T ∩ A) := by
  refine ⟨Finset.inter_subset_left, ?_⟩
  intro n hn m hm hnm
  exact Finset.mem_inter.mpr ⟨hm,
    hbottom.2 n (Finset.mem_inter.mp hn).2 m (hTS hm) hnm⟩

/-- A nonempty active-region cut is exactly the existing UP cut. Its
monotonicity and elementary shape are inherited from the established UP
lemmas on the same states and cut atoms. -/
theorem toyThreeComp_active_cut_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : ToyThreeCompState M} {A : Finset M.Atom} {up' : UpState M}
    (hstep : M.UpStep st.up A up') (hA : A.Nonempty)
    (hinv : M.UpInvariant st.up) (hmono : M.MonoProperty st.up) :
    M.MonoProperty up' ∧ M.PieceIsElementary st.up.remaining A := by
  exact ⟨M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
      htop hbottom hstep hinv hmono,
    M.upStep_pieceIsElementary hpath hacyclic (M.isRegular_of_isCMolecule hC)
      htop hbottom h104 hstep hinv hmono hA⟩

end Boltzmann.Molecule.RawIncidence
