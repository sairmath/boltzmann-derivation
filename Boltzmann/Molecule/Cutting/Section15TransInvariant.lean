module

public import Boltzmann.Molecule.Cutting.Section15TransPrefix
public import Boltzmann.Molecule.Cutting.ToyTwoConnMono
public import Boltzmann.Molecule.Cutting.ToyPlusElementary

/-!
# Section 15: the actual fixed-end invariant of TRANSDN

Locked source: arXiv:2408.07818v3, printed page 182, Definition 15.5
and the first paragraph of the proof of Proposition 15.6.
The phase anchor is retained existentially alongside the existing central
state. All fixed-end and degree statements use the original surviving
carrier and existing cut-state port forms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The source's two phase regions, together with its fixed upper and lower
regions. This invariant stores no output counts or degree conclusion. -/
structure Section15TransFixedInvariant {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (st : M.Section15TransState)
    (anchor : Finset M.Atom) : Prop where
  carrier : M.Section15TransInvariant A st
  anchor_spec : (anchor = ∅ ∧ st.focus = ∅) ∨ ∃ n : M.Atom,
    anchor = {n} ∧ st.focus = M.section15AncestorsIn (A ∩ st.remaining) n
  noTopFocus : M.NoCTopFixedEndIn st.remaining (st.focus \ anchor)
  noBottomRest : M.NoCBottomFixedEndIn st.remaining
    ((A ∩ st.remaining) \ (st.focus \ anchor))
  noTopPlus : M.NoCTopFixedEndIn st.remaining (st.remaining ∩ w.plus)
  noBottomMinus : M.NoCBottomFixedEndIn st.remaining (st.remaining ∩ w.minus)

/-- Fullness supplies the initial invariant directly from the original
edge forms, with empty phase and anchor. -/
theorem section15Trans_initial_fixedInvariant {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (hfull : M.IsFull) :
    Section15TransFixedInvariant w M.section15InitialTransState ∅ := by
  have hfixed (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp hfull _
  refine ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  all_goals intro p _ _ _; exact hfixed p

/-- The source's fixed-end invariant yields the actual degree range
required for progress, without carrying that range as an invariant field. -/
theorem Section15TransFixedInvariant.degrees {A : Finset M.Atom}
    {w : M.Section15TransversalWitness A} {st : M.Section15TransState}
    {anchor : Finset M.Atom} (inv : Section15TransFixedInvariant w st anchor)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    ∀ n ∈ A ∩ st.remaining, 2 ≤ M.degreeIn st.remaining n ∧
      M.degreeIn st.remaining n ≤ 4 := by
  intro n hn
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  refine ⟨?_, by omega⟩
  by_cases hf : n ∈ st.focus \ anchor
  · exact M.toy_two_le_degree_noTop_at hC htop inv.noTopFocus hf
  · exact M.toy_two_le_degree_noBottom_at hC hbottom inv.noBottomRest
      (Finset.mem_sdiff.mpr ⟨hn, hf⟩)

/-- All source partners lie in the fixed upper part of the transversal
decomposition. This follows from the actual two-child closure equality. -/
theorem section15Trans_partner_mem_plus (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) {p : M.Atom}
    (hp : p ∈ M.section15XPlusZero h A) : p ∈ w.plus := by
  rw [M.section15XPlusZero_eq h w] at hp
  exact (Finset.mem_inter.mp hp).2

/-- The actual degree-three upper partner has no other surviving child.
This reuses the Section 11 live-port bound rather than assuming it in the
Section 15 transition relation. -/
theorem section15Trans_partner_no_other_child
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {S : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    {m p : M.Atom} (hmA : m ∈ A) (hmS : m ∈ S)
    (hp : M.Section15TransPartner (M.section15XPlusZero orientation A) S m p) :
    ∀ q ∈ S \ {m, p}, ¬ M.Parent p q := by
  have hpplus := M.section15Trans_partner_mem_plus orientation w hp.1
  have hpm : M.Parent p m := hp.2.2.2.2.resolve_left
    (w.base_not_parent m hmA p hpplus)
  intro q hq hpq
  have heq := M.toy_child_unique_of_degree_three_noTop hpath hacyclic hC htop
    hp.2.1 hp.2.2.2.1
    (fun port hatom hside => hnoTop port
      (hatom ▸ Finset.mem_inter.mpr ⟨hp.2.1, hpplus⟩) (hC _) hside)
    hmS (Finset.mem_sdiff.mp hq).1 hpm hpq
  exact (Finset.mem_sdiff.mp hq).2 (by rw [← heq]; simp)

/-- A degree-two atom with no bottom fixed port has no surviving parent.
This is the original live-port lower bound transported across reversal. -/
theorem section15Trans_degreeTwo_no_live_parent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S E : Finset M.Atom} (hnoBottom : M.NoCBottomFixedEndIn S E)
    {n q : M.Atom} (hnE : n ∈ E) (hnS : n ∈ S)
    (hdegree : M.degreeIn S n = 2) (hqS : q ∈ S) : ¬ M.Parent q n := by
  intro hqn
  have hthree := M.toyReverse.toy_three_le_degree_noTop_live_child
    (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic hacyclic) hC
    (M.toyReverse_twoTopPorts hbottom)
    ((M.toyReverse_noCTopFixedEndIn hC S E).mpr hnoBottom)
    hnE hnS hqS ((M.toyReverse_parent n q).mpr hqn)
  rw [M.toyReverse_degreeIn hC, hdegree] at hthree
  omega

/-- Removing atoms commutes with the fixed ancestor focus, on exactly the
original base carrier. -/
theorem section15AncestorsIn_inter_sdiff (A S C : Finset M.Atom) (n : M.Atom) :
    M.section15AncestorsIn (A ∩ (S \ C)) n =
      M.section15AncestorsIn (A ∩ S) n \ C := by
  ext a
  simp only [mem_section15AncestorsIn, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- A surviving parent in `A` of any focused atom is a strict focused
ancestor; it cannot be the phase anchor because the parent order is acyclic. -/
theorem section15Trans_parent_of_focus (hacyclic : M.ParentAcyclic)
    {A S : Finset M.Atom} {n m q : M.Atom}
    (hm : m ∈ M.section15AncestorsIn (A ∩ S) n)
    (hq : q ∈ A ∩ S) (hqm : M.Parent q m) :
    q ∈ M.section15AncestorsIn (A ∩ S) n \ {n} := by
  have hnm : m = n ∨ M.Precedes n m := (M.mem_section15AncestorsIn _ _ _).mp hm |>.2
  have hnq : M.Precedes n q := by
    rcases hnm with rfl | hnm
    · exact M.precedes_of_parent hqm
    · exact Precedes.trans M hnm (M.precedes_of_parent hqm)
  refine Finset.mem_sdiff.mpr ⟨(M.mem_section15AncestorsIn _ _ _).mpr
    ⟨hq, Or.inr hnq⟩, ?_⟩
  intro heq
  have hqn := Finset.mem_singleton.mp heq
  subst q
  exact hacyclic.precedes_irrefl n hnq

/-- The existing Section 11 no-top transfer, localized to any surviving
displayed atom set. -/
theorem section15Trans_noTop_cut_set
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {S E C : Finset M.Atom} (hES : E ⊆ S) (hnoTop : M.NoCTopFixedEndIn S E)
    (hparent : ∀ a ∈ C, ∀ q ∈ E \ C, ¬ M.Parent a q) :
    M.NoCTopFixedEndIn (S \ C) (E \ C) := by
  have hE : S ∩ E = E := Finset.inter_eq_right.mpr hES
  have hnew : (S \ C) ∩ E = E \ C := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨ha, hnot⟩
      exact ⟨⟨hES ha, hnot⟩, ha⟩
  rw [← hnew]
  apply M.toy_noTop_cut hpath hacyclic hC (hE.symm ▸ hnoTop)
  intro a ha q hq
  exact hparent a ha q (hnew ▸ hq)

/-- The dual no-bottom transfer, obtained by the existing original-carrier
direction reversal. -/
theorem section15Trans_noBottom_cut_set
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {S E C : Finset M.Atom} (hES : E ⊆ S) (hnoBottom : M.NoCBottomFixedEndIn S E)
    (hparent : ∀ a ∈ C, ∀ q ∈ E \ C, ¬ M.Parent q a) :
    M.NoCBottomFixedEndIn (S \ C) (E \ C) := by
  apply (M.toyReverse_noCTopFixedEndIn hC _ _).mp
  apply M.toyReverse.section15Trans_noTop_cut_set
    (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic hacyclic) hC hES
    ((M.toyReverse_noCTopFixedEndIn hC _ _).mpr hnoBottom)
  intro a ha q hq
  simpa only [M.toyReverse_parent] using hparent a ha q hq

/-- A focused lowest-ancestor cut, with its optional actual upper partner,
preserves all four source fixed-end regions. The upper partner's inability
to create a new top fixed end is proved from its actual degree three. -/
theorem Section15TransFixedInvariant.focused_cut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor C : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) {m : M.Atom}
    (hlow : M.IsLowestIn st.focus m) (hmC : m ∈ C)
    (hcut : ∀ p ∈ C, p = m ∨
      M.Section15TransPartner (M.section15XPlusZero orientation A) st.remaining m p) :
    Section15TransFixedInvariant w
      ⟨st.remaining \ C, st.focus \ C⟩ anchor := by
  have hmAS := inv.carrier hlow.1
  obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom,
      anchor = {n} ∧ st.focus = M.section15AncestorsIn (A ∩ st.remaining) n := by
    rcases inv.anchor_spec with ⟨_, hf⟩ | hn
    · exact False.elim (Finset.notMem_empty _ (hf ▸ hlow.1))
    · exact hn
  have hfocusS : st.focus \ anchor ⊆ st.remaining :=
    fun _ ha => (Finset.mem_inter.mp (inv.carrier (Finset.mem_sdiff.mp ha).1)).2
  have hrestS : (A ∩ st.remaining) \ (st.focus \ anchor) ⊆ st.remaining :=
    fun _ ha => (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
  have hpartner (p : M.Atom) (hpC : p ∈ C)
      (hp : M.Section15TransPartner (M.section15XPlusZero orientation A) st.remaining m p)
      (q : M.Atom) (hq : q ∈ st.remaining \ C) : ¬ M.Parent p q := by
    apply M.section15Trans_partner_no_other_child hpath hacyclic hC htop orientation w
      inv.noTopPlus (Finset.mem_inter.mp hmAS).1 (Finset.mem_inter.mp hmAS).2 hp q
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_sdiff.mp hq).1, ?_⟩
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (Finset.mem_sdiff.mp hq).2 hmC
    · exact (Finset.mem_sdiff.mp hq).2 hpC
  have hfocusNew : (st.focus \ C) \ anchor = (st.focus \ anchor) \ C := by
    ext a
    simp only [Finset.mem_sdiff]
    tauto
  have hrestNew : (A ∩ (st.remaining \ C)) \ ((st.focus \ C) \ anchor) =
      ((A ∩ st.remaining) \ (st.focus \ anchor)) \ C := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hregion (U : Finset M.Atom) : (st.remaining \ C) ∩ U = (st.remaining ∩ U) \ C := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  refine ⟨?_, Or.inr ⟨n, hanchor, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨haA, haS⟩ := Finset.mem_inter.mp (inv.carrier ha)
    exact Finset.mem_inter.mpr ⟨haA, Finset.mem_sdiff.mpr ⟨haS, hnot⟩⟩
  · rw [hfocus, M.section15AncestorsIn_inter_sdiff]
  · change M.NoCTopFixedEndIn (st.remaining \ C) ((st.focus \ C) \ anchor)
    rw [hfocusNew]
    apply M.section15Trans_noTop_cut_set hpath hacyclic hC hfocusS inv.noTopFocus
    intro p hp q hq hpq
    rcases hcut p hp with rfl | hpartnerP
    · exact hlow.2 q (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
        (M.precedes_of_parent hpq)
    · exact hpartner p hp hpartnerP q
        (Finset.mem_sdiff.mpr ⟨hfocusS (Finset.mem_sdiff.mp hq).1,
          (Finset.mem_sdiff.mp hq).2⟩) hpq
  · change M.NoCBottomFixedEndIn (st.remaining \ C)
      ((A ∩ (st.remaining \ C)) \ ((st.focus \ C) \ anchor))
    rw [hrestNew]
    apply M.section15Trans_noBottom_cut_set hpath hacyclic hC hrestS inv.noBottomRest
    intro p hp q hq hqp
    have hqRest := (Finset.mem_sdiff.mp hq).1
    have hqAS := (Finset.mem_sdiff.mp hqRest).1
    rcases hcut p hp with rfl | hpartnerP
    · have hqfocus := M.section15Trans_parent_of_focus hacyclic
        (hfocus ▸ hlow.1) hqAS hqp
      rw [← hfocus, ← hanchor] at hqfocus
      exact (Finset.mem_sdiff.mp hqRest).2 hqfocus
    · exact w.base_not_parent q (Finset.mem_inter.mp hqAS).1 p
        (M.section15Trans_partner_mem_plus orientation w hpartnerP.1) hqp
  · change M.NoCTopFixedEndIn (st.remaining \ C) ((st.remaining \ C) ∩ w.plus)
    rw [hregion]
    apply M.section15Trans_noTop_cut_set hpath hacyclic hC Finset.inter_subset_left inv.noTopPlus
    intro p hp q hq hpq
    rcases hcut p hp with rfl | hpartnerP
    · exact w.base_not_parent p (Finset.mem_inter.mp hmAS).1 q
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 hpq
    · exact hpartner p hp hpartnerP q
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).1,
          (Finset.mem_sdiff.mp hq).2⟩) hpq
  · change M.NoCBottomFixedEndIn (st.remaining \ C) ((st.remaining \ C) ∩ w.minus)
    rw [hregion]
    apply M.section15Trans_noBottom_cut_set hpath hacyclic hC Finset.inter_subset_left inv.noBottomMinus
    intro p hp q hq hqp
    apply w.minus_not_parent q (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 p _ hqp
    rcases hcut p hp with rfl | hpartnerP
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp hmAS).1
    · exact Finset.mem_union_right _ (M.section15Trans_partner_mem_plus orientation w hpartnerP.1)

/-- Choosing the highest eligible anchor preserves the source invariant:
its strict surviving ancestors all have degree four and hence no fixed port. -/
theorem Section15TransFixedInvariant.choose
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) (hf : st.focus = ∅)
    {n : M.Atom} (htwo : ∀ a ∈ A ∩ st.remaining, M.degreeIn st.remaining a ≠ 2)
    (hthree : ∀ a ∈ A ∩ st.remaining, M.Precedes n a → M.degreeIn st.remaining a ≠ 3) :
    Section15TransFixedInvariant w
      ⟨st.remaining, M.section15AncestorsIn (A ∩ st.remaining) n⟩ {n} := by
  refine ⟨M.section15AncestorsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩,
    ?_, ?_, inv.noTopPlus, inv.noBottomMinus⟩
  · intro p hp _ _ hfixed
    obtain ⟨hfocus, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpAS, heq | hprec⟩ := (M.mem_section15AncestorsIn _ _ _).mp hfocus
    · exact hnot (Finset.mem_singleton.mpr heq)
    · have hdeg := inv.degrees hC htop hbottom _ hpAS
      have h2 := htwo _ hpAS
      have h3 := hthree _ hpAS hprec
      have hfour : M.degreeIn st.remaining (M.portAtom p) = 4 := by omega
      have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining (M.portAtom p)
      have hzero : (M.fixedPortsIn st.remaining (M.portAtom p)).card = 0 := by omega
      have hmem := (M.mem_fixedPortsIn st.remaining (M.portAtom p) p).mpr ⟨rfl, hfixed⟩
      rw [Finset.card_eq_zero.mp hzero] at hmem
      exact Finset.notMem_empty _ hmem
  · apply inv.noBottomRest.mono
    intro a ha
    apply Finset.mem_sdiff.mpr
    exact ⟨(Finset.mem_sdiff.mp ha).1, by simp [hf]⟩

/-- Between phases, a degree-two cut preserves the original no-bottom
condition on `A` and on the lower part, and the no-top condition on the
upper part. The cut atom has no live parent by its actual two-port degree. -/
theorem Section15TransFixedInvariant.degreeTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) (hf : st.focus = ∅)
    {n : M.Atom} (hn : n ∈ A ∩ st.remaining) (hdegree : M.degreeIn st.remaining n = 2) :
    Section15TransFixedInvariant w ⟨st.remaining.erase n, ∅⟩ ∅ := by
  have hbottomA : M.NoCBottomFixedEndIn st.remaining (A ∩ st.remaining) := by
    simpa only [hf, Finset.empty_sdiff, Finset.sdiff_empty] using inv.noBottomRest
  have hregion (U : Finset M.Atom) : (st.remaining.erase n) ∩ U =
      (st.remaining ∩ U) \ {n} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
    tauto
  refine ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp at hp
  · change M.NoCBottomFixedEndIn (st.remaining.erase n)
      ((A ∩ st.remaining.erase n) \ (∅ \ ∅))
    simp only [Finset.sdiff_empty]
    have heq : A ∩ st.remaining.erase n = (A ∩ st.remaining) \ {n} := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
      tauto
    rw [heq, ← Finset.sdiff_singleton_eq_erase]
    apply M.section15Trans_noBottom_cut_set hpath hacyclic hC Finset.inter_subset_right hbottomA
    intro a ha q hq hqa
    have han := Finset.mem_singleton.mp ha
    subst a
    exact M.section15Trans_degreeTwo_no_live_parent hpath hacyclic hC hbottom hbottomA
      hn (Finset.mem_inter.mp hn).2 hdegree
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 hqa
  · change M.NoCTopFixedEndIn (st.remaining.erase n) ((st.remaining.erase n) ∩ w.plus)
    rw [hregion, ← Finset.sdiff_singleton_eq_erase]
    apply M.section15Trans_noTop_cut_set hpath hacyclic hC Finset.inter_subset_left inv.noTopPlus
    intro a ha q hq hqa
    have han := Finset.mem_singleton.mp ha
    subst a
    exact w.base_not_parent n (Finset.mem_inter.mp hn).1 q
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 hqa
  · change M.NoCBottomFixedEndIn (st.remaining.erase n) ((st.remaining.erase n) ∩ w.minus)
    rw [hregion, ← Finset.sdiff_singleton_eq_erase]
    apply M.section15Trans_noBottom_cut_set hpath hacyclic hC Finset.inter_subset_left inv.noBottomMinus
    intro a ha q hq hqa
    have han := Finset.mem_singleton.mp ha
    subst a
    exact w.minus_not_parent q (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 n
      (Finset.mem_union_left _ (Finset.mem_inter.mp hn).1) hqa

/-- Every printed central TRANSDN transition preserves an actual phase
anchor and all source fixed-end assertions. No degree-preservation premise
is needed: degree bounds were derived from these fixed-end regions. -/
theorem Section15TransDnStep.fixedInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor) :
    ∃ anchor', Section15TransFixedInvariant w st' anchor' := by
  cases step with
  | degTwo hf hn hdeg =>
    exact ⟨∅, inv.degreeTwo hpath hacyclic hC hbottom hf hn hdeg⟩
  | @chooseThree n hf htwo hhigh =>
    refine ⟨{n}, inv.choose hC htop hbottom hf htwo ?_⟩
    intro a ha hna ha3
    exact hhigh.2 a (Finset.mem_filter.mpr ⟨ha, ha3⟩) hna
  | @chooseFour n hf hfour _ =>
    refine ⟨{n}, inv.choose hC htop hbottom hf ?_ ?_⟩
    · intro a ha
      rw [hfour a ha]
      omega
    · intro a ha _
      rw [hfour a ha]
      omega
  | @cutSingle m hlow _ =>
    refine ⟨anchor, ?_⟩
    have h := inv.focused_cut hpath hacyclic hC htop orientation hlow
      (Finset.mem_singleton_self m) (fun p hp => Or.inl (Finset.mem_singleton.mp hp))
    simpa only [Finset.sdiff_singleton_eq_erase] using h
  | @cutPair m p hlow _ hp =>
    refine ⟨anchor, inv.focused_cut hpath hacyclic hC htop orientation hlow (by simp) ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with ham | hap
    · exact Or.inl ham
    · have hap := Finset.mem_singleton.mp hap
      exact Or.inr (hap.symm ▸ hp)

/-- The fixed-end invariant is preserved along every literal recorded
central prefix, with an actual witness for the terminal phase anchor. -/
theorem Section15TransDnRun.fixedInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∃ anchor', Section15TransFixedInvariant w fin anchor' := by
  induction run generalizing anchor with
  | nil => exact ⟨anchor, inv⟩
  | cons step _ ih =>
    obtain ⟨anchor', hinv⟩ := step.fixedInvariant hpath hacyclic hC htop hbottom orientation inv
    exact ih hinv

/-- The central TRANSDN prefix has a complete actual execution from every
proved fixed-end state. The legal progress premise is discharged using
actual degrees, and the strict original-state measure constructs the run. -/
theorem section15TransDn_exists_complete_prefix_of_fixedInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    (st : M.Section15TransState) (anchor : Finset M.Atom)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∃ steps fin anchor', M.Section15TransDnPrefixRun orientation A st steps fin ∧
      A ∩ fin.remaining = ∅ ∧ Section15TransFixedInvariant w fin anchor' := by
  generalize hmeasure : M.section15TransMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st anchor with
  | _ fuel ih =>
    by_cases hempty : A ∩ st.remaining = ∅
    · exact ⟨[], st, anchor, .nil st, hempty, inv⟩
    · obtain ⟨C, st', step⟩ := M.section15TransDn_progress hacyclic A
        (M.section15XPlusZero orientation A) st (Finset.nonempty_iff_ne_empty.mpr hempty)
        (inv.degrees hC htop hbottom)
      obtain ⟨anchor', hinv⟩ := step.fixedInvariant hpath hacyclic hC htop hbottom orientation inv
      have hlt : M.section15TransMeasure st' < fuel := by
        rw [← hmeasure]
        exact step.measure_lt inv.carrier
      obtain ⟨steps, fin, anchorFin, hrun, hfin, hinvfin⟩ :=
        ih (M.section15TransMeasure st') hlt st' anchor' hinv rfl
      exact ⟨(st, C) :: steps, fin, anchorFin, .cons step hrun, hfin, hinvfin⟩

/-- Definition 15.5 (1)–(3) really cuts every atom of `A` in finitely many
legal steps from the original full C-molecule. The output also supplies
the exact no-top upper and no-bottom lower conditions for its final sweeps.
This theorem does not assert elementary output counts or Proposition 15.6. -/
theorem section15TransDn_exists_complete_prefix
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) (hfull : M.IsFull) :
    ∃ steps fin, M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin ∧
      A ∩ fin.remaining = ∅ ∧ steps.length ≤ 2 * M.atomCount + 1 ∧
      M.NoCTopFixedEndIn fin.remaining (fin.remaining ∩ w.plus) ∧
      M.NoCBottomFixedEndIn fin.remaining (fin.remaining ∩ w.minus) := by
  obtain ⟨steps, fin, _, hrun, hfin, hinv⟩ :=
    section15TransDn_exists_complete_prefix_of_fixedInvariant hpath hacyclic hC htop hbottom
      orientation M.section15InitialTransState ∅ (section15Trans_initial_fixedInvariant w hfull)
  exact ⟨steps, fin, hrun, hfin, M.section15TransDn_initial_length_le hrun,
    hinv.noTopPlus, hinv.noBottomMinus⟩

end
end Boltzmann.Molecule.RawIncidence
