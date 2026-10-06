module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantShapes
public import Boltzmann.Molecule.Cutting.ToyThreeCompRun

/-!
# Section 15: chronological charging of original two-connections

Locked source: arXiv:2408.07818v3, printed page 182, the final paragraph
of Proposition 15.6. Charges are attached to literal recorded cuts and
original parent bonds. The charged outputs are `{2}`, `{4}`, or `{33A}`;
the two-to-one grouping comes from the existing two-top-port bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The three actual shapes to which the second-child argument assigns a charge. -/
def Section15TransChargePiece (M : RawIncidence) (S C : Finset M.Atom) : Prop :=
  M.PieceIsTwo S C ∨ M.PieceIsFour S C ∨ M.PieceIsThirtyThreeA S C

/-- Original upper two-connections already charged to actual recorded
output pieces through one of their original child bonds into `A`. -/
def section15TransCovered (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (steps : List (M.Section15TransState × Finset M.Atom)) :
    Finset M.Atom :=
  (M.section15XPlusZero h A).filter fun n => ∃ entry ∈ steps,
    M.Section15TransChargePiece entry.1.remaining entry.2 ∧
      ∃ m ∈ entry.2 ∩ A, M.Parent n m

@[simp] theorem mem_section15TransCovered (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (steps : List (M.Section15TransState × Finset M.Atom)) (n : M.Atom) :
    n ∈ M.section15TransCovered h A steps ↔ n ∈ M.section15XPlusZero h A ∧
      ∃ entry ∈ steps, M.Section15TransChargePiece entry.1.remaining entry.2 ∧
        ∃ m ∈ entry.2 ∩ A, M.Parent n m := Finset.mem_filter

/-- Every central cut contains at most one atom from the original base. -/
theorem Section15TransDnStep.base_atoms_equal (orientation : M.BondOrientationWellFormed)
    {A C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    {a b : M.Atom} (ha : a ∈ C ∩ A) (hb : b ∈ C ∩ A) : a = b := by
  have hsingle {n : M.Atom} (ha : a ∈ ({n} : Finset M.Atom))
      (hb : b ∈ ({n} : Finset M.Atom)) : a = b := by
    have ha' : a = n := Finset.mem_singleton.mp ha
    have hb' : b = n := Finset.mem_singleton.mp hb
    exact ha'.trans hb'.symm
  cases step with
  | degTwo => exact hsingle (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
  | chooseThree => exact False.elim (Finset.notMem_empty _ (Finset.mem_inter.mp ha).1)
  | chooseFour => exact False.elim (Finset.notMem_empty _ (Finset.mem_inter.mp ha).1)
  | cutSingle => exact hsingle (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
  | @cutPair m p _ _ hp =>
    have hpnotA : p ∉ A := (Finset.mem_filter.mp hp.1).2.1
    have hbase (n : M.Atom) (hn : n ∈ {m, p} ∩ A) : n = m := by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hn).1 with hnm | hnp
      · exact hnm
      · exact False.elim (hpnotA ((Finset.mem_singleton.mp hnp) ▸ (Finset.mem_inter.mp hn).2))
    exact (hbase a ha).trans (hbase b hb).symm

/-- Any original two-connection cut by a central step lies in its actual
`{33A}` pair, with the lower member retained as an original parent witness. -/
theorem Section15TransDnStep.partner_cut_charged
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor) {n : M.Atom}
    (hnQ : n ∈ M.section15XPlusZero orientation A) (hnC : n ∈ C) :
    M.Section15TransChargePiece st.remaining C ∧ ∃ m ∈ C ∩ A, M.Parent n m := by
  have hnnotA : n ∉ A := (Finset.mem_filter.mp hnQ).2.1
  cases step with
  | degTwo _ hn _ =>
    exact False.elim (hnnotA ((Finset.mem_singleton.mp hnC).symm ▸ (Finset.mem_inter.mp hn).1))
  | chooseThree => exact False.elim (Finset.notMem_empty _ hnC)
  | chooseFour => exact False.elim (Finset.notMem_empty _ hnC)
  | cutSingle hlow _ =>
    exact False.elim (hnnotA ((Finset.mem_singleton.mp hnC).symm ▸
      (Finset.mem_inter.mp (inv.carrier hlow.1)).1))
  | @cutPair m p hlow hm3 hp =>
    have hm := inv.carrier hlow.1
    have hnp : n = p := by
      rcases Finset.mem_insert.mp hnC with hnm | hnp
      · exact False.elim (hnnotA (hnm.symm ▸ (Finset.mem_inter.mp hm).1))
      · exact Finset.mem_singleton.mp hnp
    have hpm : M.Parent p m := hp.2.2.2.2.resolve_left
      (w.base_not_parent m (Finset.mem_inter.mp hm).1 p
        (M.section15Trans_partner_mem_plus orientation w hp.1))
    exact ⟨Or.inr (Or.inr (inv.pair_shape hpath hacyclic hC h104 orientation hm hm3 hp)),
      m, Finset.mem_inter.mpr ⟨by simp, (Finset.mem_inter.mp hm).1⟩, hnp.symm ▸ hpm⟩

/-- If a base atom has a live degree-three original upper partner when
it is cut, then its output cannot be a lone `{3}`: the literal priority
test forces either a source pair or one of the `{2}`/`{4}` singletons. -/
theorem Section15TransDnStep.base_cut_charged
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor) {m n : M.Atom}
    (hm : m ∈ C ∩ A) (hnQ : n ∈ M.section15XPlusZero orientation A)
    (hnS : n ∈ st.remaining) (hn3 : M.degreeIn st.remaining n = 3) (hnm : M.Parent n m) :
    M.Section15TransChargePiece st.remaining C := by
  have hnmne : n ≠ m := fun heq => (Finset.mem_filter.mp hnQ).2.1
    (heq.symm ▸ (Finset.mem_inter.mp hm).2)
  cases step with
  | @degTwo a _ ha htwo =>
    have heq := Finset.mem_singleton.mp (Finset.mem_inter.mp hm).1
    subst m
    rcases inv.singleton_shape hpath hacyclic hC htop hbottom ha with h2 | h3 | h4
    · exact Or.inl h2
    · obtain ⟨b, hb, hd3⟩ := h3
      have hba := Finset.singleton_injective hb
      subst b
      rw [M.pieceDegree_singleton hpath (M.isRegular_of_isCMolecule hC)] at hd3
      omega
    · exact Or.inr (Or.inl h4)
  | chooseThree => exact False.elim (Finset.notMem_empty _ (Finset.mem_inter.mp hm).1)
  | chooseFour => exact False.elim (Finset.notMem_empty _ (Finset.mem_inter.mp hm).1)
  | @cutSingle a hlow hnot =>
    have hma := Finset.mem_singleton.mp (Finset.mem_inter.mp hm).1
    subst m
    have hnot3 : M.degreeIn st.remaining a ≠ 3 := by
      intro ha3
      exact hnot ⟨ha3, n, hnQ, hnS, hnmne, hn3, Or.inr hnm⟩
    rcases inv.singleton_shape hpath hacyclic hC htop hbottom (inv.carrier hlow.1) with h2 | h3 | h4
    · exact Or.inl h2
    · obtain ⟨b, hsb, hb3⟩ := h3
      have hba := Finset.singleton_injective hsb
      subst b
      rw [M.pieceDegree_singleton hpath (M.isRegular_of_isCMolecule hC)] at hb3
      exact False.elim (hnot3 hb3)
    · exact Or.inr (Or.inl h4)
  | cutPair hlow hm3 hp =>
    exact Or.inr (Or.inr (inv.pair_shape hpath hacyclic hC h104 orientation (inv.carrier hlow.1) hm3 hp))

/-- A surviving upper two-connection has degree exactly three once one
original child is gone and another remains. -/
theorem Section15TransFixedInvariant.partner_degree_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor)
    {n gone child : M.Atom} (hnQ : n ∈ M.section15XPlusZero orientation A)
    (hnS : n ∈ st.remaining) (hgone : gone ∉ st.remaining)
    (hchild : child ∈ st.remaining) (hng : M.Parent n gone) (hnc : M.Parent n child) :
    M.degreeIn st.remaining n = 3 := by
  have hlow := M.toy_three_le_degree_noTop_live_child hpath hacyclic hC htop
    inv.noTopPlus (Finset.mem_inter.mpr
      ⟨hnS, M.section15Trans_partner_mem_plus orientation w hnQ⟩) hnS hchild hnc
  have hupp := M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
    (Finset.mem_univ n) (Finset.mem_univ gone) hgone (Or.inl hng)
  omega

/-- Distinct source bonds have distinct children by the explicit Section
10 no-parallel-segment input; the two original bond identities remain
the witnesses throughout this reduction. -/
theorem section15Trans_partner_two_children (orientation : M.BondOrientationWellFormed)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {A : Finset M.Atom} {n : M.Atom} (hn : n ∈ M.section15XPlusZero orientation A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ M.Parent n a ∧ M.Parent n b := by
  obtain ⟨hnnot, e, f, hef, he, hf⟩ := (Finset.mem_filter.mp hn).2
  have hne : orientation.parentAtom e ≠ orientation.childAtom e := by
    rw [he.1]
    exact fun heq => hnnot (heq ▸ he.2)
  have hab : orientation.childAtom e ≠ orientation.childAtom f := by
    intro hab
    exact hef (M.toy_bond_eq_of_endpoints orientation hC h104 hne
      (he.1.trans hf.1.symm) hab)
  refine ⟨orientation.childAtom e, he.2, orientation.childAtom f, hf.2, hab, ?_, ?_⟩
  · rw [← he.1]
    exact ⟨e.1, orientation.parentVia_endpoints e⟩
  · rw [← hf.1]
    exact ⟨f.1, orientation.parentVia_endpoints f⟩

/-- Once one child is missing, a remaining original child forces a
chronological charge before the complete central run can finish. -/
theorem Section15TransDnRun.covered_of_missing_child
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) (hdone : A ∩ fin.remaining = ∅)
    {n gone child : M.Atom} (hnQ : n ∈ M.section15XPlusZero orientation A)
    (hnS : n ∈ st.remaining) (hgone : gone ∉ st.remaining)
    (hchild : child ∈ A ∩ st.remaining) (hng : M.Parent n gone) (hnc : M.Parent n child) :
    n ∈ M.section15TransCovered orientation A steps := by
  induction run generalizing anchor with
  | nil =>
    rw [hdone] at hchild
    exact False.elim (Finset.notMem_empty _ hchild)
  | @cons st next fin C steps step tail ih =>
    have hhead (hc : M.Section15TransChargePiece st.remaining C)
        (hm : ∃ m ∈ C ∩ A, M.Parent n m) :
        n ∈ M.section15TransCovered orientation A ((st, C) :: steps) := by
      exact (M.mem_section15TransCovered orientation A _ n).mpr
        ⟨hnQ, (st, C), List.mem_cons_self, hc, hm⟩
    by_cases hnC : n ∈ C
    · obtain ⟨hc, hm⟩ := step.partner_cut_charged hpath hacyclic hC h104 orientation inv hnQ hnC
      exact hhead hc hm
    by_cases hchildC : child ∈ C
    · have hdeg := inv.partner_degree_three hpath hacyclic hC htop hbottom orientation
        hnQ hnS hgone (Finset.mem_inter.mp hchild).2 hng hnc
      have hm : child ∈ C ∩ A := Finset.mem_inter.mpr ⟨hchildC, (Finset.mem_inter.mp hchild).1⟩
      exact hhead (step.base_cut_charged hpath hacyclic hC htop hbottom h104 orientation
        inv hm hnQ hnS hdeg hnc) ⟨child, hm, hnc⟩
    obtain ⟨anchor', hinv⟩ := step.fixedInvariant hpath hacyclic hC htop hbottom orientation inv
    have hnnext : n ∈ next.remaining := by
      rw [step.remaining_eq]
      exact Finset.mem_sdiff.mpr ⟨hnS, hnC⟩
    have hcnext : child ∈ A ∩ next.remaining := by
      rw [step.remaining_eq]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hchild).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hchild).2, hchildC⟩⟩
    have hgnext : gone ∉ next.remaining := by
      rw [step.remaining_eq]
      exact fun hg => hgone (Finset.mem_sdiff.mp hg).1
    have htail := ih hinv hdone hnnext hgnext hcnext
    obtain ⟨_, entry, he, hc, hm⟩ := (M.mem_section15TransCovered orientation A steps n).mp htail
    exact (M.mem_section15TransCovered orientation A _ n).mpr
      ⟨hnQ, entry, List.mem_cons_of_mem _ he, hc, hm⟩

/-- Every original upper two-connection is eventually charged. The proof
follows its two distinct children through the literal recorded history. -/
theorem Section15TransDnRun.covered_of_two_children
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) (hdone : A ∩ fin.remaining = ∅)
    {n a b : M.Atom} (hnQ : n ∈ M.section15XPlusZero orientation A)
    (hnS : n ∈ st.remaining) (ha : a ∈ A ∩ st.remaining) (hb : b ∈ A ∩ st.remaining)
    (hab : a ≠ b) (hna : M.Parent n a) (hnb : M.Parent n b) :
    n ∈ M.section15TransCovered orientation A steps := by
  induction run generalizing anchor with
  | nil =>
    rw [hdone] at ha
    exact False.elim (Finset.notMem_empty _ ha)
  | @cons st next fin C steps step tail ih =>
    have htail (hcov : n ∈ M.section15TransCovered orientation A steps) :
        n ∈ M.section15TransCovered orientation A ((st, C) :: steps) := by
      obtain ⟨_, entry, he, hc, hm⟩ := (M.mem_section15TransCovered orientation A steps n).mp hcov
      exact (M.mem_section15TransCovered orientation A _ n).mpr
        ⟨hnQ, entry, List.mem_cons_of_mem _ he, hc, hm⟩
    by_cases hnC : n ∈ C
    · obtain ⟨hc, hm⟩ := step.partner_cut_charged hpath hacyclic hC h104 orientation inv hnQ hnC
      exact (M.mem_section15TransCovered orientation A _ n).mpr
        ⟨hnQ, (st, C), List.mem_cons_self, hc, hm⟩
    obtain ⟨anchor', hinv⟩ := step.fixedInvariant hpath hacyclic hC htop hbottom orientation inv
    have hnnext : n ∈ next.remaining := by
      rw [step.remaining_eq]
      exact Finset.mem_sdiff.mpr ⟨hnS, hnC⟩
    have hstay {c : M.Atom} (hc : c ∈ A ∩ st.remaining) (hcC : c ∉ C) :
        c ∈ A ∩ next.remaining := by
      rw [step.remaining_eq]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc).2, hcC⟩⟩
    have hgone {c : M.Atom} (hcC : c ∈ C) : c ∉ next.remaining := by
      rw [step.remaining_eq]
      exact fun hc => (Finset.mem_sdiff.mp hc).2 hcC
    by_cases haC : a ∈ C
    · have hbC : b ∉ C := by
        intro hbC
        exact hab (step.base_atoms_equal orientation
          (Finset.mem_inter.mpr ⟨haC, (Finset.mem_inter.mp ha).1⟩)
          (Finset.mem_inter.mpr ⟨hbC, (Finset.mem_inter.mp hb).1⟩))
      exact htail (tail.covered_of_missing_child hpath hacyclic hC htop hbottom h104
        orientation hinv hdone hnQ hnnext (hgone haC) (hstay hb hbC) hna hnb)
    by_cases hbC : b ∈ C
    · exact htail (tail.covered_of_missing_child hpath hacyclic hC htop hbottom h104
        orientation hinv hdone hnQ hnnext (hgone hbC) (hstay ha haC) hnb hna)
    exact htail (ih hinv hdone hnnext (hstay ha haC) (hstay hb hbC))

/-- Source-faithful chronological coverage of the complete original
`X₀⁺(A)` by the central TRANSDN cuts. -/
theorem Section15TransDnRun.covered_eq
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) :
    M.section15TransCovered orientation A steps = M.section15XPlusZero orientation A := by
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro n hn
  obtain ⟨a, ha, b, hb, hab, hna, hnb⟩ := M.section15Trans_partner_two_children orientation hC h104 hn
  exact run.covered_of_two_children hpath hacyclic hC htop hbottom h104 orientation
    (section15Trans_initial_fixedInvariant w hfull) hdone hn (Finset.mem_univ n)
    (Finset.mem_inter.mpr ⟨ha, Finset.mem_univ a⟩)
    (Finset.mem_inter.mpr ⟨hb, Finset.mem_univ b⟩) hab hna hnb

/-- Number of literal recorded pieces satisfying a source shape property.
Bookkeeping transitions remain in the list but satisfy no nonempty shape. -/
def section15TransCount (M : RawIncidence) (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (M.Section15TransState × Finset M.Atom)) : ℕ :=
  (steps.filter fun e => P e.1.remaining e.2).length

@[simp] theorem section15TransCount_nil (P : Finset M.Atom → Finset M.Atom → Prop) :
    M.section15TransCount P [] = 0 := rfl

@[simp] theorem section15TransCount_cons (P : Finset M.Atom → Finset M.Atom → Prop)
    (entry : M.Section15TransState × Finset M.Atom)
    (steps : List (M.Section15TransState × Finset M.Atom)) :
    M.section15TransCount P (entry :: steps) =
      (if P entry.1.remaining entry.2 then 1 else 0) + M.section15TransCount P steps := by
  by_cases h : P entry.1.remaining entry.2 <;>
    simp [section15TransCount, h, Nat.add_comm]

@[simp] theorem section15TransCovered_nil (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : M.section15TransCovered orientation A [] = ∅ := by
  ext n
  simp [mem_section15TransCovered]

theorem section15TransCovered_cons (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (entry : M.Section15TransState × Finset M.Atom)
    (steps : List (M.Section15TransState × Finset M.Atom)) :
    M.section15TransCovered orientation A (entry :: steps) =
      M.section15TransCovered orientation A [entry] ∪ M.section15TransCovered orientation A steps := by
  ext n
  simp only [mem_section15TransCovered, Finset.mem_union, List.mem_cons]
  aesop

/-- A literal cut can receive at most two of the original charges: it
contains at most one base atom and that atom has exactly two top ports. -/
theorem Section15TransDnStep.covered_card_le_two
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnPrefixStep orientation A st C st') :
    (M.section15TransCovered orientation A [(st, C)]).card ≤ 2 := by
  by_cases hbase : (C ∩ A).Nonempty
  · obtain ⟨m, hm⟩ := hbase
    apply le_trans (Finset.card_le_card (t :=
      (M.section15XPlusZero orientation A).filter fun n => M.Parent n m) ?_)
      (M.toy_parent_card_le_two hpath htop _ m)
    intro n hn
    obtain ⟨hnQ, entry, he, _, child, hc, hnc⟩ :=
      (M.mem_section15TransCovered orientation A _ n).mp hn
    have heq := List.mem_singleton.mp he
    subst entry
    have hcm := step.base_atoms_equal orientation hc hm
    exact Finset.mem_filter.mpr ⟨hnQ, hcm ▸ hnc⟩
  · have hempty : M.section15TransCovered orientation A [(st, C)] = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨_, entry, he, _, child, hc, _⟩ :=
        (M.mem_section15TransCovered orientation A _ n).mp hn
      have heq := List.mem_singleton.mp he
      subst entry
      exact hbase ⟨child, hc⟩
    rw [hempty]
    simp

/-- Only an actual charged shape contributes to chronological coverage. -/
theorem section15TransCovered_singleton_empty (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (entry : M.Section15TransState × Finset M.Atom)
    (hn : ¬ M.Section15TransChargePiece entry.1.remaining entry.2) :
    M.section15TransCovered orientation A [entry] = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hmem
  obtain ⟨_, e, he, hc, _⟩ := (M.mem_section15TransCovered orientation A _ n).mp hmem
  exact hn ((List.mem_singleton.mp he) ▸ hc)

/-- The original two-port multiplicity bound sums over the actual central
history; no particle trajectory or arbitrary enumeration is substituted. -/
theorem Section15TransDnRun.covered_card_le_count
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin) :
    (M.section15TransCovered orientation A steps).card ≤
      2 * M.section15TransCount M.Section15TransChargePiece steps := by
  induction run with
  | nil => simp
  | @cons st next fin C steps step tail ih =>
    rw [M.section15TransCovered_cons orientation A]
    have hu := Finset.card_union_le (M.section15TransCovered orientation A [(st, C)])
      (M.section15TransCovered orientation A steps)
    rw [M.section15TransCount_cons]
    by_cases hc : M.Section15TransChargePiece st.remaining C
    · simp only [hc, ↓reduceIte]
      have htwo := step.covered_card_le_two hpath htop orientation
      omega
    · simp only [hc, ↓reduceIte, zero_add]
      rw [M.section15TransCovered_singleton_empty orientation A (st, C) hc,
        Finset.empty_union]
      exact ih

theorem section15TransCount_charge_le_shapes
    (steps : List (M.Section15TransState × Finset M.Atom)) :
    M.section15TransCount M.Section15TransChargePiece steps ≤
      M.section15TransCount M.PieceIsTwo steps + M.section15TransCount M.PieceIsFour steps +
        M.section15TransCount M.PieceIsThirtyThreeA steps := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
    simp only [section15TransCount_cons]
    by_cases h2 : M.PieceIsTwo entry.1.remaining entry.2 <;>
      by_cases h4 : M.PieceIsFour entry.1.remaining entry.2 <;>
      by_cases h33 : M.PieceIsThirtyThreeA entry.1.remaining entry.2 <;>
      simp only [Section15TransChargePiece, h2, h4, h33, or_false, or_true,
        ↓reduceIte] <;> omega

/-- The source's genuine second-child counting inequality, before the
separate restricted-sigma calculation bounds the number of `{2}` pieces
and establishes the unique `{4}` piece. This is not labeled Proposition
15.6 in full: the complete terminal sweeps and those counts are separate. -/
theorem Section15TransDnRun.two_connection_count
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) :
    (M.section15XPlusZero orientation A).card ≤
      2 * (M.section15TransCount M.PieceIsTwo steps + M.section15TransCount M.PieceIsFour steps +
        M.section15TransCount M.PieceIsThirtyThreeA steps) := by
  rw [← run.covered_eq hpath hacyclic hC htop hbottom h104 orientation hfull w hdone]
  exact (run.covered_card_le_count hpath htop orientation).trans
    (Nat.mul_le_mul_left 2 (M.section15TransCount_charge_le_shapes steps))

end
end Boltzmann.Molecule.RawIncidence
