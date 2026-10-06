module

public import Boltzmann.Molecule.Section15Transversal

/-!
# Proposition 15.4(1): normalize the actual transversal decomposition

Locked source: arXiv:2408.07818v3, printed pages 180--181.
Keep precisely those original upper components with a bond to `A`, and
move the remaining upper components to the lower set. The resulting
decomposition is transversal, and each of its upper components has an
actual parent bond into `A`. No connectivity or rank conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence} {A : Finset M.Atom}

/-- Membership in an original upper component with an actual bond to `A`. -/
def Section15Attached (w : M.Section15TransversalWitness A)
    (a : M.AtomIn w.plus) : Prop :=
  ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
    M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c

/-- The upper part obtained by keeping exactly the attached components. -/
def section15AttachedPlus (w : M.Section15TransversalWitness A) : Finset M.Atom :=
  w.plus.attach.filter (M.Section15Attached w) |>.image Subtype.val

theorem mem_section15AttachedPlus (w : M.Section15TransversalWitness A)
    (a : M.Atom) :
    a ∈ M.section15AttachedPlus w ↔ ∃ ha : a ∈ w.plus,
      M.Section15Attached w ⟨a, ha⟩ := by
  simp [section15AttachedPlus]

theorem section15AttachedPlus_subset (w : M.Section15TransversalWitness A) :
    M.section15AttachedPlus w ⊆ w.plus := by
  intro a ha
  exact ((M.mem_section15AttachedPlus w a).mp ha).choose

/-- Attachment is constant on each original upper component. -/
theorem section15Attached_of_same (w : M.Section15TransversalWitness A)
    {a b : M.AtomIn w.plus} (same : M.SameBondComponentWithin w.plus a b)
    (attached : M.Section15Attached w b) : M.Section15Attached w a := by
  obtain ⟨c, d, hd, hbc, hcd⟩ := attached
  exact ⟨c, d, hd, Relation.EqvGen.trans _ _ _ same hbc, hcd⟩

private theorem attachedPlus_component_closed (w : M.Section15TransversalWitness A)
    {a b : M.AtomIn w.plus} (same : M.SameBondComponentWithin w.plus a b)
    (ha : a.1 ∈ M.section15AttachedPlus w) : b.1 ∈ M.section15AttachedPlus w := by
  obtain ⟨_, attached⟩ := (M.mem_section15AttachedPlus w a.1).mp ha
  apply (M.mem_section15AttachedPlus w b.1).mpr
  exact ⟨b.2, M.section15Attached_of_same w (Relation.EqvGen.symm _ _ same) attached⟩

private theorem same_restrict_attachedPlus (w : M.Section15TransversalWitness A)
    {a b : M.AtomIn w.plus} (same : M.SameBondComponentWithin w.plus a b) :
    ∀ (ha : a.1 ∈ M.section15AttachedPlus w) (hb : b.1 ∈ M.section15AttachedPlus w),
      M.SameBondComponentWithin (M.section15AttachedPlus w) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  induction same with
  | rel a b adjacent =>
      intro ha hb
      exact Relation.EqvGen.rel _ _ adjacent
  | refl a =>
      intro ha hb
      exact Relation.EqvGen.refl _
  | symm a b _ ih =>
      intro ha hb
      exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ihab ihbc =>
      intro ha hc
      have hb := attachedPlus_component_closed w hab ha
      exact Relation.EqvGen.trans _ _ _ (ihab ha hb) (ihbc hb hc)

/-- Each normalized upper component contains an atom with a bond into `A`.
Connectivity here is inside the NEW upper set, not merely the original one. -/
theorem section15AttachedPlus_has_bond (w : M.Section15TransversalWitness A)
    (a : M.AtomIn (M.section15AttachedPlus w)) :
    ∃ b : M.AtomIn (M.section15AttachedPlus w), ∃ c ∈ A,
      M.SameBondComponentWithin (M.section15AttachedPlus w) a b ∧ M.Parent b.1 c := by
  obtain ⟨ha, b, c, hc, same, parent⟩ :=
    (M.mem_section15AttachedPlus w a.1).mp a.2
  have hb : b.1 ∈ M.section15AttachedPlus w :=
    attachedPlus_component_closed w same a.2
  exact ⟨⟨b.1, hb⟩, c, hc, same_restrict_attachedPlus w same a.2 hb, parent⟩

private theorem plus_not_base (w : M.Section15TransversalWitness A)
    {a : M.Atom} (ha : a ∈ w.plus) : a ∉ A := by
  have h := Finset.mem_union_left w.minus ha
  rw [w.cover] at h
  exact (Finset.mem_sdiff.mp h).2

private theorem attached_of_parent_base (w : M.Section15TransversalWitness A)
    {a c : M.Atom} (ha : a ∈ w.plus) (hc : c ∈ A) (parent : M.Parent a c) :
    a ∈ M.section15AttachedPlus w := by
  apply (M.mem_section15AttachedPlus w a).mpr
  exact ⟨ha, ⟨a, ha⟩, c, hc, Relation.EqvGen.refl _, parent⟩

private theorem attached_of_parent_attached (w : M.Section15TransversalWitness A)
    {a c : M.Atom} (ha : a ∈ w.plus) (hc : c ∈ M.section15AttachedPlus w)
    (parent : M.Parent a c) : a ∈ M.section15AttachedPlus w := by
  obtain ⟨hcOld, attached⟩ := (M.mem_section15AttachedPlus w c).mp hc
  apply (M.mem_section15AttachedPlus w a).mpr
  refine ⟨ha, M.section15Attached_of_same w ?_ attached⟩
  exact Relation.EqvGen.rel _ _ (Or.inl parent)

/-- The normalized actual decomposition from Proposition 15.4(1). -/
def section15NormalizeTransversal (w : M.Section15TransversalWitness A) :
    M.Section15TransversalWitness A where
  plus := M.section15AttachedPlus w
  minus := w.minus ∪ (w.plus \ M.section15AttachedPlus w)
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro a ha hminus
    rcases Finset.mem_union.mp hminus with hm | hm
    · exact Finset.disjoint_left.mp w.disjoint
        (M.section15AttachedPlus_subset w ha) hm
    · exact (Finset.mem_sdiff.mp hm).2 ha
  cover := by
    ext a
    have sub := M.section15AttachedPlus_subset w
    have old : a ∈ w.plus ∪ w.minus ↔ a ∈ Finset.univ \ A := by rw [w.cover]
    simp only [Finset.mem_union, Finset.mem_sdiff] at old ⊢
    constructor
    · rintro (ha | hm | ⟨hp, _⟩)
      · exact old.mp (Or.inl (sub ha))
      · exact old.mp (Or.inr hm)
      · exact old.mp (Or.inl hp)
    · intro h
      rcases old.mpr h with hp | hm
      · by_cases ha : a ∈ M.section15AttachedPlus w
        · exact Or.inl ha
        · exact Or.inr (Or.inr ⟨hp, ha⟩)
      · exact Or.inr (Or.inl hm)
  minus_not_parent := by
    intro a ha b hb parent
    rcases Finset.mem_union.mp ha with ha | ha
    · apply w.minus_not_parent a ha b _ parent
      rcases Finset.mem_union.mp hb with hb | hb
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (M.section15AttachedPlus_subset w hb)
    · obtain ⟨haOld, haNot⟩ := Finset.mem_sdiff.mp ha
      apply haNot
      rcases Finset.mem_union.mp hb with hb | hb
      · exact attached_of_parent_base w haOld hb parent
      · exact attached_of_parent_attached w haOld hb parent
  base_not_parent := by
    intro a ha b hb
    exact w.base_not_parent a ha b (M.section15AttachedPlus_subset w hb)

/-- Proposition 15.4(1), formulated on actual atom/bond components.
It holds for every transversal witness, even without assuming `A` connected. -/
theorem section15_exists_normalized_transversal
    (transversal : M.Section15IsTransversal A) :
    ∃ w : M.Section15TransversalWitness A,
      ∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
        M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c := by
  obtain ⟨w⟩ := transversal
  exact ⟨M.section15NormalizeTransversal w, M.section15AttachedPlus_has_bond w⟩

end

end Boltzmann.Molecule.RawIncidence
