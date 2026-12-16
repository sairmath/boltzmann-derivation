module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentSets
public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents

/-!
# Paying lower Four outputs with actual full components

The budget is the finite set of actual ordinary lower components that are
full in the displayed whole state. Removing one complete component keeps
every other component and all its lower degrees unchanged. The budget
therefore loses exactly that component when it was full, and loses nothing
otherwise.

Each actual full component is also an ambient component of the same lower
carrier: fullness rules out a broken boundary bond. This gives an injection
into the usual full-component quotient without identifying nonfull
components or assuming a numerical bound. The counter here concerns the
lower carrier, not the existing upper FullComponentNumber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual ordinary components of L that are full in the whole state S. -/
noncomputable def p1218_fullLowerComponents (M : RawIncidence)
    (S L : Finset M.Atom) : Finset (Finset M.Atom) := by
  classical
  exact (M.proposition1218StageTwoLowerComponents S L).filter (M.r106IsFullIn S)

/-- Exhausting one whole lower component removes just that possible entry
from the actual full-component budget. No selection order is assumed. -/
theorem p1218_fullLowerComponents_cut_eq
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
    M.p1218_fullLowerComponents (U.state \ C) (U.lower ∩ (U.state \ C)) =
      (M.p1218_fullLowerComponents U.state U.lower).erase C := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  let T := U.state \ C
  change M.p1218_fullLowerComponents T (U.lower ∩ T) =
    (M.p1218_fullLowerComponents U.state U.lower).erase C
  have empty : C ∩ T = ∅ := by
    ext x
    simp only [T, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto
  have components : M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
      (M.proposition1218StageTwoLowerComponents U.state U.lower).erase C := by
    have decomposition := p1218_lowerComponents_cut_decomposition hpath hno ha
      (T := T) Finset.sdiff_subset (Finset.Subset.refl _)
    change M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
      (M.proposition1218StageTwoLowerComponents U.state U.lower).erase C ∪
        (C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))
      at decomposition
    simpa only [empty, Finset.image_empty, Finset.union_empty] using decomposition
  have degree (K : Finset M.Atom)
      (member : K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower)
      (different : K ≠ C) (x : M.Atom) (hx : x ∈ K) :
      M.degreeIn T x = M.degreeIn U.state x := by
    obtain ⟨b, hb, equal⟩ := (p1218_mem_lowerComponents U.state U.lower K).mp member
    have inComponent : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower b :=
      equal.symm ▸ hx
    have lower := p1218_lowerComponent_subset U.state U.lower b inComponent
    have outside : x ∉ C := by
      intro inside
      have same : M.proposition1218StageTwoLowerComponent U.state U.lower b = C :=
        p1218_lowerComponent_eq_of_overlap inComponent inside
      exact different (equal.symm.trans same)
    exact p1218_component_outside_degree hpath hno Finset.sdiff_subset
      (Finset.Subset.refl _) (Finset.mem_sdiff.mpr ⟨lower, outside⟩)
  ext K
  simp only [p1218_fullLowerComponents, Finset.mem_filter, components, Finset.mem_erase]
  constructor
  · rintro ⟨⟨different, member⟩, full⟩
    refine ⟨different, member, ?_⟩
    intro x hx
    exact (degree K member different x hx).symm.trans (full x hx)
  · rintro ⟨different, member, full⟩
    refine ⟨⟨different, member⟩, ?_⟩
    intro x hx
    exact (degree K member different x hx).trans (full x hx)

/-- The remaining budget plus the actual full-component indicator is the
original budget. All subtraction is avoided in this natural-number form. -/
theorem p1218_fullLowerComponents_cut_card
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
    (M.p1218_fullLowerComponents (U.state \ C) (U.lower ∩ (U.state \ C))).card +
        (if M.r106IsFullIn U.state C then 1 else 0) =
      (M.p1218_fullLowerComponents U.state U.lower).card := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  change (M.p1218_fullLowerComponents (U.state \ C) (U.lower ∩ (U.state \ C))).card +
      (if M.r106IsFullIn U.state C then 1 else 0) =
    (M.p1218_fullLowerComponents U.state U.lower).card
  rw [p1218_fullLowerComponents_cut_eq hpath hno ha]
  by_cases full : M.r106IsFullIn U.state C
  · have member : C ∈ M.p1218_fullLowerComponents U.state U.lower := by
      apply Finset.mem_filter.mpr
      exact ⟨(p1218_mem_lowerComponents U.state U.lower C).mpr ⟨a, ha, rfl⟩, full⟩
    simpa only [ite_eq_left full] using Finset.card_erase_add_one member
  · have absent : C ∉ M.p1218_fullLowerComponents U.state U.lower := by
      intro member
      exact full (Finset.mem_filter.mp member).2
    simp only [ite_eq_right full, Nat.add_zero]
    exact congrArg Finset.card (Finset.erase_eq_of_notMem absent)

/-- Actual full components inject into the ambient full-component quotient
on the same lower carrier. No relation between nonfull components is used. -/
theorem p1218_fullLowerComponents_card_le_ambient
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (S L : Finset M.Atom) :
    (M.p1218_fullLowerComponents S L).card ≤
      Nat.card {c : M.BondComponent L // M.r106IsFullIn S (M.componentOfClass L c)} := by
  classical
  let source := {C : Finset M.Atom // C ∈ M.p1218_fullLowerComponents S L}
  let target := {c : M.BondComponent L // M.r106IsFullIn S (M.componentOfClass L c)}
  have anchored (C : source) :
      ∃ a ∈ L, M.proposition1218StageTwoLowerComponent S L a = C.1 :=
    (p1218_mem_lowerComponents S L C.1).mp (Finset.mem_filter.mp C.2).1
  let representative (C : source) : M.Atom := Classical.choose (anchored C)
  have rep_mem (C : source) : representative C ∈ L :=
    (Classical.choose_spec (anchored C)).1
  have rep_component (C : source) :
      M.proposition1218StageTwoLowerComponent S L (representative C) = C.1 :=
    (Classical.choose_spec (anchored C)).2
  let inLayer (C : source) : M.AtomIn L := ⟨representative C, rep_mem C⟩
  let ambient (C : source) : M.BondComponent L := M.atomBondComponent L (inLayer C)
  have atoms (C : source) : M.componentOfClass L (ambient C) = C.1 := by
    have post : M.proposition1218StageTwoLowerComponent S L (representative C) =
        M.postCutComponentOfAtomIn S L (inLayer C) :=
      p1218_lowerComponent_eq_postCutComponent (rep_mem C)
    have full : M.r106IsFullIn S (M.postCutComponentOfAtomIn S L (inLayer C)) := by
      rw [← post, rep_component C]
      exact (Finset.mem_filter.mp C.2).2
    have same := p1218_postCutComponent_eq_of_postCutFull hpath htop hbottom full
    change M.componentOfAtomIn L (inLayer C) = C.1
    rw [← same, ← post, rep_component C]
  have full (C : source) : M.r106IsFullIn S (M.componentOfClass L (ambient C)) := by
    rw [atoms C]
    exact (Finset.mem_filter.mp C.2).2
  let f : source → target := fun C => ⟨ambient C, full C⟩
  have injective : Function.Injective f := by
    intro C D equal
    have classes : ambient C = ambient D := congrArg Subtype.val equal
    have carriers := congrArg (M.componentOfClass L) classes
    rw [atoms C, atoms D] at carriers
    exact Subtype.ext carriers
  have bound : Nat.card source ≤ Nat.card target := Nat.card_le_card_of_injective f injective
  simpa only [source, target, Nat.card_eq_fintype_card, Fintype.card_coe] using bound

end Boltzmann.Molecule.RawIncidence
