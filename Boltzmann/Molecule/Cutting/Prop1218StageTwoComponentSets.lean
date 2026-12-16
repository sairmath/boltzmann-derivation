module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation

/-!
# Actual lower component sets under cuts in one original component

Components use the ordinary bonds surviving in the displayed whole state.
Their finite collection is the image of the lower carrier under its actual
component map, so every listed component has a real anchor in that carrier.

If a smaller whole state keeps all atoms outside one original lower
component C, every other original lower component stays unchanged. The
remaining components are exactly those anchored in the surviving part of
C. These two finite collections are disjoint, giving a balanced component
count without natural-number subtraction. No forest, boundary bijection,
marked-component count, or detached molecule is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Ordinary current lower components, each represented by its full atom
set and anchored at an actual member of the displayed lower carrier. -/
noncomputable def proposition1218StageTwoLowerComponents (M : RawIncidence)
    (S L : Finset M.Atom) : Finset (Finset M.Atom) := by
  classical
  exact L.image (M.proposition1218StageTwoLowerComponent S L)

/-- Component membership has a genuine lower anchor in the same state. -/
theorem p1218_mem_lowerComponents (S L K : Finset M.Atom) :
    K ∈ M.proposition1218StageTwoLowerComponents S L ↔
      ∃ a ∈ L, M.proposition1218StageTwoLowerComponent S L a = K := by
  classical
  exact Finset.mem_image

/-- Cuts confined to C leave every other original component unchanged.
The affected current components are precisely those with an anchor in C. -/
theorem p1218_lowerComponents_cut_decomposition
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (_ha : a ∈ U.lower)
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \
      M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
    M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
      (M.proposition1218StageTwoLowerComponents U.state U.lower).erase C ∪
        (C ∩ T).image
          (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T)) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  change M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
    (M.proposition1218StageTwoLowerComponents U.state U.lower).erase C ∪
      (C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))
  ext K
  constructor
  · intro member
    obtain ⟨b, hb, equal⟩ := (p1218_mem_lowerComponents T (U.lower ∩ T) K).mp member
    have lower := (Finset.mem_inter.mp hb).1
    by_cases inside : b ∈ C
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨b, Finset.mem_inter.mpr ⟨inside, (Finset.mem_inter.mp hb).2⟩, equal⟩)
    · have outside : b ∈ U.lower \ C := Finset.mem_sdiff.mpr ⟨lower, inside⟩
      have same := p1218_component_outside_component hpath hno hTS hkeep outside
      have different : K ≠ C := by
        intro equalC
        have self : b ∈ M.proposition1218StageTwoLowerComponent U.state U.lower b :=
          p1218_lowerComponent_self lower
        have componentEqual : M.proposition1218StageTwoLowerComponent U.state U.lower b = C :=
          same.symm.trans (equal.trans equalC)
        exact inside (componentEqual ▸ self)
      have oldMember : K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower :=
        (p1218_mem_lowerComponents U.state U.lower K).mpr
          ⟨b, lower, same.symm.trans equal⟩
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨different, oldMember⟩)
  · intro member
    rcases Finset.mem_union.mp member with old | affected
    · obtain ⟨different, oldMember⟩ := Finset.mem_erase.mp old
      obtain ⟨b, lower, equal⟩ := (p1218_mem_lowerComponents U.state U.lower K).mp oldMember
      have outside : b ∉ C := by
        intro inside
        have same : M.proposition1218StageTwoLowerComponent U.state U.lower b = C :=
          p1218_lowerComponent_eq_of_mem inside
        exact different (equal.symm.trans same)
      have current : b ∈ T := hkeep (Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state U lower, outside⟩)
      have same := p1218_component_outside_component hpath hno hTS hkeep
        (Finset.mem_sdiff.mpr ⟨lower, outside⟩)
      exact (p1218_mem_lowerComponents T (U.lower ∩ T) K).mpr
        ⟨b, Finset.mem_inter.mpr ⟨lower, current⟩, same.trans equal⟩
    · obtain ⟨b, member, equal⟩ := Finset.mem_image.mp affected
      have lower : b ∈ U.lower := p1218_lowerComponent_subset U.state U.lower a
        (Finset.mem_inter.mp member).1
      exact (p1218_mem_lowerComponents T (U.lower ∩ T) K).mpr
        ⟨b, Finset.mem_inter.mpr ⟨lower, (Finset.mem_inter.mp member).2⟩, equal⟩

/-- A component anchored in the surviving part of C cannot equal any
other old component. This is a component-set fact with no cut assumptions. -/
theorem p1218_lowerComponents_cut_disjoint (S L T : Finset M.Atom) (a : M.Atom) :
    let C := M.proposition1218StageTwoLowerComponent S L a
    Disjoint ((M.proposition1218StageTwoLowerComponents S L).erase C)
      ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (L ∩ T))) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S L a
  change Disjoint ((M.proposition1218StageTwoLowerComponents S L).erase C)
    ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (L ∩ T)))
  apply Finset.disjoint_left.mpr
  intro K old affected
  obtain ⟨different, oldMember⟩ := Finset.mem_erase.mp old
  obtain ⟨b, _, oldEqual⟩ := (p1218_mem_lowerComponents S L K).mp oldMember
  obtain ⟨q, member, currentEqual⟩ := Finset.mem_image.mp affected
  have inC := (Finset.mem_inter.mp member).1
  have current : q ∈ L ∩ T := Finset.mem_inter.mpr
    ⟨p1218_lowerComponent_subset S L a inC, (Finset.mem_inter.mp member).2⟩
  have self : q ∈ M.proposition1218StageTwoLowerComponent T (L ∩ T) q :=
    p1218_lowerComponent_self current
  have inK : q ∈ K := currentEqual ▸ self
  have inOld : q ∈ M.proposition1218StageTwoLowerComponent S L b := by
    rw [oldEqual]
    exact inK
  have same : M.proposition1218StageTwoLowerComponent S L b = C :=
    p1218_lowerComponent_eq_of_overlap inOld inC
  exact different (oldEqual.symm.trans same)

/-- Balanced component cardinality: one old component is replaced by its
actual surviving components, while the entire original complement remains. -/
theorem p1218_lowerComponents_cut_card
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower)
    {T : Finset M.Atom} (hTS : T ⊆ U.state)
    (hkeep : U.state \
      M.proposition1218StageTwoLowerComponent U.state U.lower a ⊆ T) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
    (M.proposition1218StageTwoLowerComponents U.state U.lower).card +
        ((C ∩ T).image
          (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))).card =
      (M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card + 1 := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  change (M.proposition1218StageTwoLowerComponents U.state U.lower).card +
      ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))).card =
    (M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card + 1
  have decomposition : M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
      (M.proposition1218StageTwoLowerComponents U.state U.lower).erase C ∪
        (C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T)) :=
    p1218_lowerComponents_cut_decomposition hpath hno ha hTS hkeep
  have disjoint : Disjoint ((M.proposition1218StageTwoLowerComponents U.state U.lower).erase C)
      ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))) :=
    p1218_lowerComponents_cut_disjoint U.state U.lower T a
  have counts := congrArg Finset.card decomposition
  rw [Finset.card_union_of_disjoint disjoint] at counts
  have member : C ∈ M.proposition1218StageTwoLowerComponents U.state U.lower :=
    (p1218_mem_lowerComponents U.state U.lower C).mpr ⟨a, ha, rfl⟩
  have erased := Finset.card_erase_add_one member
  omega

end Boltzmann.Molecule.RawIncidence
