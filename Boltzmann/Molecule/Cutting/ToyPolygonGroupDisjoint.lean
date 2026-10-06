module

public import Boltzmann.Molecule.Cutting.ToyPolygonRankEnumeration
public import Boltzmann.Molecule.Cutting.ToyPolygonPairCoverage

/-!
# Original-label disjointness within one polygon group

The actual inverse enumeration places every same-parity native atom's two
labels at its two adjacent indices. Distinct such atoms therefore have no
original label in common. Combining this pointwise fact with the existing
original pair coverage shows that two pairs sharing an original label
either are the same unordered pair or belong to different groups.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Distinct original atoms of the same group and parity have disjoint
original pairs, with all four endpoint comparisons kept explicit. -/
theorem toyPolygonPair_disjoint (m : ℕ) (group : Fin 4)
    (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (hne : firstAtom ≠ secondAtom) :
    toyPolygonPairFirst m group firstAtom ≠ toyPolygonPairFirst m group secondAtom ∧
      toyPolygonPairFirst m group firstAtom ≠ toyPolygonPairSecond m group secondAtom ∧
      toyPolygonPairSecond m group firstAtom ≠ toyPolygonPairFirst m group secondAtom ∧
      toyPolygonPairSecond m group firstAtom ≠ toyPolygonPairSecond m group secondAtom := by
  have hfirstRanks := toyPolygonRankEnumeration_symm_pair m group firstAtom hfirst
  have hsecondRanks := toyPolygonRankEnumeration_symm_pair m group secondAtom hsecond
  have hvalues : firstAtom.val ≠ secondAtom.val := fun heq => hne (Fin.ext heq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun label => ((toyPolygonRankEnumeration m group).symm label).val) heq
    rw [hfirstRanks.1, hsecondRanks.1] at h
    exact hvalues h
  · intro heq
    have h := congrArg (fun label => ((toyPolygonRankEnumeration m group).symm label).val) heq
    rw [hfirstRanks.1, hsecondRanks.2] at h
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    omega
  · intro heq
    have h := congrArg (fun label => ((toyPolygonRankEnumeration m group).symm label).val) heq
    rw [hfirstRanks.2, hsecondRanks.1] at h
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    omega
  · intro heq
    have h := congrArg (fun label => ((toyPolygonRankEnumeration m group).symm label).val) heq
    rw [hfirstRanks.2, hsecondRanks.2] at h
    simp only [Fin.val_succ] at h
    exact hvalues (by omega)

/-- An actual original label shared by two same-group pairs determines
the same native atom, independently of which endpoint it occupies. -/
theorem toyPolygonPair_shared_label_eq (m : ℕ) (group : Fin 4)
    (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (label : Fin (2 * m + 2))
    (hleft : label = toyPolygonPairFirst m group firstAtom ∨
      label = toyPolygonPairSecond m group firstAtom)
    (hright : label = toyPolygonPairFirst m group secondAtom ∨
      label = toyPolygonPairSecond m group secondAtom) :
    firstAtom = secondAtom := by
  by_contra hne
  obtain ⟨hff, hfs, hsf, hss⟩ := toyPolygonPair_disjoint m group firstAtom secondAtom hfirst hsecond hne
  rcases hleft with hleft | hleft <;> rcases hright with hright | hright
  · exact hff (hleft.symm.trans hright)
  · exact hfs (hleft.symm.trans hright)
  · exact hsf (hleft.symm.trans hright)
  · exact hss (hleft.symm.trans hright)

/-- Two actual distinct-label pairs with a common original label either
are the same unordered pair or have different original reflection groups.
The original pair-sum residues supply their atom witnesses through the
existing coverage theorem; no disjointness or count certificate is assumed. -/
theorem toyPolygonPair_shared_label_group_cases (m : ℕ) (hm : 2 ≤ m)
    (firstGroup secondGroup : Fin 4)
    (first second nextFirst nextSecond : Fin (2 * m + 2))
    (hne : first ≠ second) (hnextNe : nextFirst ≠ nextSecond)
    (hfirstGroup : (first.val + second.val) % (2 * m + 2) =
      (firstGroup.val + (2 * m + 2) - 1) % (2 * m + 2))
    (hsecondGroup : (nextFirst.val + nextSecond.val) % (2 * m + 2) =
      (secondGroup.val + (2 * m + 2) - 1) % (2 * m + 2))
    (label : Fin (2 * m + 2)) (hleft : label = first ∨ label = second)
    (hright : label = nextFirst ∨ label = nextSecond) :
    ((first = nextFirst ∧ second = nextSecond) ∨
      (first = nextSecond ∧ second = nextFirst)) ∨ firstGroup ≠ secondGroup := by
  by_cases hgroups : firstGroup = secondGroup
  · subst secondGroup
    obtain ⟨firstAtom, ⟨hfirstParity, hfirstPair⟩, _⟩ :=
      (toyPolygonPair_group_iff_existsUnique m hm firstGroup first second hne).mp hfirstGroup
    obtain ⟨secondAtom, ⟨hsecondParity, hsecondPair⟩, _⟩ :=
      (toyPolygonPair_group_iff_existsUnique m hm firstGroup nextFirst nextSecond hnextNe).mp hsecondGroup
    have hleftAtom : label = toyPolygonPairFirst m firstGroup firstAtom ∨
        label = toyPolygonPairSecond m firstGroup firstAtom := by
      rcases hfirstPair with hordered | hswapped
      · simpa only [hordered.1, hordered.2] using hleft
      · simpa only [hswapped.1, hswapped.2, or_comm] using hleft
    have hrightAtom : label = toyPolygonPairFirst m firstGroup secondAtom ∨
        label = toyPolygonPairSecond m firstGroup secondAtom := by
      rcases hsecondPair with hordered | hswapped
      · simpa only [hordered.1, hordered.2] using hright
      · simpa only [hswapped.1, hswapped.2, or_comm] using hright
    have hatoms := toyPolygonPair_shared_label_eq m firstGroup firstAtom secondAtom
      hfirstParity hsecondParity label hleftAtom hrightAtom
    subst secondAtom
    left
    rcases hfirstPair with ⟨hfirst, hsecond⟩ | ⟨hsecond, hfirst⟩ <;>
      rcases hsecondPair with ⟨hnextFirst, hnextSecond⟩ | ⟨hnextSecond, hnextFirst⟩
    · exact .inl ⟨hfirst.symm.trans hnextFirst, hsecond.symm.trans hnextSecond⟩
    · exact .inr ⟨hfirst.symm.trans hnextSecond, hsecond.symm.trans hnextFirst⟩
    · exact .inr ⟨hfirst.symm.trans hnextSecond, hsecond.symm.trans hnextFirst⟩
    · exact .inl ⟨hfirst.symm.trans hnextFirst, hsecond.symm.trans hnextSecond⟩
  · exact .inr hgroups

end Boltzmann.Molecule
