module

public import Boltzmann.Molecule.Cutting.ToyComponentCount

/-!
# Section 11: the exact component change in an arbitrary forest

Locked source: arXiv:2408.07818v3, printed pages 104–107 and 117–118.

A connected cut belongs to one original component. The actual boundary map
parametrizes precisely the affected surviving components; every untouched
component is transported by inclusion with its original identity unchanged.
The resulting count applies also when the lower molecule has become a
forest with several components during the algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Inclusion of the complement induces the original component identity. -/
noncomputable def toyComplementComponentMap (M : RawIncidence)
    (D A : Finset M.Atom) : M.BondComponent (D \ A) → M.BondComponent D :=
  Quotient.map (fun n => ⟨n.1, (Finset.mem_sdiff.mp n.2).1⟩)
    (fun _ _ h => toy_sameBondComponent_mono Finset.sdiff_subset h)

/-- All atoms of a connected cut lie in the same original component. -/
theorem toy_cut_atomComponent_eq (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected) (a b : M.AtomIn A) :
    M.atomBondComponent D ⟨a.1, hAD a.2⟩ =
      M.atomBondComponent D ⟨b.1, hAD b.2⟩ := by
  apply (M.bondComponentMk_eq_iff D _ _).mpr
  exact toy_sameBondComponent_mono hAD
    ((M.bondSimpleGraph_reachable_iff A a b).mp (hAconn a b))

/-- Every boundary component maps to the original component of the cut. -/
theorem toy_boundary_original_component (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (a : M.AtomIn A) (q : ↥(M.toyBoundaryAtoms D A)) :
    M.toyComplementComponentMap D A (M.toyBoundaryComponent D A q) =
      M.atomBondComponent D ⟨a.1, hAD a.2⟩ := by
  obtain ⟨hq, b, hb, hbq⟩ := Finset.mem_filter.mp q.2
  have hqb : M.atomBondComponent D ⟨q.1, (Finset.mem_sdiff.mp hq).1⟩ =
      M.atomBondComponent D ⟨b, hAD hb⟩ :=
    (M.bondComponentMk_eq_iff D _ _).mpr
      (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hbq))
  exact hqb.trans (M.toy_cut_atomComponent_eq hAD hAconn ⟨b, hb⟩ a)

/-- A surviving component in the original cut component has an actual
attachment to the cut, by the last boundary crossing of its original path. -/
theorem toy_exists_boundary_of_original_component (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (a : M.AtomIn A) (c : M.BondComponent (D \ A))
    (hc : M.toyComplementComponentMap D A c =
      M.atomBondComponent D ⟨a.1, hAD a.2⟩) :
    ∃ q : ↥(M.toyBoundaryAtoms D A), M.toyBoundaryComponent D A q = c := by
  classical
  induction c using Quotient.inductionOn with
  | _ c =>
      have hsame := (M.bondComponentMk_eq_iff D _ _).mp hc
      have hpath := ((M.bondSimpleGraph_reachable_iff D _ _).mpr hsame).symm
      rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
      obtain ⟨q, hqboundary, hqc⟩ := M.toy_last_boundary_on_path hpath a.2
        (Finset.mem_sdiff.mp c.2).2
      exact ⟨⟨q.1, Finset.mem_filter.mpr ⟨q.2, hqboundary⟩⟩,
        (M.bondComponentMk_eq_iff (D \ A) q c).mpr hqc⟩

/-- The affected survivors are exactly the canonical image of boundary
atoms, even when other original components of the forest are present. -/
theorem toy_affected_component_iff (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (a : M.AtomIn A) (c : M.BondComponent (D \ A)) :
    M.toyComplementComponentMap D A c = M.atomBondComponent D ⟨a.1, hAD a.2⟩ ↔
      ∃ q : ↥(M.toyBoundaryAtoms D A), M.toyBoundaryComponent D A q = c := by
  constructor
  · exact M.toy_exists_boundary_of_original_component hAD a c
  · rintro ⟨q, rfl⟩
    exact M.toy_boundary_original_component hAD hAconn a q

/-- Every original component other than the cut component retains all its
atoms in the complement. -/
theorem toy_untouched_component_subset_complement (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected) (a : M.AtomIn A)
    {c : M.BondComponent D}
    (hc : c ≠ M.atomBondComponent D ⟨a.1, hAD a.2⟩) :
    M.toySelectedComponentAtoms D {c} ⊆ D \ A := by
  intro n hn
  have hnD := M.toySelectedComponentAtoms_subset D {c} hn
  refine Finset.mem_sdiff.mpr ⟨hnD, ?_⟩
  intro hnA
  have hnc : M.atomBondComponent D ⟨n, hnD⟩ = c :=
    Finset.mem_singleton.mp ((M.mem_toySelectedComponentAtoms D {c} ⟨n, hnD⟩).mp hn)
  exact hc (hnc.symm.trans (M.toy_cut_atomComponent_eq hAD hAconn ⟨n, hnA⟩ a))

/-- Inclusion is injective on untouched components. The proof restricts
actual paths to their entire old component before lifting into the complement. -/
theorem toyComplementComponentMap_injOn_untouched (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected) (a : M.AtomIn A) :
    Set.InjOn (M.toyComplementComponentMap D A)
      {c | M.toyComplementComponentMap D A c ≠
        M.atomBondComponent D ⟨a.1, hAD a.2⟩} := by
  intro c hc d _ hcd
  induction c using Quotient.inductionOn with
  | _ c =>
      induction d using Quotient.inductionOn with
      | _ d =>
          let cD : M.AtomIn D := ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
          let dD : M.AtomIn D := ⟨d.1, (Finset.mem_sdiff.mp d.2).1⟩
          let original := M.atomBondComponent D cD
          let R := M.toySelectedComponentAtoms D {original}
          have hsame : M.SameBondComponentWithin D cD dD :=
            (M.bondComponentMk_eq_iff D cD dD).mp hcd
          have hcR : c.1 ∈ R := by
            rw [M.mem_toySelectedComponentAtoms D {original} cD]
            exact Finset.mem_singleton.mpr rfl
          have hdR : d.1 ∈ R := by
            rw [M.mem_toySelectedComponentAtoms D {original} dD]
            exact Finset.mem_singleton.mpr hcd.symm
          have hsameR := M.toy_sameBondComponent_restrict_closed
            (fun _ hn _ hm hnm => M.toySelectedComponentAtoms_closed D {original} hn hm hnm)
            hsame hcR hdR
          have hRsub : R ⊆ D \ A :=
            M.toy_untouched_component_subset_complement hAD hAconn a hc
          exact (M.bondComponentMk_eq_iff (D \ A) c d).mpr
            (toy_sameBondComponent_mono hRsub hsameR)

/-- Every original untouched component has a surviving representative, and
inclusion takes it back to its original identity. -/
theorem toyComplementComponentMap_surjective_untouched (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hAconn : (M.bondSimpleGraph A).Preconnected) (a : M.AtomIn A)
    (c : M.BondComponent D)
    (hc : c ≠ M.atomBondComponent D ⟨a.1, hAD a.2⟩) :
    ∃ d : M.BondComponent (D \ A), M.toyComplementComponentMap D A d = c := by
  classical
  let n : M.AtomIn D := Quotient.out c
  have hn : n.1 ∈ M.toySelectedComponentAtoms D {c} := by
    rw [M.mem_toySelectedComponentAtoms D {c} n]
    exact Finset.mem_singleton.mpr (Quotient.out_eq c)
  have hnR := M.toy_untouched_component_subset_complement hAD hAconn a hc hn
  exact ⟨M.atomBondComponent (D \ A) ⟨n.1, hnR⟩, Quotient.out_eq c⟩

/-- Exact component change after removing a nonempty connected subset of
an arbitrary forest. All affected and untouched component counts come from
the proved endpoint and inclusion maps. -/
theorem toy_forest_component_difference (M : RawIncidence)
    {D A : Finset M.Atom} (hAD : A ⊆ D) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected) :
    (M.bondComponentNumber (D \ A) : ℤ) - M.bondComponentNumber D =
      (M.toyBoundaryAtoms D A).card - 1 := by
  classical
  obtain ⟨a, ha⟩ := hA
  let aA : M.AtomIn A := ⟨a, ha⟩
  let original := M.atomBondComponent D ⟨a, hAD ha⟩
  let affected : Finset (M.BondComponent (D \ A)) :=
    Finset.univ.image (M.toyBoundaryComponent D A)
  let untouched := Finset.univ \ affected
  have haffected : affected.card = (M.toyBoundaryAtoms D A).card := by
    rw [Finset.card_image_of_injective _ (M.toyBoundaryComponent_injective hAD hforest hAconn)]
    exact Fintype.card_coe _
  have hmem (c : M.BondComponent (D \ A)) : c ∈ affected ↔
      M.toyComplementComponentMap D A c = original := by
    simp only [affected, Finset.mem_image, Finset.mem_univ, true_and]
    exact (M.toy_affected_component_iff hAD hAconn aA c).symm
  have huntouched : untouched.card =
      ((Finset.univ : Finset (M.BondComponent D)).erase original).card := by
    apply Finset.card_bij (fun c _ => M.toyComplementComponentMap D A c)
    · intro c hc
      exact Finset.mem_erase.mpr ⟨fun heq =>
        (Finset.mem_sdiff.mp hc).2 ((hmem c).mpr heq), Finset.mem_univ _⟩
    · intro c hc d hd hcd
      apply M.toyComplementComponentMap_injOn_untouched hAD hAconn aA
      · exact fun heq => (Finset.mem_sdiff.mp hc).2 ((hmem c).mpr heq)
      · exact fun heq => (Finset.mem_sdiff.mp hd).2 ((hmem d).mpr heq)
      · exact hcd
    · intro c hc
      have hcne := (Finset.mem_erase.mp hc).1
      obtain ⟨d, hd⟩ := M.toyComplementComponentMap_surjective_untouched hAD hAconn aA c hcne
      exact ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hda =>
        hcne (hd.symm.trans ((hmem d).mp hda))⟩, hd⟩
  have hpartition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ affected)
  have htotal := Finset.card_erase_add_one (Finset.mem_univ original)
  change ((Finset.univ : Finset (M.BondComponent (D \ A))).card : ℤ) -
    (Finset.univ : Finset (M.BondComponent D)).card = _
  change (Finset.univ \ affected).card = _ at huntouched
  omega

end Boltzmann.Molecule.RawIncidence
