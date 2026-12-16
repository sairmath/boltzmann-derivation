module

public import Boltzmann.Molecule.Cutting.Prop1218MainudComplete

/-!
# Geometric consequences of the literal MAINUD local traces

Lower repair traces cut only their initial lower carrier. Their actual
remaining state preserves every atom outside that carrier. Hence a local
MAINUD cycle removes exactly its selected upper atom and no other upper
atom. These facts let the fixed-focus MONO argument apply directly to all
recorded cycles when classifying the complete execution's 33 pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem protected_after_lower_cut {S L B : Finset M.Atom} (inside : B ⊆ L) :
    S \ L ⊆ (S \ B) \ (L \ B) := by
  intro a member
  obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp member
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨alive, fun cut => outside (inside cut)⟩,
    fun lower => outside (Finset.mem_sdiff.mp lower).1⟩

private theorem lower_step_geometry {S L T K : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (step : M.proposition1218LowerLayerRepairStep S L steps T K) :
    T ⊆ S ∧ K ⊆ L ∧ (∀ sa ∈ steps, sa.2 ⊆ L) ∧ S \ L ⊆ T \ K := by
  cases step with
  | @pair a b segment marked witness minimal =>
      have pair : ({a, b} : Finset M.Atom) ⊆ L :=
        Finset.insert_subset_iff.mpr ⟨marked.1, Finset.singleton_subset_iff.mpr marked.2.1⟩
      refine ⟨Finset.sdiff_subset, Finset.sdiff_subset, ?_, protected_after_lower_cut pair⟩
      intro sa member
      obtain rfl := List.mem_singleton.mp member
      exact pair
  | @triple a b c noPair ha hb hc distinct first last aThree bFour cThree =>
      have triple : ({a, b, c} : Finset M.Atom) ⊆ L :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
          ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩
      refine ⟨Finset.sdiff_subset, Finset.sdiff_subset, ?_, protected_after_lower_cut triple⟩
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact Finset.singleton_subset_iff.mpr ha
      · obtain rfl := List.mem_singleton.mp member
        exact Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩

/-- The literal finite lower repair cuts only lower atoms and leaves all
other atoms untouched. This concerns every recorded source step, not an
assumed endpoint of a previously selected Run. -/
theorem p1218_lowerLayer_repairTrace_geometry
    {hbond : M.BondOrientationWellFormed} {S L T K : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218LowerLayerRepairTrace hbond S L steps T K) :
    T ⊆ S ∧ K ⊆ L ∧ (∀ sa ∈ steps, sa.2 ⊆ L) ∧ S \ L ⊆ T := by
  induction trace with
  | nil proper =>
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, by simp, Finset.sdiff_subset⟩
  | cons step tail ih =>
      obtain ⟨state, lower, cuts, retained⟩ := lower_step_geometry step
      refine ⟨ih.1.trans state, ih.2.1.trans lower, ?_, retained.trans ih.2.2.2⟩
      intro sa member
      exact (List.mem_append.mp member).elim (cuts sa)
        (fun last => (ih.2.2.1 sa last).trans lower)

private theorem upper_endpoint {U : M.proposition1217UD} {p : M.Atom}
    {B L T : Finset M.Atom} (lower : L ⊆ U.lower)
    (selected : U.upper ∩ B = {p}) (subset : T ⊆ U.state \ B)
    (retained : (U.state \ B) \ L ⊆ T) : U.upper ∩ T = U.upper \ {p} := by
  ext a
  constructor
  · intro member
    obtain ⟨upper, alive⟩ := Finset.mem_inter.mp member
    refine Finset.mem_sdiff.mpr ⟨upper, ?_⟩
    intro cut
    rw [← selected] at cut
    exact (Finset.mem_sdiff.mp (subset alive)).2 (Finset.mem_inter.mp cut).2
  · intro member
    obtain ⟨upper, notSelected⟩ := Finset.mem_sdiff.mp member
    have notCut : a ∉ B := fun cut => notSelected
      (selected ▸ Finset.mem_inter.mpr ⟨upper, cut⟩)
    have outside : a ∉ L := fun member => Finset.disjoint_left.mp U.disjoint_parts upper (lower member)
    exact Finset.mem_inter.mpr ⟨upper, retained (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U upper, notCut⟩, outside⟩)⟩

/-- Any literal local MAINUD cycle deletes precisely its selected upper
atom. All its remaining deletions are original lower atoms, including the
refined degree-four pair branch and all priority-respecting repairs. -/
theorem p1218_mainud_localTrace_geometry
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD} {p : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)} {T : Finset M.Atom}
    (trace : M.proposition1218MainudLocalCycle hbond U p steps T) :
    T ⊆ U.state ∧ U.upper ∩ T = U.upper \ {p} ∧ U.state \ T ⊆ insert p U.lower := by
  have endpoint : T ⊆ U.state ∧ U.upper ∩ T = U.upper \ {p} := by
    cases trace with
    | two member degree noMarked =>
        refine ⟨Finset.sdiff_subset, ?_⟩
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩,
          fun h => ⟨h.1, proposition1217_upper_subset_state U h.1, h.2⟩⟩
    | repair cycle =>
        cases cycle with
        | single member proper degree noMarked tail =>
            obtain ⟨subset, _, _, retained⟩ := p1218_lowerLayer_repairTrace_geometry tail
            refine ⟨subset.trans Finset.sdiff_subset,
              upper_endpoint (Finset.Subset.refl U.lower) ?_ subset retained⟩
            exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr member)
        | @pair q rest T member proper degree lower three near tail =>
            obtain ⟨subset, _, _, retained⟩ := p1218_lowerLayer_repairTrace_geometry tail
            refine ⟨subset.trans Finset.sdiff_subset,
              upper_endpoint Finset.sdiff_subset ?_ subset retained⟩
            ext a
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨upper, equal | equal⟩
              · exact equal
              · exact False.elim (Finset.disjoint_left.mp U.disjoint_parts upper (equal ▸ lower))
            · intro equal
              exact ⟨equal ▸ member, Or.inl equal⟩
  refine ⟨endpoint.1, endpoint.2, ?_⟩
  intro a member
  obtain ⟨alive, gone⟩ := Finset.mem_sdiff.mp member
  have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ alive
  rcases Finset.mem_union.mp parts with upper | lower
  · by_cases equal : a = p
    · exact Finset.mem_insert.mpr (Or.inl equal)
    · have survives : a ∈ U.upper ∩ T := by
        rw [endpoint.2]
        exact Finset.mem_sdiff.mpr ⟨upper, by simpa using equal⟩
      exact False.elim (gone (Finset.mem_inter.mp survives).2)
  · exact Finset.mem_insert_of_mem lower

end Boltzmann.Molecule.RawIncidence
