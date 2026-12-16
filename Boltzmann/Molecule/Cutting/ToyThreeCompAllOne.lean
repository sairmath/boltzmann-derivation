module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAllSweep
public import Boltzmann.Molecule.Cutting.ToyThreeCompCleanup

/-!
# Definition 11.17(5): every complete one-mark component sweep

The supplied execution may make any legal lowest/highest/partner choices.
Its completed region is an actual original component carrier. The proof
identifies the remaining atoms exactly, so component and degree transport
retain original atom identities. No execution is selected by an existence
theorem and no output property is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An arbitrary completed one-mark sweep removes exactly its selected
component, preserving every outside atom's degree and the retained marked
components. All its nonempty cuts are elementary and none is `{4}`. -/
theorem ToyThreeCompRun.one_component_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S : Finset M.Atom) (c : M.BondComponent S)
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hone : (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card = 1)
    {steps : List (ToyThreeCompState M × Finset M.Atom)} {fin : ToyThreeCompState M}
    (hrun : M.ToyThreeCompRun
      ⟨⟨S, ∅, ∅⟩, M.toyBondComponentAtoms S c, .oneMarkSweep⟩ steps fin)
    (hstage : ∀ entry ∈ steps, entry.1.stage = .oneMarkSweep)
    (hfinStage : fin.stage = .oneMarkSweep)
    (hcomplete : fin.up.remaining ∩ M.toyBondComponentAtoms S c = ∅) :
    fin.up.remaining = S \ M.toyBondComponentAtoms S c ∧
      fin.up.remaining.card < S.card ∧
      fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (M.bondSimpleGraph fin.up.remaining).IsAcyclic ∧
      (∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n = M.degreeIn S n) ∧
      (∀ n ∈ fin.up.remaining,
        M.degreeIn fin.up.remaining n = 3 ∨ M.degreeIn fin.up.remaining n = 4) ∧
      M.toyThreeRetainedAtoms fin.up.remaining = M.toyThreeRetainedAtoms S ∧
      ((∀ d : M.BondComponent S,
        0 < (M.toyBondComponentAtoms S d ∩ M.toyDegreeThreeAtoms S).card) →
        ∀ d : M.BondComponent fin.up.remaining,
          0 < (M.toyBondComponentAtoms fin.up.remaining d ∩
            M.toyDegreeThreeAtoms fin.up.remaining).card) ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 := by
  let A := M.toyBondComponentAtoms S c
  have hAS : A ⊆ S := M.toyBondComponentAtoms_subset S c
  have hAconn := M.toyBondComponentAtoms_preconnected S c
  have hAbottom := M.toyBondComponentAtoms_noBottom S c
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card by omega)
  have hwA : w ∈ A := (Finset.mem_inter.mp hw).1
  have hw3 := ((M.mem_toyDegreeThreeAtoms S w).mp (Finset.mem_inter.mp hw).2).2
  have hA : A.Nonempty := ⟨w, hwA⟩
  have hinv : M.ToyThreeCompSweepInvariant S A
      ⟨⟨S, ∅, ∅⟩, A, .oneMarkSweep⟩ := by
    refine ⟨Or.inr rfl, rfl, Finset.Subset.refl _, by simp, ?_, ?_⟩
    · exact ⟨by simp, Or.inl ⟨rfl, rfl⟩,
        fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
    · refine ⟨?_, ?_⟩
      · intro p hp
        simp at hp
      · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using hnoTop
  obtain ⟨hraw, hfin, hentries⟩ := hrun.sweep_spec M hpath hacyclic hC htop hbottom
    hAS hAconn ⟨w, hwA, hw3⟩ hAbottom hinv
    (fun entry he => Or.inr (hstage entry he)) (Or.inr hfinStage)
  have hcomplement : S \ A ⊆ fin.up.remaining := by
    change S \ M.toyBondComponentAtoms S c ⊆ fin.up.remaining
    rw [← M.toyThreeClosure_component_eq S c]
    exact hraw.threeComp_complement_survives M hpath hacyclic hC h104 hAS hforest
      hA hAconn hdegree hinv.up (by
        intro entry he
        obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
        exact (hentries old hold).focus.trans Finset.inter_subset_right)
      (Finset.Subset.refl _) Finset.sdiff_subset
  have hremaining : fin.up.remaining = S \ A := by
    apply Finset.Subset.antisymm _ hcomplement
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hfin.remaining hn, ?_⟩
    intro hnA
    have hm := Finset.mem_inter.mpr ⟨hn, hnA⟩
    rw [hcomplete] at hm
    exact Finset.notMem_empty n hm
  have hfocus : fin.up.focus = ∅ :=
    Finset.subset_empty.mp (hcomplete ▸ hfin.focus)
  have hstrict : fin.up.remaining.card < S.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hfin.remaining, ?_⟩
    intro heq
    have hsurvive : w ∈ fin.up.remaining := heq.symm ▸ hAS hwA
    rw [hremaining] at hsurvive
    exact (Finset.mem_sdiff.mp hsurvive).2 hwA
  have hsameDegree : ∀ n ∈ fin.up.remaining,
      M.degreeIn fin.up.remaining n = M.degreeIn S n := by
    intro n hn
    rw [hremaining] at hn ⊢
    exact M.toy_degree_after_remove_component hpath hC S c hn
  refine ⟨hremaining, hstrict, hfocus, ?_, ?_, hsameDegree, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hfocus, Finset.empty_sdiff, Finset.sdiff_empty] using hfin.mono.2
  · exact M.toy_bondSimpleGraph_acyclic_of_subset hfin.remaining hforest
  · intro n hn
    rw [hsameDegree n hn]
    exact hdegree n (hfin.remaining hn)
  · rw [hremaining]
    exact M.toy_retained_atoms_remove_one_component hpath hC S c hone
  · intro hpositive
    rw [hremaining]
    exact M.toy_component_positive_after_remove_component hpath hC S c hpositive
  · intro entry he hne
    exact (hraw.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
      htop hbottom h104 hinv.up hinv.mono _ (List.mem_map.mpr ⟨entry, he, rfl⟩)).2.2 hne
  · exact hraw.four_count_zero_below_marked_source M hpath hacyclic hC htop hbottom
      hconn ⟨w, hAS hwA, hw3⟩ hinv.up hinv.mono (Finset.Subset.refl S)

end Boltzmann.Molecule.RawIncidence
