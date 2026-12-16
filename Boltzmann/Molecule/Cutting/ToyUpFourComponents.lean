module

public import Boltzmann.Molecule.Cutting.ToyUpSigma
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers

/-!
# Four outputs of the same UP run on a disconnected molecule

The existing UP trace is counted without replacing it by separate component
runs. At a four output, every surviving atom has degree four. Its original
component is therefore wholly untouched and was originally full. Removing
the actual output atom uses that original component once. A finite budget of
such untouched original component identities decreases along the same trace.

No connectedness, nonempty input, or terminal-state assumption is required.
This counting argument does not prove the separate NoTwoOvSegments premise
used by the elementary-shape and actual-output theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The local structural step in Proposition 11.12(2) does not require
connectedness: a four output occurs only when all surviving degrees are
four. Connectedness is needed only for the older identification with `univ`. -/
theorem toyUpStep_allDegreeFour_of_pieceIsFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hfour : M.PieceIsFour st.remaining A) :
    M.AllDegreeFour st.remaining := by
  obtain ⟨x, hAx, hdegx⟩ := hfour
  have hdeg : M.degreeIn st.remaining x = 4 := by
    rw [← hdegx, M.pieceDegree_eq_degreeIn hpath hreg (by rw [hAx]; simp)]
  cases hstep with
  | @degTwo n _ _ hdeg2 =>
      have hxn : x = n := (Finset.singleton_injective hAx).symm
      subst hxn
      omega
  | chooseDegThree _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ => exact absurd hAx.symm (Finset.singleton_ne_empty x)
  | @cutSingle m hhigh _ =>
      have hxm : x = m := (Finset.singleton_injective hAx).symm
      subst hxm
      obtain ⟨n, hanchor, hfocus⟩ : ∃ n : M.Atom, st.anchor = {n} ∧
          st.focus = M.descendantsIn st.remaining n := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty x)
        · exact h
      by_cases hn : n ∈ st.remaining
      · have hxn : x = n := M.eq_anchor_of_isHighestIn hinv hanchor hn hhigh
        subst hxn
        rcases hinv.anchor_degree x hanchor hn with h3 | hall
        · omega
        · intro a ha
          have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
            hbottom hmono ha
          have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
          have hnot := hall a ha
          omega
      · have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hhigh)
          (fun hEq => hn (by rw [← hEq]; exact hinv.focus_subset hhigh.1))
        omega
  | @cutPair m k _ _ _ hkm _ _ =>
      have hcard : ({m, k} : Finset M.Atom).card = 2 := Finset.card_pair (Ne.symm hkm)
      rw [hAx] at hcard
      simp at hcard

/-- Each surviving atom in an all-degree-four state retains its entire
original bond component. Every atom of that original component had degree
four before any cut, by the pointwise deletion law for that same atom. -/
theorem toy_allDegreeFour_original_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} (hall : M.AllDegreeFour S) {x : M.Atom} (hx : x ∈ S) :
    let component := M.atomBondComponent Finset.univ ⟨x, Finset.mem_univ _⟩
    M.toyBondComponentAtoms Finset.univ component ⊆ S ∧
      ∀ a ∈ M.toyBondComponentAtoms Finset.univ component,
        M.degreeIn Finset.univ a = 4 := by
  let component := M.atomBondComponent Finset.univ ⟨x, Finset.mem_univ _⟩
  have closed : ∀ a ∈ S, ∀ b ∈ (Finset.univ : Finset M.Atom),
      M.BondAdjacent a b → b ∈ S := by
    intro a ha b _ hab
    obtain ⟨r, hratom, hbsegment⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent
      (M.ovAdjacent_of_bondAdjacent hab)
    exact (M.segmentIntact_of_degreeIn_eq_four hpath htop hbottom (hall a ha) hratom)
      hbsegment
  have hsub : M.toyBondComponentAtoms Finset.univ component ⊆ S := by
    intro a ha
    have heq := (M.toy_mem_bondComponentAtoms Finset.univ component
      ⟨a, Finset.mem_univ _⟩).mp ha
    have hsame := (M.bondComponentMk_eq_iff Finset.univ
      ⟨a, Finset.mem_univ _⟩ ⟨x, Finset.mem_univ _⟩).mp heq
    exact (M.toy_sameBondComponent_closed_membership closed hsame).mpr hx
  refine ⟨hsub, ?_⟩
  intro a ha
  have hcurrent := hall a (hsub ha)
  have hdrop := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.subset_univ S) (hsub ha)
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom Finset.univ a
  omega

/-- Along the same UP trace, each four output consumes a different untouched
original full component. The budget uses existing original component
identities and their atom carriers, even for a disconnected initial molecule. -/
theorem toyUpTrace_count_le_full_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {st fin : UpState M} {count : ℕ} (trace : M.UpTrace st fin count)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    count ≤ (Finset.univ.filter (fun component : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ component, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ component ⊆ st.remaining)).card := by
  let budget (S : Finset M.Atom) : Finset (M.BondComponent Finset.univ) :=
    Finset.univ.filter fun component =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ component, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ component ⊆ S
  have monotone {S T : Finset M.Atom} (hTS : T ⊆ S) : budget T ⊆ budget S := by
    intro component hmem
    obtain ⟨_, hfull, hsub⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull, hsub.trans hTS⟩
  change count ≤ (budget st.remaining).card
  induction trace with
  | nil => exact Nat.zero_le _
  | @consOther st st' fin A count step _ _ ih =>
      exact (ih (step.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom step hinv hmono)).trans
          (Finset.card_le_card (monotone step.remaining_subset))
  | @consFour st st' fin A count step hfour _ ih =>
      have hnext := ih (step.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom step hinv hmono)
      have hall := M.toyUpStep_allDegreeFour_of_pieceIsFour hpath hacyclic hreg htop
        hbottom step hinv hmono hfour
      obtain ⟨x, hA, _⟩ := hfour
      have hxA : x ∈ A := hA.symm ▸ Finset.mem_singleton_self x
      have hxS : x ∈ st.remaining := toyUpStep_cut_subset step hinv hxA
      let component := M.atomBondComponent Finset.univ ⟨x, Finset.mem_univ _⟩
      have hxComponent : x ∈ M.toyBondComponentAtoms Finset.univ component :=
        (M.toy_mem_bondComponentAtoms Finset.univ component ⟨x, Finset.mem_univ _⟩).mpr rfl
      have horiginal := M.toy_allDegreeFour_original_component hpath hreg htop hbottom hall hxS
      have hmem : component ∈ budget st.remaining :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, horiginal.2, horiginal.1⟩
      have hnot : component ∉ budget st'.remaining := by
        intro h
        exact step.notMem_remaining_of_mem_cut hxA ((Finset.mem_filter.mp h).2.2 hxComponent)
      have hsub : budget st'.remaining ⊆ (budget st.remaining).erase component := by
        intro c hc
        refine Finset.mem_erase.mpr ⟨?_, monotone step.remaining_subset hc⟩
        intro heq
        exact hnot (heq ▸ hc)
      have hcard := Finset.card_le_card hsub
      have herase := Finset.card_erase_add_one hmem
      omega

/-- The four outputs of this same recorded global UP run are bounded by
the original full components, without connectedness or a terminal state. -/
theorem toyUp_four_count_le_full_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) :
    M.toyUpCount M.PieceIsFour steps ≤
      (Finset.univ.filter (fun component : M.BondComponent Finset.univ =>
        ∀ a ∈ M.toyBondComponentAtoms Finset.univ component,
          M.degreeIn Finset.univ a = 4)).card := by
  have h := M.toyUpTrace_count_le_full_components hpath hacyclic
    (M.isRegular_of_isCMolecule hC) htop hbottom run.upTrace
    M.toyUp_initial_invariant (M.monoProperty_initialUpState hnoTop)
  simpa only [initialUpState, Finset.subset_univ, and_true] using h

/-- In particular the same UP run produces at most one four output per
original bond component. The empty input is included without a separate case. -/
theorem toyUp_four_count_le_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) :
    M.toyUpCount M.PieceIsFour steps ≤ M.bondComponentNumber Finset.univ := by
  have h := M.toyUp_four_count_le_full_components hpath hacyclic hC htop hbottom hnoTop run
  exact h.trans (by simpa only [Finset.card_univ, bondComponentNumber] using
    (Finset.card_le_card (Finset.filter_subset
      (fun component : M.BondComponent Finset.univ =>
        ∀ a ∈ M.toyBondComponentAtoms Finset.univ component,
          M.degreeIn Finset.univ a = 4) Finset.univ)))

end
end Boltzmann.Molecule.RawIncidence
