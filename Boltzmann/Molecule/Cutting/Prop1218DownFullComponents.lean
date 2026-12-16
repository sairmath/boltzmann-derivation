module

public import Boltzmann.Molecule.Cutting.Prop122Down
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# Full-component budget along the same native DOWN trace

The local Four-step argument is the existing general C/O DOWN argument.
At such a step, the output atom lies in an untouched original full bond
component. Removing that atom consumes the component's identity, so the
finite budget decreases along the same trace, including disconnected inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Every Four of this same native DOWN trace is charged to a different
whole original full component present in its initial remaining set. -/
theorem p1218_downTrace_count_le_full_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {st fin : DownState M} {count : ℕ} (trace : M.DownTrace st fin count)
    (invariant : M.DownInvariant st) (mono : M.MonoDownProperty st) :
    count ≤ (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ st.remaining)).card := by
  classical
  let budget (S : Finset M.Atom) : Finset (M.BondComponent Finset.univ) :=
    Finset.univ.filter fun c =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ c ⊆ S
  have monotone {S T : Finset M.Atom} (inside : T ⊆ S) : budget T ⊆ budget S := by
    intro c member
    obtain ⟨_, full, contained⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, full, contained.trans inside⟩
  change count ≤ (budget st.remaining).card
  induction trace with
  | nil => exact Nat.zero_le _
  | @consOther st next fin B count step _ _ ih =>
      exact (ih (step.downInvariant invariant)
        (M.monoDownProperty_step hpath hacyclic regular htop hbottom step invariant mono)).trans
          (Finset.card_le_card (monotone (downStep_remaining_subset step)))
  | @consFour st next fin B count step four _ ih =>
      have later := ih (step.downInvariant invariant)
        (M.monoDownProperty_step hpath hacyclic regular htop hbottom step invariant mono)
      have allFour := M.downStep_allDegreeFour_of_pieceIsFour hpath hacyclic regular
        htop hbottom step invariant mono four
      obtain ⟨a, singleton, _⟩ := four
      have inCut : a ∈ B := singleton.symm ▸ Finset.mem_singleton_self a
      have present : a ∈ st.remaining := M.downMem_remaining_of_mem_cut step invariant inCut
      let c := M.atomBondComponent Finset.univ ⟨a, Finset.mem_univ _⟩
      have inComponent : a ∈ M.toyBondComponentAtoms Finset.univ c :=
        (M.toy_mem_bondComponentAtoms Finset.univ c ⟨a, Finset.mem_univ _⟩).mpr rfl
      have original := M.toy_allDegreeFour_original_component hpath regular htop hbottom allFour present
      have current : c ∈ budget st.remaining :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, original.2, original.1⟩
      have used : c ∉ budget next.remaining := by
        intro member
        exact downStep_notMem_remaining_of_mem_cut step inCut
          ((Finset.mem_filter.mp member).2.2 inComponent)
      have subset : budget next.remaining ⊆ (budget st.remaining).erase c := by
        intro d member
        refine Finset.mem_erase.mpr ⟨?_, monotone (downStep_remaining_subset step) member⟩
        intro equal
        exact used (equal ▸ member)
      have bound := Finset.card_le_card subset
      have decrease := Finset.card_erase_add_one current
      omega

end Boltzmann.Molecule.RawIncidence
