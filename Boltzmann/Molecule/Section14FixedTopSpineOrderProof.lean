module

public import Boltzmann.Molecule.Section14FixedTopSpineFlat
public import Boltzmann.Molecule.SmallSoleComponentIso
public import Boltzmann.Molecule.ActualEmptyCutCollapse
public import Boltzmann.Molecule.Section14SingleAtomLeafFactoryGeometry

/-!
# One atom per terminal, in the peel order (node B4, F2)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7) (printed p. 74) and the
sided spines of Section 14.3 Point 5 (printed pp. 176--177).

`sidedSpineOrder` proves `Section14FixedTopCutStepLaw.SidedSpineOrderStatement`
by induction on the sided spine:

* the innermost free molecule (at most one atom, no empty edge) has at most one
  complete component, and the canonical restriction of each has exactly one
  atom (`component_atomCount_eq_one`, `leaf_order`);
* each peel `cut (univ.erase site) free (leaf (fixed output))` keeps the free
  terminals with their ranks and appends the components of the single-atom
  fixed output, which own exactly the site (`peel_order`); the free output's
  atoms decode injectively onto `univ.erase site`
  (`terminalOfOriginalAtom_cut_inl`, `terminalOfOriginalAtom_cut_inr`), and
  the free block has as many terminals as atoms (`terminalCount_eq_atomCount`).

Only the actual cut tree, its literal terminal enumeration and its literal
atom partition are used; no fixed-top, step-law or analytic hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineOrderProof

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction
open Section14FixedTopCutStepLaw

noncomputable section

/-! ## Lists -/

/-- The index of an image in the mapped list, for an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : x = a
    · subst h
      rw [beq_self_eq_true, beq_self_eq_true]
    · have h' : f x ≠ f a := fun e => h (hf e)
      rw [beq_eq_false_iff_ne.mpr h', beq_eq_false_iff_ne.mpr h]

/-- A duplicate-free list containing every element has the cardinality as length. -/
theorem length_eq_card_of_nodup_complete {α : Type*} [Fintype α] {l : List α}
    (nodup : l.Nodup) (complete : ∀ a, a ∈ l) : l.length = Fintype.card α := by
  rw [← List.toFinset_card_of_nodup nodup]
  have univ : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (complete a)
  rw [univ, Finset.card_univ]

/-! ## Leaves with at most one atom -/

/-- Every complete component of a molecule without empty edges and with at most
one atom restricts to a molecule with exactly one atom: the component has an
edge, hence an atom (no empty edge), and the restriction's atoms inject into
the original ones. -/
theorem component_atomCount_eq_one (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (component : data.incidence.MoleculeComponent) :
    (componentRestrictionData data wf {component}).incidence.atomCount = 1 := by
  have upper : (componentRestrictionData data wf {component}).incidence.atomCount ≤ 1 := by
    have injective : Function.Injective
        (fun atom : (componentRestrictionData data wf {component}).incidence.Atom =>
          ActualComponentCarrierPartition.atomSigmaEquiv data wf ⟨component, atom⟩) := by
      intro first second same
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        ((ActualComponentCarrierPartition.atomSigmaEquiv data wf).injective same)).2
    have card := Fintype.card_le_of_injective _ injective
    simp only [Identity.card] at card
    omega
  have positive : 0 < (componentRestrictionData data wf {component}).incidence.atomCount := by
    let realization := canonicalComponentRestrictionRealization wf {component}
    have targetNoEmpty (edge : (componentRestrictionData data wf {component}).incidence.Edge) :
        (componentRestrictionData data wf {component}).incidence.edgeForm edge ≠ .emptyEnd := by
      let original := realization.edgeEquiv.symm edge
      have form := realization.edgeForm_map original
      have same : (componentRestrictionData data wf {component}).incidence.edgeForm edge =
          data.incidence.edgeForm original.val := by
        simpa only [original, Equiv.apply_symm_apply] using form
      rw [same]
      exact noEmpty original.val
    by_contra notPositive
    have zero : (componentRestrictionData data wf {component}).incidence.atomCount = 0 := by
      omega
    letI := ActualEmptyCutCollapse.isEmpty_edges_of_zero_atoms_noEmpty _
      realization.targetWellFormed zero targetNoEmpty
    obtain ⟨edge, owner⟩ := Quotient.exists_rep component
    let retained : ComponentRestrictionEdge data {component} :=
      ⟨edge, (data.mem_edgesInMoleculeComponents_iff {component} edge).mpr
        (Finset.mem_singleton.mpr owner)⟩
    exact isEmptyElim (realization.edgeEquiv retained)
  omega

/-- A leaf without empty edges and with at most one atom has at most one
complete component, so every terminal has rank 0. -/
theorem leaf_index_zero (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (terminal : TerminalComponent (CutTree.leaf data wf)) :
    (terminalEquivFin (CutTree.leaf data wf) terminal).val = 0 := by
  letI := SmallSoleComponentIso.subsingleton_components_of_small_noEmpty data wf small noEmpty
  have bound := (terminalEquivFin (CutTree.leaf data wf) terminal).isLt
  have card : terminalCount (CutTree.leaf data wf) ≤ 1 := by
    change Fintype.card data.incidence.MoleculeComponent ≤ 1
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  omega

/-- **F2 at the innermost free molecule.** -/
theorem leaf_order (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    (∀ t : TerminalComponent (CutTree.leaf data wf),
        (terminalData (CutTree.leaf data wf) t).incidence.atomCount = 1) ∧
      (Finset.univ : Finset data.incidence.Atom).toList.Nodup ∧
      (∀ atom, atom ∈ (Finset.univ : Finset data.incidence.Atom).toList) ∧
      ∀ atom : data.incidence.Atom,
        (terminalEquivFin (CutTree.leaf data wf)
            (terminalOfOriginalAtom (CutTree.leaf data wf) atom)).val =
          (Finset.univ : Finset data.incidence.Atom).toList.idxOf atom := by
  refine ⟨fun t => component_atomCount_eq_one data wf small noEmpty t,
    Finset.nodup_toList _, fun atom => Finset.mem_toList.mpr (Finset.mem_univ atom), ?_⟩
  intro atom
  letI : Subsingleton data.incidence.Atom :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using small)
  have univ_eq : (Finset.univ : Finset data.incidence.Atom) = {atom} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun other _ => Subsingleton.elim _ _⟩
  rw [univ_eq, Finset.toList_singleton, List.idxOf_cons_self]
  exact leaf_index_zero data wf small noEmpty _

/-! ## Ownership through a cut -/

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- A decoded free-output atom is owned by the free terminal owning it in the
free subtree. -/
theorem terminalOfOriginalAtom_cut_inl
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
        (generalCutOutputAtomEquiv data wf selection true atom).val =
      Sum.inl (terminalOfOriginalAtom free atom) := by
  have key := terminalOfOriginalAtom_sigma (.cut selection free fixed)
    (Sum.inl ((terminalAtomSigmaEquiv free).symm atom).1) ((terminalAtomSigmaEquiv free).symm atom).2
  rw [terminalAtomSigmaEquiv_inl] at key
  simp only [Sigma.eta, Equiv.apply_symm_apply] at key
  exact key

/-- A decoded fixed-output atom is owned by the fixed terminal owning it in the
fixed subtree. -/
theorem terminalOfOriginalAtom_cut_inr
    (atom : (generalCutOutputData data wf selection false).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
        (generalCutOutputAtomEquiv data wf selection false atom).val =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
  have key := terminalOfOriginalAtom_sigma (.cut selection free fixed)
    (Sum.inr ((terminalAtomSigmaEquiv fixed).symm atom).1) ((terminalAtomSigmaEquiv fixed).symm atom).2
  rw [terminalAtomSigmaEquiv_inr] at key
  simp only [Sigma.eta, Equiv.apply_symm_apply] at key
  exact key

end Cut

/-- A tree whose terminals all have one atom has as many terminals as atoms
(through the literal atom partition). -/
theorem terminalCount_eq_atomCount {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (one : ∀ t : TerminalComponent tree, (terminalData tree t).incidence.atomCount = 1) :
    terminalCount tree = data.incidence.atomCount := by
  have sigma := Fintype.card_congr (terminalAtomSigmaEquiv tree)
  rw [Fintype.card_sigma] at sigma
  simp only [Identity.card, one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at sigma
  rw [← card_terminalComponent]
  exact sigma

/-! ## One peel -/

section Peel

variable {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)

/-- Free-output atoms decode to atoms other than the site. -/
theorem free_decode_ne
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val ≠ site :=
  Finset.ne_of_mem_erase
    (of_decide_eq_true (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property)

theorem free_decode_injective :
    Function.Injective
      (fun atom : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) :=
  fun _ _ same => (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true).injective
    (Subtype.ext same)

/-- Every atom other than the site is a decoded free-output atom. -/
theorem exists_free_decode (atom : data.incidence.Atom) (different : atom ≠ site) :
    ∃ preimage : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom,
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true preimage).val = atom :=
  ⟨(generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true).symm
      ⟨atom, by simp [different]⟩, by rw [Equiv.apply_symm_apply]⟩

/-- Every fixed-output atom decodes to the site. -/
theorem fixed_decode_eq
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false atom).val = site := by
  have notMem := decide_eq_false_iff_not.mp
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false atom).property
  by_contra different
  exact notMem (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)

/-- The site is a decoded fixed-output atom. -/
theorem exists_fixed_decode :
    ∃ preimage : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom,
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false preimage).val = site :=
  ⟨(generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false).symm
      ⟨site, by simp⟩, by rw [Equiv.apply_symm_apply]⟩

/-- The fixed output of a peel has at most one atom. -/
theorem fixed_atomCount_le_one :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.atomCount ≤ 1 := by
  have sub : Subsingleton
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom :=
    ⟨fun first second =>
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false).injective
        (Subtype.ext ((fixed_decode_eq site first).trans (fixed_decode_eq site second).symm))⟩
  have card := Fintype.card_le_one_iff_subsingleton.mpr sub
  simpa only [Identity.card] using card

/-- **One peel.** F2 for the free subtree, with any duplicate-free complete atom
list ranking its terminals, gives F2 for the peeled tree with that list decoded
and the site appended. -/
theorem peel_order
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (atoms : List (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (one : ∀ t : TerminalComponent free, (terminalData free t).incidence.atomCount = 1)
    (nodup : atoms.Nodup) (complete : ∀ atom, atom ∈ atoms)
    (index : ∀ atom,
      (terminalEquivFin free (terminalOfOriginalAtom free atom)).val = atoms.idxOf atom) :
    (∀ t : TerminalComponent (CutTree.cut (data := data) (wellFormed := wf)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))),
        (terminalData (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
            t).incidence.atomCount = 1) ∧
      (atoms.map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++
          [site]).Nodup ∧
      (∀ atom, atom ∈ atoms.map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site]) ∧
      ∀ atom : data.incidence.Atom,
        (terminalEquivFin (CutTree.cut (data := data) (wellFormed := wf)
            (Finset.univ.erase site) free
            (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
          (terminalOfOriginalAtom (CutTree.cut (data := data) (wellFormed := wf)
            (Finset.univ.erase site) free
            (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
              atom)).val =
        (atoms.map (fun atom =>
          (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++
            [site]).idxOf atom := by
  have fixedSmall := fixed_atomCount_le_one (wf := wf) site
  have fixedNoEmpty :=
    Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf (Finset.univ.erase site)
  have siteNotMem : site ∉ atoms.map (fun atom =>
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) := by
    intro member
    obtain ⟨atom, _, same⟩ := List.mem_map.mp member
    exact free_decode_ne site atom same
  have count : terminalCount free = atoms.length := by
    rw [terminalCount_eq_atomCount free one, length_eq_card_of_nodup_complete nodup complete,
      Identity.card]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | inl t => exact one t
    | inr c => exact component_atomCount_eq_one _ _ fixedSmall fixedNoEmpty c
  · refine List.nodup_append.mpr
      ⟨nodup.map (free_decode_injective site), List.nodup_singleton site, ?_⟩
    intro first firstMember second secondMember same
    rw [List.mem_singleton.mp secondMember] at same
    exact siteNotMem (same ▸ firstMember)
  · intro atom
    by_cases different : atom = site
    · rw [different]
      exact List.mem_append_right _ (List.mem_singleton_self site)
    · obtain ⟨preimage, rfl⟩ := exists_free_decode (wf := wf) site atom different
      exact List.mem_append_left _ (List.mem_map.mpr ⟨preimage, complete preimage, rfl⟩)
  · intro atom
    by_cases different : atom = site
    · rw [different]
      obtain ⟨preimage, decoded⟩ := exists_fixed_decode (wf := wf) site
      have owner := terminalOfOriginalAtom_cut_inr (Finset.univ.erase site) free
        (CutTree.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
        preimage
      rw [decoded] at owner
      rw [owner, terminalEquivFin_inr, Fin.val_natAdd,
        leaf_index_zero _ _ fixedSmall fixedNoEmpty, List.idxOf_append, ite_eq_right siteNotMem,
        List.idxOf_cons_self, List.length_map, count, Nat.add_zero, Nat.zero_add]
    · obtain ⟨preimage, rfl⟩ := exists_free_decode (wf := wf) site atom different
      rw [terminalOfOriginalAtom_cut_inl, terminalEquivFin_inl, Fin.val_castAdd, index preimage,
        List.idxOf_append, ite_eq_left (List.mem_map.mpr ⟨preimage, complete preimage, rfl⟩)]
      exact (idxOf_map_of_injective (free_decode_injective site) atoms preimage).symm

end Peel

/-! ## F2 -/

/-- **F2 holds** (`SidedSpineOrderStatement`): for a sided spine of a molecule
without empty edges whose innermost free molecule has at most one atom, every
terminal has exactly one atom, the peel order lists every original atom once,
and the rank of the terminal owning an atom is that atom's position in the peel
order. -/
theorem sidedSpineOrder : SidedSpineOrderStatement := by
  intro data wf tree spine
  induction spine with
  | leaf data wf =>
      intro noEmpty small
      exact leaf_order data wf small noEmpty
  | @peelTop data wf site childless free next ih =>
      intro noEmpty small
      obtain ⟨one, nodup, complete, index⟩ := ih
        (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty _ true) small
      exact peel_order site free (sidedSpineAtoms next) one nodup complete index
  | @peelBottom data wf site parentless noFixed free next ih =>
      intro noEmpty small
      obtain ⟨one, nodup, complete, index⟩ := ih
        (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty _ true) small
      exact peel_order site free (sidedSpineAtoms next) one nodup complete index
  | @peelO data wf site oSite free next ih =>
      intro noEmpty small
      obtain ⟨one, nodup, complete, index⟩ := ih
        (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty _ true) small
      exact peel_order site free (sidedSpineAtoms next) one nodup complete index

end

end Boltzmann.Molecule.Section14FixedTopSpineOrderProof
