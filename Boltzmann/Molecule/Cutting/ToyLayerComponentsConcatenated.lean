module

public import Boltzmann.Molecule.Cutting.ToyRefinementAppend
public import Boltzmann.Molecule.Cutting.ToySelectedComponentUnion
public import Boltzmann.Molecule.Cutting.ToyLayerComponentOrderedWitnesses
public import Boltzmann.Molecule.Cutting.ToyLayerComponentOrderedOutputs

/-!
# Original ordered outputs of a list of actual component DOWN executions

The supplied list contains distinct original layer components in its given
order. Each original component has an actual complete native DOWN run.
Their original cut images are concatenated in that list order and recorded
by the existing refinement recorder, carrying forward the actual survivors.
Earlier completed components remain deleted, and the prior-deletion form
identities preserve all current fixed ends.

The actual dependent native run family is retained in the conclusion. The
ambient record is not asserted to be a legal whole-molecule DOWN run, nor
are its focus and anchor identified with those of the different native runs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem selected_disjoint_component (M : RawIncidence)
    (D : Finset M.Atom) (component : M.BondComponent D)
    (J : Finset (M.BondComponent D)) (hnot : component ∉ J) :
    Disjoint (M.toySelectedComponentAtoms D J) (M.toyBondComponentAtoms D component) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a haJ haC
  have haD := M.toyBondComponentAtoms_subset D component haC
  have hclass := (M.toy_mem_bondComponentAtoms D component ⟨a, haD⟩).mp haC
  have hselected := (M.mem_toySelectedComponentAtoms D J ⟨a, haD⟩).mp haJ
  exact hnot (hclass ▸ hselected)

/-- Any supplied order of distinct original layer components admits actual
complete component DOWN runs whose projected cuts, concatenated in exactly
that order, have elementary nonempty outputs, one Four per listed component,
and one cut occurrence for each original selected atom. The cut fold gives
the exact original final survivors. All local execution and shape facts are
derived from the original source hypotheses; none is a target certificate
premise, and no ambient global DOWN legality is claimed. -/
theorem toy_layerComponents_ordered_exists (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds)
    (order : List (data.LayerComponent layer)) (hnodup : order.Nodup) :
    let M := data.incidence
    let D := data.layers.atomsAt layer
    let C := fun c : data.LayerComponent layer => M.toyBondComponentAtoms D c
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := fun c : data.LayerComponent layer => Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C c
    let G := fun c : data.LayerComponent layer => F.toyFreePiece (A c)
    let Eatom := fun c : data.LayerComponent layer =>
      data.toy_layerComponent_freeAtomEquiv hdata layer c
    ∃ (steps : ∀ c : data.LayerComponent layer,
        List ((G c).toyReverse.UpState × Finset (G c).Atom))
      (fin : ∀ c : data.LayerComponent layer, (G c).toyReverse.UpState),
      (∀ c, (G c).ToyDownRun (G c).toyReverse.initialUpState (steps c) (fin c) ∧
        (fin c).remaining = ∅ ∧
        (∀ entry ∈ steps c, entry.2.Nonempty →
          (G c).PieceIsElementary entry.1.remaining entry.2) ∧
        (G c).toyReverse.toyUpCount (G c).PieceIsFour (steps c) = 1) ∧
      let cuts := order.flatMap fun c =>
        (steps c).map fun entry => entry.2.image fun n => (Eatom c n).1
      let ordered := RawIncidence.toyRefinementEntries M.initialUpState cuts
      (∀ entry ∈ ordered, entry.2.Nonempty →
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour ordered = order.length ∧
      (∀ atom : M.Atom, M.toyUpCount (fun _ cut => atom ∈ cut) ordered =
        if atom ∈ M.toySelectedComponentAtoms D order.toFinset then 1 else 0) ∧
      cuts.foldl (fun S T => S \ T) Finset.univ =
        Finset.univ \ M.toySelectedComponentAtoms D order.toFinset := by
  classical
  intro M D C F A G Eatom
  have hex (c : data.LayerComponent layer) :
      ∃ (steps : List ((G c).toyReverse.UpState × Finset (G c).Atom))
        (fin : (G c).toyReverse.UpState),
        (G c).ToyDownRun (G c).toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ ∧
        (∀ entry ∈ steps, entry.2.Nonempty →
          (G c).PieceIsElementary entry.1.remaining entry.2) ∧
        (G c).toyReverse.toyUpCount (G c).PieceIsFour steps = 1 :=
    data.toy_layerComponent_down_exists hdata hC hfull h104 layer c
  choose steps fin hrun hfin helementary hfour using hex
  let cuts := fun c : data.LayerComponent layer =>
    (steps c).map fun entry => entry.2.image fun n => (Eatom c n).1
  let selected := M.toySelectedComponentAtoms D
  let record := fun (J : Finset (data.LayerComponent layer))
      (cs : List (data.LayerComponent layer)) =>
    RawIncidence.toyRefinementEntries
      (⟨Finset.univ \ selected J, ∅, ∅⟩ : M.UpState) (cs.flatMap cuts)
  have hspec : ∀ (cs : List (data.LayerComponent layer)), cs.Nodup →
      ∀ (J : Finset (data.LayerComponent layer)), (∀ c ∈ cs, c ∉ J) →
        (∀ entry ∈ record J cs, entry.2.Nonempty →
          M.PieceIsElementary entry.1.remaining entry.2) ∧
        M.toyUpCount M.PieceIsFour (record J cs) = cs.length ∧
        (∀ atom : M.Atom, M.toyUpCount (fun _ cut => atom ∈ cut) (record J cs) =
          if atom ∈ selected cs.toFinset then 1 else 0) ∧
        (cs.flatMap cuts).foldl (fun S T => S \ T) (Finset.univ \ selected J) =
          Finset.univ \ selected (J ∪ cs.toFinset) := by
    intro cs
    induction cs with
    | nil =>
        intro _ J _
        refine ⟨?_, rfl, ?_, ?_⟩
        · simp only [record, List.flatMap_nil, RawIncidence.toyRefinementEntries,
            List.not_mem_nil, false_implies, implies_true]
        · intro atom
          simp only [record, List.flatMap_nil, RawIncidence.toyRefinementEntries,
            RawIncidence.toyUpCount, List.filter_nil, List.length_nil,
            List.toFinset_nil, selected, M.toySelectedComponentAtoms_empty,
            Finset.notMem_empty, ite_false]
        · simp only [List.flatMap_nil, List.foldl_nil, List.toFinset_nil,
            Finset.union_empty]
    | cons c rest ih =>
        intro hn J hsep
        obtain ⟨hcrest, hnrest⟩ := List.nodup_cons.mp hn
        have hcJ : c ∉ J := hsep c (List.mem_cons_self ..)
        have hsep' : ∀ x ∈ rest, x ∉ insert c J := by
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with hxc | hxJ
          · exact hcrest (hxc ▸ hx)
          · exact hsep x (List.mem_cons_of_mem _ hx) hxJ
        obtain ⟨htailElem, htailFour, htailAtom, htailFold⟩ :=
          ih hnrest (insert c J) hsep'
        let E := selected J
        let head := RawIncidence.toyRefinementEntries
          (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState) (cuts c)
        have hE : E ⊆ M.toySelectedComponentAtoms D J := Finset.Subset.refl _
        have hEC : Disjoint E (C c) := selected_disjoint_component M D c J hcJ
        have hheadElem : ∀ entry ∈ head, entry.2.Nonempty →
            M.PieceIsElementary entry.1.remaining entry.2 :=
          data.toy_layerComponent_down_ordered_elementary hdata hC layer c J hcJ E hE
            (steps c) (fin c) (hrun c) (helementary c)
        have hheadFour : M.toyUpCount M.PieceIsFour head = 1 :=
          (data.toy_layerComponent_down_ordered_counts hdata hC layer c J hcJ E hE
            (steps c) (fin c) (hrun c)).1.trans (hfour c)
        have hheadAtom : ∀ atom : M.Atom,
            M.toyUpCount (fun _ cut => atom ∈ cut) head =
              if atom ∈ C c then 1 else 0 :=
          data.toy_layerComponent_down_ordered_atom_count hdata layer c J hcJ E hE
            (steps c) (fin c) (hrun c) (hfin c)
        have hheadFold : (cuts c).foldl (fun S T => S \ T) (Finset.univ \ E) =
            Finset.univ \ (E ∪ C c) :=
          (data.toy_layerComponent_down_original_chronology hdata layer c E hEC
            (steps c) (fin c) (hrun c)).2 (hfin c)
        have hinsert : selected (insert c J) = E ∪ C c :=
          (M.toySelectedComponentAtoms_insert D c J).trans (Finset.union_comm _ _)
        have hentries : record J (c :: rest) = head ++ record (insert c J) rest := by
          change RawIncidence.toyRefinementEntries
            (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState)
            ((c :: rest).flatMap cuts) = _
          rw [List.flatMap_cons, RawIncidence.toyRefinementEntries_append,
            hheadFold, ← hinsert]
        have hjoin : insert c J ∪ rest.toFinset = J ∪ (c :: rest).toFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
            List.mem_cons]
          tauto
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro entry he hne
          rw [hentries] at he
          rcases List.mem_append.mp he with he | he
          · exact hheadElem entry he hne
          · exact htailElem entry he hne
        · rw [hentries, M.toyUpCount_append, hheadFour, htailFour]
          simp only [List.length_cons, Nat.add_comm]
        · intro atom
          rw [hentries, M.toyUpCount_append, hheadAtom atom, htailAtom atom]
          have hunion : selected (c :: rest).toFinset = C c ∪ selected rest.toFinset := by
            simpa only [List.toFinset_cons] using
              M.toySelectedComponentAtoms_insert D c rest.toFinset
          rw [hunion]
          have hdisjoint : Disjoint (selected rest.toFinset) (C c) :=
            selected_disjoint_component M D c rest.toFinset
              (fun hc => hcrest (List.mem_toFinset.mp hc))
          by_cases hc : atom ∈ C c <;> by_cases hr : atom ∈ selected rest.toFinset
          · exact (Finset.disjoint_left.mp hdisjoint hr hc).elim
          · simp only [hc, hr, ite_true, ite_false, Finset.mem_union, true_or, Nat.add_zero]
          · simp only [hc, hr, ite_true, ite_false, Finset.mem_union, false_or, Nat.zero_add]
          · simp only [hc, hr, ite_false, Finset.mem_union, false_or, Nat.zero_add]
        · change ((c :: rest).flatMap cuts).foldl (fun S T => S \ T)
              (Finset.univ \ E) = _
          rw [List.flatMap_cons, List.foldl_append, hheadFold, ← hinsert]
          exact hjoin ▸ htailFold
  refine ⟨steps, fin, fun c => ⟨hrun c, hfin c, helementary c, hfour c⟩, ?_⟩
  have hfinal := hspec order hnodup ∅ (fun c _ => Finset.notMem_empty c)
  simpa only [record, selected, M.toySelectedComponentAtoms_empty, Finset.sdiff_empty,
    Finset.empty_union, RawIncidence.initialUpState] using hfinal

end Boltzmann.Molecule.MoleculeData
