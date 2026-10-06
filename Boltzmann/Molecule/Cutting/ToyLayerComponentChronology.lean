module

public import Boltzmann.Molecule.Cutting.ToyRunChronology
public import Boltzmann.Molecule.Cutting.ToyLayerComponentCarriers
public import Boltzmann.Molecule.Cutting.ToyDown

/-!
# Original chronological survivor states of component DOWN

Actual native run records project to the existing chronological refinement
list on the original atom identities. Earlier atoms E outside the original
component remain deleted. Only remaining states and cuts are compared;
local focus and anchor records are not identified with ambient ones.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem lifted_sdiff {N M : RawIncidence} (C E : Finset M.Atom)
    (f : N.Atom → M.Atom) (hf : Function.Injective f) (hC : ∀ n, f n ∈ C)
    (R T : Finset N.Atom) :
    (Finset.univ \ (E ∪ C)) ∪ (R \ T).image f =
      ((Finset.univ \ (E ∪ C)) ∪ R.image f) \ T.image f := by
  classical
  rw [Finset.image_sdiff R T hf]
  ext a
  have hTC : a ∈ T.image f → a ∈ C := by
    rintro h
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
    exact hC n
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

private theorem lifted_entries {N M : RawIncidence} (C E : Finset M.Atom)
    (f : N.Atom → M.Atom) (hf : Function.Injective f) (hC : ∀ n, f n ∈ C)
    (pieces : List (Finset N.Atom)) (st : N.UpState) (original : M.UpState)
    (hstate : original.remaining = (Finset.univ \ (E ∪ C)) ∪ st.remaining.image f) :
    (RawIncidence.toyRefinementEntries st pieces).map
        (fun entry => ((Finset.univ \ (E ∪ C)) ∪ entry.1.remaining.image f,
          entry.2.image f)) =
      (RawIncidence.toyRefinementEntries original (pieces.map fun T => T.image f)).map
        (fun entry => (entry.1.remaining, entry.2)) := by
  classical
  induction pieces generalizing st original with
  | nil => rfl
  | cons T rest ih =>
      simp only [RawIncidence.toyRefinementEntries, List.map_cons]
      congr 1
      · exact congrArg (fun R => (R, T.image f)) hstate.symm
      · apply ih
        change original.remaining \ T.image f =
          (Finset.univ \ (E ∪ C)) ∪ (st.remaining \ T).image f
        rw [hstate, lifted_sdiff C E f hf hC]

private theorem lifted_fold {N M : RawIncidence} (C E : Finset M.Atom)
    (f : N.Atom → M.Atom) (hf : Function.Injective f) (hC : ∀ n, f n ∈ C)
    (pieces : List (Finset N.Atom)) (R : Finset N.Atom) :
    (Finset.univ \ (E ∪ C)) ∪
        (pieces.foldl (fun S T => S \ T) R).image f =
      (pieces.map fun T => T.image f).foldl (fun S T => S \ T)
        ((Finset.univ \ (E ∪ C)) ∪ R.image f) := by
  classical
  induction pieces generalizing R with
  | nil => rfl
  | cons T rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, lifted_sdiff C E f hf hC]

/-- The original survivor/cut projection of every actual component DOWN
record equals the existing refinement chronology starting after E was
removed. A complete run leaves exactly the original complement of E and C.
No elementary-shape, no-adjacency, full or NoTwo premise is needed for this
identity of actual ordered atom sets. -/
theorem toy_layerComponent_down_original_chronology (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    ∀ (E : Finset M.Atom), Disjoint E C →
      ∀ (steps : List (G.toyReverse.UpState × Finset G.Atom))
        (fin : G.toyReverse.UpState),
        G.ToyDownRun G.toyReverse.initialUpState steps fin →
        (steps.map (fun entry =>
          (Finset.univ \ (E ∪ (C \ entry.1.remaining.image fun n => (Eatom n).1)),
            entry.2.image fun n => (Eatom n).1)) =
          (RawIncidence.toyRefinementEntries
            (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState)
            (steps.map fun entry => entry.2.image fun n => (Eatom n).1)).map
              (fun entry => (entry.1.remaining, entry.2))) ∧
        (fin.remaining = ∅ →
          (steps.map fun entry => entry.2.image fun n => (Eatom n).1).foldl
            (fun S T => S \ T) (Finset.univ \ E) = Finset.univ \ (E ∪ C)) := by
  classical
  intro M C F A G Eatom E hEC steps fin hrun
  let f := fun n : G.Atom => (Eatom n).1
  have hf : Function.Injective f := fun _ _ h => Eatom.injective (Subtype.ext h)
  have hfc : ∀ n, f n ∈ C := fun n => (Eatom n).2
  have image_univ : (Finset.univ : Finset G.Atom).image f = C := by
    ext a
    constructor
    · rintro h
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
      exact hfc n
    · intro ha
      exact Finset.mem_image.mpr ⟨Eatom.symm ⟨a, ha⟩, Finset.mem_univ _,
        congrArg Subtype.val (Eatom.apply_symm_apply _)⟩
  have lift_eq (R : Finset G.Atom) :
      (Finset.univ \ (E ∪ C)) ∪ R.image f =
        Finset.univ \ (E ∪ (C \ R.image f)) := by
    ext a
    have hRC : a ∈ R.image f → a ∈ C := by
      intro h
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
      exact hfc n
    have hnot : a ∈ C → a ∉ E := fun hC hE => Finset.disjoint_left.mp hEC hE hC
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have initial : (Finset.univ \ E : Finset M.Atom) =
      (Finset.univ \ (E ∪ C)) ∪ (Finset.univ : Finset G.Atom).image f := by
    rw [lift_eq, image_univ, Finset.sdiff_self, Finset.union_empty]
  constructor
  · have hproject := hrun.toy_refinement_remaining_cut_projection
    have hmap := congrArg (List.map (fun entry : Finset G.Atom × Finset G.Atom =>
      ((Finset.univ \ (E ∪ C)) ∪ entry.1.image f, entry.2.image f))) hproject
    simp only [List.map_map, Function.comp_def] at hmap
    have hentries := lifted_entries (N := G.toyReverse) C E f hf hfc
      (steps.map Prod.snd) G.toyReverse.initialUpState
      (⟨Finset.univ \ E, ∅, ∅⟩ : M.UpState) initial
    have hboth := hmap.trans hentries
    simpa only [lift_eq, List.map_map, Function.comp_def] using hboth
  · intro hfin
    have hfold := lifted_fold (N := G.toyReverse) C E f hf hfc
      (steps.map Prod.snd) (Finset.univ : Finset G.Atom)
    have hactual := hrun.toy_fold_cuts_remaining
    change (steps.map Prod.snd).foldl (fun S T => S \ T) Finset.univ = fin.remaining at hactual
    rw [hactual, hfin, Finset.image_empty,
      Finset.union_empty, ← initial] at hfold
    simpa only [List.map_map, Function.comp_def] using hfold.symm

end Boltzmann.Molecule.MoleculeData
