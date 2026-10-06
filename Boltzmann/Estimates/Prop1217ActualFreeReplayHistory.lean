module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms

/-!
# Actual chronological witnesses survive literal free-band replay

The whole tally starts with exactly the mapped native step list. Its
remaining steps are arbitrary. Transport the actual free-first tree
order and the recorded earlier free/bond port forms to that same whole
tally, without assuming faithful pre-filled history or changing links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem support_image_subset {M N : RawIncidence}
    (f : M.Atom → N.Atom) (state : Finset M.Atom → Finset N.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (tail : List (Finset N.Atom × Finset N.Atom)) :
    (q1217StepsCutTree M steps).support.image f ⊆
      (q1217StepsCutTree N
        (steps.map (fun sa => (state sa.1, sa.2.image f)) ++ tail)).support := by
  induction steps with
  | nil => simp [q1217StepsCutTree]
  | cons sa rest ih =>
    simp only [List.map_cons, List.cons_append, q1217StepsCutTree,
      CutTree.support_cut, CutTree.support_piece, Finset.image_union]
    exact Finset.union_subset
      (fun _ h => Finset.mem_union_left _ h)
      (fun _ h => Finset.mem_union_right _ (ih h))

private theorem order_image_prefix {M N : RawIncidence}
    (f : M.Atom → N.Atom) (state : Finset M.Atom → Finset N.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (tail : List (Finset N.Atom × Finset N.Atom))
    {A B : Finset M.Atom} (ordered : M.CutPrecedes (q1217StepsCutTree M steps) A B) :
    N.CutPrecedes
      (q1217StepsCutTree N (steps.map (fun sa => (state sa.1, sa.2.image f)) ++ tail))
      (A.image f) (B.image f) := by
  induction steps with
  | nil => cases ordered
  | cons sa rest ih =>
    cases ordered with
    | split first second =>
      apply CutPrecedes.split
      · exact Finset.image_subset_image first
      · exact (Finset.image_subset_image second).trans (support_image_subset f state rest tail)
    | free impossible => cases impossible
    | fixed prior => exact CutPrecedes.fixed (ih prior)

/-- Native prior-atom and prior-free/bond witnesses map into the actual
history of the literal whole replay, for every appended completion. -/
theorem q1217_actual_free_replay_prior
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally)
      (T : data.incidence.proposition1217Tally)
      (tail : List (Finset data.incidence.Atom × Finset data.incidence.Atom)),
      T.steps = nativeT.steps.map
        (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ++ tail →
      (∀ (B : Finset free.incidence.Atom) (a : free.incidence.Atom),
        free.incidence.PriorAtom (q1217_actual_tally_splittingData nativeD nativeT) B a →
        data.incidence.PriorAtom (q1217_actual_tally_splittingData D T)
          (B.image decode) (decode a)) ∧
      (∀ (B : Finset free.incidence.Atom) (a : free.incidence.Atom) (p : free.incidence.Port),
        free.incidence.PriorFreeEndOrBond (q1217_actual_tally_splittingData nativeD nativeT) B a p →
        data.incidence.PriorFreeEndOrBond (q1217_actual_tally_splittingData D T)
          (B.image decode) (decode a) (ports p).val) := by
  intro free atoms ports decode nativeD nativeT T tail steps
  have ordered (B C : Finset free.incidence.Atom)
      (h : (q1217_actual_tally_splittingData nativeD nativeT).precedesCut B C) :
      (q1217_actual_tally_splittingData D T).precedesCut (B.image decode) (C.image decode) := by
    change data.incidence.CutPrecedes (q1217StepsCutTree data.incidence T.steps) _ _
    rw [steps]
    exact order_image_prefix decode (fun S => Finset.univ \ (A \ S.image decode))
      nativeT.steps tail h
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  constructor
  · rintro B a ⟨earlier, prior, member⟩
    exact ⟨earlier.image decode, ordered earlier B prior, Finset.mem_image.mpr ⟨a, member, rfl⟩⟩
  · rintro B a p ⟨earlier, prior, member, nativeOwner, history⟩
    refine ⟨earlier.image decode, ordered earlier B prior, Finset.mem_image.mpr ⟨a, member, rfl⟩,
      (owner p).trans (congrArg decode nativeOwner), ?_⟩
    obtain ⟨sa, recorded, same, incident, form⟩ := history
    let E := A \ sa.1.image decode
    have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E)) = sa.1 := by
      ext a
      have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
      have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
        true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
    have portForm := p1218_actual_free_piece_portForm data wf regular A E Finset.sdiff_subset
      sa.2 p incident
    rw [state] at portForm
    refine ⟨(Finset.univ \ E, sa.2.image decode), ?_, congrArg (Finset.image decode) same, ?_, ?_⟩
    · rw [steps]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨sa, recorded, rfl⟩)
    · rw [owner]
      exact Finset.mem_image.mpr ⟨free.incidence.portAtom p, incident, rfl⟩
    · exact portForm ▸ form

end Boltzmann.HardSphere
