module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Actual free components and their earlier live ports on the original Run

Every component port form is read through the actual free-output atom and
port equivalences. Map the same ordered step list to its literal original
states and pieces. Taking an earlier prefix commutes with that map, so each
actual earlier live port retains its original owner, form and chronology.
No original completion, history field or goodness certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Complete port forms of a native component equal those of its literal
original component at the state used by the actual free tally replay. -/
theorem q1217_actual_free_component_portForm_to_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (V B : Finset F.incidence.Atom) (p : F.incidence.Port), F.incidence.portAtom p ∈ B →
      ((CutComponent.remainderOf F.incidence V).piece B).portForm p =
        ((CutComponent.remainderOf data.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)).portForm (ports p).val := by
  intro F atoms ports decode V B p member
  let E := A \ V.image decode
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have state : (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ E)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have originalMember : data.incidence.portAtom (ports p).val ∈ B.image decode := by
    rw [owners]
    exact Finset.mem_image.mpr ⟨F.incidence.portAtom p, member, rfl⟩
  have read := p1218_actual_free_piece_portForm data wf regular A E Finset.sdiff_subset B p member
  rw [state] at read
  exact (CutComponent.piece_remainderOf_portForm F.incidence wfF.linePathWellFormed
    wfF.parentAcyclic regF V B member).trans
      (read.trans (CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed
        wf.parentAcyclic regular (Finset.univ \ E) (B.image decode) originalMember).symm)

/-- A live port in an earlier native component is the literal original
live port in the same earlier prefix of the mapped step list. -/
theorem q1217_actual_free_earlierLivePort_to_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom))
      (i : ℕ) (n : F.incidence.Atom) (p : F.incidence.Port),
      GoodnessContext.EarlierLivePort
        ((steps.map (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2)).take i) n p →
      GoodnessContext.EarlierLivePort
        ((steps.map (fun sa => (CutComponent.remainderOf data.incidence
          (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))).take i)
        (decode n) (ports p).val := by
  intro F atoms ports decode steps i n p earlier
  obtain ⟨Y, before, atom, owner, portMember, live⟩ := earlier
  rw [← List.map_take] at before
  obtain ⟨sa, inTake, rfl⟩ := List.mem_map.mp before
  change n ∈ sa.2 at atom
  change F.incidence.portAtom p ∈ sa.2 at portMember
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  refine ⟨(CutComponent.remainderOf data.incidence
    (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode), ?_,
    Finset.mem_image.mpr ⟨n, atom, rfl⟩,
    (owners p).trans (congrArg decode owner), ?_, ?_⟩
  · rw [← List.map_take]
    exact List.mem_map.mpr ⟨sa, inTake, rfl⟩
  · change data.incidence.portAtom (ports p).val ∈ sa.2.image decode
    rw [owners]
    exact Finset.mem_image.mpr ⟨F.incidence.portAtom p, portMember, rfl⟩
  · rw [← q1217_actual_free_component_portForm_to_source data wf regular A sa.1 sa.2 p portMember]
    exact live

end Boltzmann.HardSphere
