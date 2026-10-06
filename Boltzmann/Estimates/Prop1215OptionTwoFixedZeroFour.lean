module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFixedDownRun
public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay
public import Boltzmann.Molecule.Cutting.Prop133NativeFixedGeometry

/-!
# Option 2 fixed connected component contributes no Four

A connected set with a boundary bond cannot contain a whole source bond
component. The actual fixed DOWN full-component charge is therefore zero.
Run the actual incoming fixed branch once and replay its very counted run;
retain the native chronological record and the zero Four count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

variable {M : RawIncidence}

/-- An original connected carrier with an incoming boundary bond cannot
contain any complete original whole-state bond component. -/
theorem q1215_connected_boundary_no_whole_component
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (connected : ∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b)
    (e : M.BondEdge) (incoming : hbond.childAtom e ∈ A) (outside : hbond.parentAtom e ∉ A) :
    ∀ c : M.BondComponent Finset.univ, ¬ M.toyBondComponentAtoms Finset.univ c ⊆ A := by
  intro c inside
  let a : M.AtomIn Finset.univ := Quotient.out c
  have aComponent : a.val ∈ M.toyBondComponentAtoms Finset.univ c :=
    (M.toy_mem_bondComponentAtoms Finset.univ c a).mpr (Quotient.out_eq c)
  have lift {a b : M.AtomIn A} (path : M.SameBondComponentWithin A a b) :
      M.SameBondComponentWithin Finset.univ ⟨a.val, Finset.mem_univ _⟩ ⟨b.val, Finset.mem_univ _⟩ := by
    induction path with
    | rel a b edge => exact Relation.EqvGen.rel _ _ edge
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  have childClass : M.atomBondComponent Finset.univ ⟨hbond.childAtom e, Finset.mem_univ _⟩ = c := by
    have same := (M.bondComponentMk_eq_iff Finset.univ _ _).mpr
      (lift (connected ⟨a.val, inside aComponent⟩ ⟨hbond.childAtom e, incoming⟩))
    exact same.symm.trans (Quotient.out_eq c)
  have parentClass : M.atomBondComponent Finset.univ ⟨hbond.parentAtom e, Finset.mem_univ _⟩ = c := by
    have same := (M.bondComponentMk_eq_iff Finset.univ _ _).mpr
      (Relation.EqvGen.rel ⟨hbond.parentAtom e, Finset.mem_univ _⟩ ⟨hbond.childAtom e, Finset.mem_univ _⟩
        (Or.inl ⟨e.val, hbond.parentVia_endpoints e⟩))
    exact same.trans childClass
  exact outside (inside ((M.toy_mem_bondComponentAtoms Finset.univ c
    ⟨hbond.parentAtom e, Finset.mem_univ _⟩).mpr parentClass))

/-- The actual fixed branch of a full connected carrier with one incoming
boundary bond has a complete recorded original DOWN with zero Four.
Singleton shape of the forest branch is a separate structural step. -/
theorem q1215_option2_actual_fixed_component_zero_four
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (connected : ∀ a b : data.incidence.AtomIn A, data.incidence.SameBondComponentWithin A a b)
    (full : data.incidence.r106IsFullIn Finset.univ A)
    (e : data.incidence.BondEdge)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    ∃ (fin : DownState fixed.incidence) (t p : ℕ) (T : fixed.incidence.proposition1217Tally),
      fixed.incidence.DownCountedRun fixed.incidence.initialDownState fin t 0 p ∧
      fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      fixed.incidence.proposition133DownRecordedRun fixed.incidence.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  intro fixed
  let M := data.incidence
  let F := fixed.incidence
  let wfF := generalCutOutputData_wellFormed data wf Aᶜ false
  have member : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have outside : hbond.parentAtom e ∉ A := by
    rcases ((M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member).1 with
      forward | backward
    · exact False.elim ((Finset.mem_sdiff.mp forward.2).2 incoming)
    · exact (Finset.mem_sdiff.mp backward.1).2
  have noWhole := q1215_connected_boundary_no_whole_component hbond A connected e incoming outside
  have noCharges : (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ A)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c member
    exact noWhole c (Finset.mem_filter.mp member).2.2
  obtain ⟨_, _, fin, t, f, p, _oldT, run, empty, _oldStart, _oldCount, _oldNoB, _oldNo44, bound⟩ :=
    p1218_stageFour_actual_fixed_down_tally_four_bound data wf regular noTwo full boundary incoming
  rw [noCharges, Finset.card_empty] at bound
  have zero : f = 0 := by omega
  have invariant : F.DownInvariant F.initialDownState :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  obtain ⟨_, _, sourceNoBottom⟩ := p1218_stageFour_incoming_noBottom wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (Finset.subset_univ A) full boundary incoming
  have noBottom : F.NoCBottomFixedEnd := p133_actual_fixed_noBottom data wf A sourceNoBottom
  obtain ⟨R, start, finish, recorded, four, _pairs, excludes⟩ :=
    p133_downCountedRun_elementary_replay wfF.linePathWellFormed wfF.parentAcyclic
      (generalCutOutputData_isRegular data wf Aᶜ regular false)
      (p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ false)
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts run invariant
      (F.monoDownProperty_initialDownState noBottom)
  let T : F.proposition1217Tally := { toproposition1217Run := R, complete := finish.trans empty }
  refine ⟨fin, t, p, T, zero ▸ run, empty, start, recorded, four.trans zero, ?_, ?_⟩
  · change R.steps.countP (fun sa => decide (F.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).1
  · change R.steps.countP (fun sa => decide (F.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).2

end Boltzmann.HardSphere
