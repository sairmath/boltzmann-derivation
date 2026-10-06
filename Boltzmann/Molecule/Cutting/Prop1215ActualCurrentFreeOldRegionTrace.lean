module

public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeOldRegionBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeUpRun
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeDownRun

/-!
# Pre-deletion region charges for the same current free executions

Read no-top or no-bottom geometry through both literal output port maps.
The actual native UP/DOWN full-component potential then charges to the
original region before earlier deletions by the full-component injection. These bounds
apply to the supplied execution; they do not choose another run or assume
its cost, and do not assume native component counts are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem current_free_no_fixed_side
    (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (side : Side)
    (source : ∀ p : data.incidence.Port, data.incidence.portAtom p ∈ A →
      data.incidence.atomKind (data.incidence.portAtom p) = .C →
      data.incidence.portSide p = side →
      data.incidence.portForm S p ≠ .nonemptyEnd .fixed) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∀ p : free.incidence.Port, free.incidence.atomKind (free.incidence.portAtom p) = .C →
      free.incidence.portSide p = side →
      free.incidence.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
  intro fixed atoms B free p kind pSide isFixed
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let fixedPorts := generalCutOutputPortEquiv data wf Sᶜ false
  let freePorts := generalCutOutputPortEquiv fixed wfFixed B true
  obtain ⟨fixedKinds, fixedOwner, _, fixedSides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨freeKinds, freeOwner, _, freeSides, _⟩ := p1218_actual_output_literal_decoders fixed wfFixed B true
  have fixedKind : fixed.incidence.atomKind (fixed.incidence.portAtom (freePorts p).val) = .C := by
    rw [freeOwner, ← freeKinds]
    exact kind
  have originalKind : data.incidence.atomKind
      (data.incidence.portAtom (fixedPorts (freePorts p).val).val) = .C := by
    rw [fixedOwner, ← fixedKinds]
    exact fixedKind
  have member : data.incidence.portAtom (fixedPorts (freePorts p).val).val ∈ A := by
    rw [fixedOwner]
    exact (Finset.mem_filter.mp (of_decide_eq_true (freePorts p).property)).2
  have first := p1218_actual_free_output_fixed_sdiff_iff fixed wfFixed B ∅ (Finset.empty_subset _) p
  have last := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S ∅ (freePorts p).val
    (Finset.notMem_empty _) originalKind
  simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at first last
  exact source (fixedPorts (freePorts p).val).val member originalKind
    ((fixedSides _).symm.trans ((freeSides p).symm.trans pSide)) (last.mp (first.mp isFixed))

/-- The supplied actual current free UP execution has Four cost bounded
by the original pre-deletion region component number. -/
theorem q1215_actual_current_free_up_old_region_four_bound
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S K : Finset data.incidence.Atom)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S (S ∩ K)) :
    let A := S ∩ K
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∀ (steps : List (UpState free.incidence × Finset free.incidence.Atom)) (fin : UpState free.incidence),
      free.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ steps fin →
        free.incidence.toyUpCount free.incidence.PieceIsFour steps ≤ data.incidence.bondComponentNumber K := by
  intro A fixed atoms B free steps fin run
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  let st0 : UpState free.incidence := ⟨Finset.univ, ∅, ∅⟩
  have invariant : free.incidence.UpInvariant st0 :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun a equal => False.elim ((Finset.singleton_ne_empty a) equal.symm)⟩
  have mono : free.incidence.MonoProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p _ kind side isFixed
      exact current_free_no_fixed_side data wf S A .top sourceNoTop p kind side isFixed
  have nativeBound := free.incidence.toyUpTrace_count_le_full_components wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      run.upTrace invariant mono
  apply le_trans ?_ (q1215_actual_current_free_old_region_components_le data wf regular S K)
  simpa only [st0, Finset.subset_univ, and_true] using nativeBound

/-- The supplied actual current free counted DOWN execution pays to the
same original pre-deletion region component number. -/
theorem q1215_actual_current_free_down_old_region_four_bound
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S K : Finset data.incidence.Atom)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn S (S ∩ K)) :
    let A := S ∩ K
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∀ (fin : DownState free.incidence) (t f p : ℕ),
      free.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t f p →
        f ≤ data.incidence.bondComponentNumber K := by
  intro A fixed atoms B free fin t f p run
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  let st0 : DownState free.incidence := ⟨Finset.univ, ∅, ∅⟩
  have invariant : free.incidence.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : free.incidence.MonoDownProperty st0 := by
    constructor
    · intro q member
      simp [st0] at member
    · intro q _ kind side isFixed
      exact current_free_no_fixed_side data wf S A .bottom sourceNoBottom q kind side isFixed
  have trace := free.incidence.downTrace_of_countedRun wfFree.linePathWellFormed regFree run
  have nativeBound := free.incidence.p1218_downTrace_count_le_full_components wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      trace invariant mono
  apply le_trans ?_ (q1215_actual_current_free_old_region_components_le data wf regular S K)
  simpa only [st0, Finset.subset_univ, and_true] using nativeBound

end Boltzmann.Molecule.RawIncidence
