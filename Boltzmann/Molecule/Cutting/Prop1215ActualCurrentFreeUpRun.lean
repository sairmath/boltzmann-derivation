module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedRunReplay

/-!
# A current-state actual free UP block replays on the original molecule

Materialize the supplied original current state, select its requested
carrier, and run one actual free-output UP execution. Decode that same
partial run back to the original current state. Its remainder is exactly
S minus A, its Four count is unchanged, and all elementary pieces retain
their Two/Three/Four/33A classification. The cost is the actual current
carrier component count, for later charging to the Option 1 source groups.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A free UP block on any actual current carrier constructs a literal
original run with the exact requested remainder and derived Four budget. -/
theorem q1215_actual_current_free_up_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S A) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeAtoms := generalCutOutputAtomEquiv fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∃ (steps : List (UpState free.incidence × Finset free.incidence.Atom))
        (fin : UpState free.incidence) (tally : free.incidence.proposition1217Tally)
        (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      free.incidence.ToyUpRun (⟨Finset.univ, ∅, ∅⟩ : UpState free.incidence) steps fin ∧
      fin.remaining = ∅ ∧ tally.start = Finset.univ ∧
      tally.steps = free.incidence.proposition1218UpCutSteps steps ∧
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = tally.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = tally.fourCount ∧ R.fourCount ≤ fixed.incidence.bondComponentNumber B ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro fixed atoms decode B free freeAtoms freeDecode
  let M := data.incidence
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let native := wfFixed.linePathWellFormed.bondOrientation
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  obtain ⟨kinds, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have noTop : fixed.incidence.NoCTopFixedEndIn Finset.univ B := by
    intro p member kind side fixedPort
    have originalMember : M.portAtom (ports p).val ∈ A := by
      rw [owner]
      exact (Finset.mem_filter.mp member).2
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kinds]
      exact kind
    have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S ∅ p
      (Finset.notMem_empty _) originalKind
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
    exact sourceNoTop (ports p).val originalMember originalKind
      ((sides p).symm.trans side) (law.mp fixedPort)
  obtain ⟨steps, fin, tally, nativeR, trace, empty, start, recorded, _nativeFour,
    _noB, _no44, nativeStart, nativeEnd, nativeSteps, nativeFour, budget, nativeShapes, _cuts⟩ :=
    q1215_actual_free_up_original_run fixed wfFixed regFixed noTwoFixed native B noTop
  obtain ⟨R, rStart, remaining, rSteps, rFour, shapes⟩ :=
    p1218_actual_fixed_run_original_run data wf regular S nativeR nativeStart nativeShapes
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have whole : (Finset.univ.image decode : Finset M.Atom) = S := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      simpa using (atoms b).property
    · intro member
      have nativeMember : decide (a ∈ Sᶜ) = false := by simp only [Finset.mem_compl, member, not_true_eq_false, decide_false]
      let b := atoms.symm ⟨a, nativeMember⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have part : B.image decode = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp bMember).2
    · intro member
      have present : a ∈ Finset.univ.image decode := whole.symm ▸ inside member
      obtain ⟨b, _bMember, equal⟩ := Finset.mem_image.mp present
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, equal.symm ▸ member⟩, equal⟩
  have rEnd : R.remaining = S \ A := by
    rw [remaining, nativeEnd, Finset.image_sdiff _ _ injective, whole, part]
  exact ⟨steps, fin, tally, nativeR, R, trace, empty, start, recorded, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, rFour.trans nativeFour, rFour ▸ budget, shapes⟩

end Boltzmann.Molecule.RawIncidence
