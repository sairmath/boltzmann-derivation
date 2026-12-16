module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFixedDownRun

/-!
# Original full-component cost of the supplied actual fixed DOWN execution

Derive the actual fixed output's no-bottom geometry from its original
selected carrier. Apply the native DOWN potential to the supplied counted
execution, then the literal original full-component injection. No new
execution is generated and no numerical output budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The same actual fixed DOWN execution charges only original whole full
components contained in the retained carrier. -/
theorem q1215_actual_fixed_down_source_four_bound
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn A A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    ∀ (fin : DownState fixed.incidence) (t f p : ℕ),
      fixed.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t f p →
        f ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
  intro fixed fin t f p run
  classical
  let M := data.incidence
  let wfFixed := generalCutOutputData_wellFormed data wf Aᶜ false
  let ports := generalCutOutputPortEquiv data wf Aᶜ false
  let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
  obtain ⟨corr, owner, form, sameC, _, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular A
  obtain ⟨kind, literalOwner, _, _, _⟩ :=
    p1218_actual_output_literal_decoders data wf Aᶜ false
  have noBottom : fixed.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ pKind pSide isFixed
    have literalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [literalOwner, ← kind]
      exact pKind
    have originalKind : M.atomKind (M.portAtom (corr p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : M.portSide (corr p).val = .bottom :=
      (sameC p literalKind).2.symm.trans pSide
    have nativeFixed : fixed.incidence.edgeForm (fixed.incidence.portEdge p) =
        .nonemptyEnd .fixed := (fixed.incidence.portForm_univ p).symm.trans isFixed
    have originalFixed : M.portForm A (corr p).val = .nonemptyEnd .fixed :=
      (form p).symm.trans nativeFixed
    exact sourceNoBottom (corr p).val (corr p).property originalKind originalSide originalFixed
  have regularFixed : fixed.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf Aᶜ regular false
  have invariant : fixed.incidence.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : fixed.incidence.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p _ pKind pSide isFixed
      exact noBottom p (Finset.mem_univ _) pKind pSide isFixed
  have trace := fixed.incidence.downTrace_of_countedRun wfFixed.linePathWellFormed regularFixed run
  have nativeBound := fixed.incidence.p1218_downTrace_count_le_full_components
    wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
    wfFixed.atomsHaveTwoBottomPorts trace invariant mono
  apply le_trans ?_ (p1218_actual_fixed_full_components_card_le data wf regular A)
  simpa only [st0, Finset.subset_univ, and_true] using nativeBound

end Boltzmann.Molecule.RawIncidence
