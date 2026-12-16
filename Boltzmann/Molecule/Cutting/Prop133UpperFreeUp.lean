module

public import Boltzmann.Molecule.Cutting.Prop133UpperNativeBudget
public import Boltzmann.Molecule.Cutting.Prop133FreeTallyNoExceptional
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes

/-!
# Original actual free-upper UP for Proposition 13.3

Materialize the paper's upper carrier as the actual general-cut free
output. Its literal C-port decoder supplies UP's no-top condition.
Construct UP there once, charge its Four to original upper full components,
and replay that exact tally on the original molecule with the lower layer
retained. This is the actual free branch, not a fixed-boundary UP.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual free upper output retains the original upper no-top
condition through its literal port owners, kinds, sides and fixed forms. -/
theorem p133_actual_free_upper_noTop
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper) :
    (generalCutOutputData data wf U.upper true).incidence.NoCTopFixedEndIn
      Finset.univ Finset.univ := by
  let M := data.incidence
  let F := generalCutOutputData data wf U.upper true
  let ports := generalCutOutputPortEquiv data wf U.upper true
  obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf U.upper true
  intro p _ pKind pSide fixed
  have member : M.portAtom (ports p).val ∈ U.upper := of_decide_eq_true (ports p).property
  have isC : M.atomKind (M.portAtom (ports p).val) = .C := by
    rw [owner, ← kind]
    exact pKind
  have law := p1218_actual_free_output_fixed_sdiff_iff data wf U.upper ∅ (Finset.empty_subset _) p
  have same : F.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔
      M.portForm Finset.univ (ports p).val = .nonemptyEnd .fixed := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  apply noTop (ports p).val member isC ((sides p).symm.trans pSide)
  rw [whole]
  exact same.mp fixed

/-- One actual free-upper UP and its literal original prefix. The source
upper full-component budget pays its exact Four count; the lower layer
survives and neither 33B nor 44 occurs in the same original run. -/
theorem p133_actual_upper_free_up
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U) :
    let F := generalCutOutputData data wf U.upper true
    let atoms := generalCutOutputAtomEquiv data wf U.upper true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∃ (steps : List (UpState F.incidence × Finset F.incidence.Atom)) (fin : UpState F.incidence)
        (T : F.incidence.proposition1217Tally) (P : data.incidence.proposition1217Run),
      F.incidence.ToyUpRun (⟨Finset.univ, ∅, ∅⟩ : UpState F.incidence) steps fin ∧
      fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      T.steps = F.incidence.proposition1218UpCutSteps steps ∧
      P.start = U.state ∧ P.remaining = U.lower ∧
      P.steps = T.steps.map (fun sa =>
        (Finset.univ \ (U.upper \ sa.1.image decode), sa.2.image decode)) ∧
      P.fourCount = T.fourCount ∧
      P.fourCount ≤ data.incidence.proposition1217FullComponentNumber U ∧
      ∀ sa ∈ P.steps, ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 ∧
        ¬ data.incidence.PieceIsFortyFour sa.1 sa.2 := by
  intro F atoms decode
  let M := data.incidence
  let native := generalCutOutputData_wellFormed data wf U.upper true
  have reg := generalCutOutputData_isRegular data wf U.upper regular true
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo U.upper true
  have noTop := p133_actual_free_upper_noTop data wf U whole canonical.2.1
  let st : UpState F.incidence := ⟨Finset.univ, ∅, ∅⟩
  have invariant : F.incidence.UpInvariant st :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : F.incidence.MonoProperty st := by
    constructor
    · intro p member
      simp only [st, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨steps, fin, T, trace, terminal, start, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally native.linePathWellFormed native.parentAcyclic reg
      native.atomsHaveTwoTopPorts native.atomsHaveTwoBottomPorts noTwoF Finset.univ noTop
  have traceBudget := F.incidence.toyUpTrace_count_le_full_components native.linePathWellFormed
    native.parentAcyclic reg native.atomsHaveTwoTopPorts native.atomsHaveTwoBottomPorts
      trace.upTrace invariant mono
  have componentBudget := p1218_global_full_components_in_layer_count_le
    native.linePathWellFormed (Finset.Subset.refl (Finset.univ : Finset F.incidence.Atom))
  have sourceBudget := p133_upper_actual_free_full_budget data wf hbond U whole canonical.1.2.2.2.2
  have cost : T.fourCount ≤ M.proposition1217FullComponentNumber U := by
    rw [four]
    exact traceBudget.trans (componentBudget.trans sourceBudget)
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    native.linePathWellFormed native.parentAcyclic reg native.atomsHaveTwoTopPorts
      native.atomsHaveTwoBottomPorts noTwoF trace invariant mono recorded
  obtain ⟨P, pStart, pEnd, pSteps, pFour, excluded⟩ :=
    p133_actual_free_tally_noExceptional_replay data wf regular U.upper T start noB no44
  have complement : Finset.univ \ U.upper = U.lower := by
    rw [← whole, ← U.union_eq]
    exact Finset.union_sdiff_cancel_left U.disjoint_parts
  exact ⟨steps, fin, T, P, trace, terminal, start, recorded, pStart.trans whole.symm,
    pEnd.trans complement, pSteps, pFour, pFour ▸ cost, excluded⟩

end Boltzmann.Molecule.RawIncidence
