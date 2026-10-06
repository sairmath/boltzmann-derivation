module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAllOne
public import Boltzmann.Molecule.Cutting.ToyThreeCompPhaseSplit

/-!
# Definition 11.17(5): every complete cleanup of one-mark components

The given trace is split at its actual component selections and sweep
finishes. Every selected component is removed by that supplied sweep, and
the original suffix is used for the induction. Thus arbitrary legal choices
retain precisely the existing carrier of components with at least two
marked atoms. No replacement execution or output certificate is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem oneMark_step_region_eq
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next)
    (hstage : st.stage = .oneMarkSweep) (hnext : next.stage = .oneMarkSweep) :
    next.region = st.region := by
  cases hstep <;> simp_all

private theorem oneMark_run_region_eq
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hstage : st.stage = .oneMarkSweep)
    (hentries : ∀ entry ∈ steps, entry.1.stage = .oneMarkSweep)
    (hfinal : fin.stage = .oneMarkSweep) : fin.region = st.region := by
  induction hrun with
  | nil => rfl
  | @cons st next fin cut rest hstep hrest ih =>
      have hnext : next.stage = .oneMarkSweep := by
        cases hrest with
        | nil => exact hfinal
        | cons => exact hentries _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact (ih hnext (fun e he => hentries e (List.mem_cons_of_mem _ he)) hfinal).trans
        (oneMark_step_region_eq hstep hstage hnext)

private theorem cleanup_step_selects_one
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next) (hstage : st.stage = .cleanup)
    (hdegree : ∀ n ∈ st.up.remaining,
      M.degreeIn st.up.remaining n = 3 ∨ M.degreeIn st.up.remaining n = 4)
    (hnext : next.stage = .cleanup ∨ next.stage = .oneMarkSweep) :
    ∃ c : M.BondComponent st.up.remaining,
      cut = ∅ ∧
      next = ⟨⟨st.up.remaining, ∅, ∅⟩,
        M.toyBondComponentAtoms st.up.remaining c, .oneMarkSweep⟩ ∧
      (M.toyBondComponentAtoms st.up.remaining c ∩
        M.toyDegreeThreeAtoms st.up.remaining).card = 1 := by
  cases hstep with
  | @chooseOneComponent c _ _ _ hone => exact ⟨c, rfl, rfl, hone⟩
  | cutTwo _ _ hn hd =>
      rcases hdegree _ hn with h3 | h4 <;> omega
  | select => simp_all
  | chooseThree => simp_all
  | chooseAnyInOne => simp_all
  | cutActive => simp_all
  | finishSweep => simp_all
  | finishCleanup => simp_all

/-- Every complete supplied cleanup/one-mark trace retains exactly the
original components with at least two marks. Its actual cuts are elementary
and no `{4}` occurs, independently of the component or UP choices. -/
theorem ToyThreeCompRun.cleanup_ones_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hstart : st.stage = .cleanup) (hfocus : st.up.focus = ∅)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining)
    (hforest : (M.bondSimpleGraph st.up.remaining).IsAcyclic)
    (hdegree : ∀ n ∈ st.up.remaining,
      M.degreeIn st.up.remaining n = 3 ∨ M.degreeIn st.up.remaining n = 4)
    (hpositive : ∀ c : M.BondComponent st.up.remaining,
      0 < (M.toyBondComponentAtoms st.up.remaining c ∩
        M.toyDegreeThreeAtoms st.up.remaining).card)
    (hstages : ∀ entry ∈ steps,
      entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep)
    (hfinal : fin.stage = .cleanup)
    (hnoTwo : ∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2)
    (hnoOne : ∀ c : M.BondComponent fin.up.remaining,
      (M.toyBondComponentAtoms fin.up.remaining c ∩
        M.toyDegreeThreeAtoms fin.up.remaining).card ≠ 1) :
    fin.up.remaining = M.toyThreeRetainedAtoms st.up.remaining ∧
      fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (M.bondSimpleGraph fin.up.remaining).IsAcyclic ∧
      (∀ n ∈ fin.up.remaining,
        M.degreeIn fin.up.remaining n = 3 ∨ M.degreeIn fin.up.remaining n = 4) ∧
      (∀ c : M.BondComponent fin.up.remaining,
        2 ≤ (M.toyBondComponentAtoms fin.up.remaining c ∩
          M.toyDegreeThreeAtoms fin.up.remaining).card) ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 := by
  generalize hlength : steps.length = fuel
  induction fuel using Nat.strong_induction_on generalizing st fin steps with
  | h fuel ih =>
      cases hrun with
      | nil =>
          refine ⟨(M.toy_retained_atoms_eq_of_no_one _ hpositive hnoOne).symm,
            hfocus, hnoTop, hforest, hdegree, ?_, by simp, M.toyUpCount_nil _⟩
          intro c
          have hp := hpositive c
          have hn := hnoOne c
          omega
      | @cons st next fin cut rest hstep hrest =>
          have hnextAllowed : next.stage = .cleanup ∨ next.stage = .oneMarkSweep := by
            cases hrest with
            | nil => exact Or.inl hfinal
            | cons => exact hstages _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          obtain ⟨c, rfl, rfl, hone⟩ := cleanup_step_selects_one hstep hstart hdegree hnextAllowed
          obtain ⟨sweep, before, suffix, hrestList, hsweep, hsweepStages, hbeforeStage,
              _, hbeforeComplete, _, hsuffix⟩ :=
            hrest.split_first_finishSweep (Or.inr rfl) (by simp [hfinal])
          have hregion := oneMark_run_region_eq hsweep rfl hsweepStages hbeforeStage
          rw [hregion] at hbeforeComplete
          obtain ⟨_, _, _, hbeforeTop, hbeforeForest, _, hbeforeDegree, hretained,
              hbeforePositive, hsweepElementary, hsweepFour⟩ :=
            hsweep.one_component_spec M hpath hacyclic hC htop hbottom h104 hconn
              st.up.remaining c hnoTop hforest hdegree hone hsweepStages
              hbeforeStage hbeforeComplete
          have hshort : suffix.length < fuel := by
            rw [hrestList, List.length_cons, List.length_append, List.length_cons] at hlength
            omega
          have hsuffixStages : ∀ entry ∈ suffix,
              entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep := by
            intro entry he
            apply hstages entry (List.mem_cons_of_mem _ ?_)
            rw [hrestList]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
          obtain ⟨hremaining, hfinFocus, hfinTop, hfinForest, hfinDegree,
              hfinTwo, hsuffixElementary, hsuffixFour⟩ :=
            ih suffix.length hshort hsuffix rfl rfl hbeforeTop hbeforeForest
              hbeforeDegree (hbeforePositive hpositive) hsuffixStages
              hfinal hnoTwo hnoOne rfl
          refine ⟨hremaining.trans hretained, hfinFocus, hfinTop, hfinForest,
            hfinDegree, hfinTwo, ?_, ?_⟩
          · intro entry he hne
            rcases List.mem_cons.mp he with he | he
            · subst entry
              exact False.elim (Finset.not_nonempty_empty hne)
            · rw [hrestList] at he
              rcases List.mem_append.mp he with he | he
              · exact hsweepElementary entry he hne
              · rcases List.mem_cons.mp he with he | he
                · subst entry
                  exact False.elim (Finset.not_nonempty_empty hne)
                · exact hsuffixElementary entry he hne
          · have hnotFour (R : Finset M.Atom) : ¬ M.PieceIsFour R ∅ := by
              intro hfour
              have hc := M.card_eq_one_of_pieceIsFour hfour
              simp only [Finset.card_empty] at hc
              omega
            rw [hrestList]
            simpa only [List.map_cons, List.map_append, toyUpCount,
              List.filter_cons, hnotFour, decide_false, Bool.false_eq_true,
              reduceIte, List.filter_append, List.length_append] using
              Nat.add_eq_zero_iff.mpr ⟨hsweepFour, hsuffixFour⟩

end Boltzmann.Molecule.RawIncidence
