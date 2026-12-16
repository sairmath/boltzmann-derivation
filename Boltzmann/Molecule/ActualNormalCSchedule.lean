module

public import Boltzmann.Molecule.ActualNormalCCarriers
public import Boltzmann.Molecule.Definition73WeakChronologicalLinearization

/-!
# An actual extremal schedule for a co-singleton normal-three C cut

The genuine fixed-output port determines which original parent incidences
are impossible. The existing weak chronological linearization then gives
a legal ORIGINAL atom schedule: bottom-fixed C is last, top-fixed C is first.
The auxiliary real ranks used to choose that schedule are not physical
clocks. Every actual clock, empty component and source coordinate is unchanged.

The result applies to every fixed port of THIS output, so a caller can keep
its already chosen fixed-first presentation. No pendant, ordering or source
correspondence premise is added. This is not yet a C source insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCSchedule

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers

noncomputable section

private theorem exists_last_schedule
    {M : RawIncidence} (base : M.Definition73AtomLinearization) (site : M.Atom)
    (noParent : ∀ parent : M.Atom, ¬ M.Parent parent site) :
    ∃ schedule : M.Definition73AtomLinearization,
      (schedule.indexOf site).val + 1 = M.atomCount := by
  classical
  let rank : Definition73RealAtomTimes M := fun atom =>
    if atom = site then (M.atomCount : ℝ) else ((base.indexOf atom).val : ℝ)
  have order (parent child : M.Atom) (relation : M.Parent parent child) :
      rank child < rank parent := by
    have childNe : child ≠ site := fun equal => noParent parent (equal ▸ relation)
    by_cases parentEq : parent = site
    · simp only [rank, ite_eq_right childNe, ite_eq_left parentEq]
      exact_mod_cast (base.indexOf child).isLt
    · simp only [rank, ite_eq_right childNe, ite_eq_right parentEq]
      have indexed : (base.indexOf child).val < (base.indexOf parent).val :=
        base.indexOf_lt_of_parent relation
      exact_mod_cast indexed
  obtain ⟨schedule, ordered⟩ :=
    RawIncidence.exists_definition73WeakChronologicalLinearization rank order
  have positive : 0 < M.atomCount := by
    have bounded := (base.indexOf site).isLt
    omega
  let last : Fin M.atomCount := ⟨M.atomCount - 1, by omega⟩
  have before : schedule.indexOf site ≤ last := by
    change (schedule.indexOf site).val ≤ M.atomCount - 1
    have bounded := (schedule.indexOf site).isLt
    omega
  have monotone := ordered before
  change rank (schedule.atomAt (schedule.indexOf site)) ≤
    rank (schedule.atomAt last) at monotone
  rw [schedule.atomAt_indexOf] at monotone
  have siteRank : rank site = (M.atomCount : ℝ) := by simp only [rank, ite_true]
  by_cases atLast : schedule.atomAt last = site
  · have index : schedule.indexOf site = last := by
      rw [← atLast, schedule.indexOf_atomAt]
    refine ⟨schedule, ?_⟩
    have value := congrArg Fin.val index
    change (schedule.indexOf site).val = M.atomCount - 1 at value
    omega
  · have smaller : rank (schedule.atomAt last) < (M.atomCount : ℝ) := by
      simp only [rank, ite_eq_right atLast]
      exact_mod_cast (base.indexOf (schedule.atomAt last)).isLt
    rw [siteRank] at monotone
    exact False.elim (not_lt_of_ge monotone smaller)

private theorem exists_first_schedule
    {M : RawIncidence} (base : M.Definition73AtomLinearization) (site : M.Atom)
    (noChild : ∀ child : M.Atom, ¬ M.Parent site child) :
    ∃ schedule : M.Definition73AtomLinearization,
      (schedule.indexOf site).val = 0 := by
  classical
  let rank : Definition73RealAtomTimes M := fun atom =>
    if atom = site then 0 else ((base.indexOf atom).val : ℝ) + 1
  have order (parent child : M.Atom) (relation : M.Parent parent child) :
      rank child < rank parent := by
    have parentNe : parent ≠ site := fun equal => noChild child (equal ▸ relation)
    by_cases childEq : child = site
    · simp only [rank, ite_eq_left childEq, ite_eq_right parentNe]
      positivity
    · simp only [rank, ite_eq_right childEq, ite_eq_right parentNe]
      have indexed : ((base.indexOf child).val : ℝ) <
          ((base.indexOf parent).val : ℝ) := by
        have ordered : (base.indexOf child).val < (base.indexOf parent).val :=
          base.indexOf_lt_of_parent relation
        exact_mod_cast ordered
      linarith
  obtain ⟨schedule, ordered⟩ :=
    RawIncidence.exists_definition73WeakChronologicalLinearization rank order
  have positive : 0 < M.atomCount := by
    have bounded := (base.indexOf site).isLt
    omega
  let first : Fin M.atomCount := ⟨0, positive⟩
  have before : first ≤ schedule.indexOf site := by
    change 0 ≤ (schedule.indexOf site).val
    exact Nat.zero_le _
  have monotone := ordered before
  change rank (schedule.atomAt first) ≤
    rank (schedule.atomAt (schedule.indexOf site)) at monotone
  rw [schedule.atomAt_indexOf] at monotone
  have siteRank : rank site = 0 := by simp only [rank, ite_true]
  by_cases atFirst : schedule.atomAt first = site
  · have index : schedule.indexOf site = first := by
      rw [← atFirst, schedule.indexOf_atomAt]
    exact ⟨schedule, congrArg Fin.val index⟩
  · have greater : 0 < rank (schedule.atomAt first) := by
      simp only [rank, ite_eq_right atFirst]
      positivity
    rw [siteRank] at monotone
    exact False.elim (not_lt_of_ge monotone greater)

/-- The actual normal-three C geometry supplies an extremal legal original
schedule, uniformly for every fixed port of the fixed output. In particular,
no chosen fixed-first presentation is replaced by this schedule construction. -/
theorem exists_extreme_schedule
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (full : source.IsFull) (site : source.incidence.Atom)
    (siteKind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wellFormed
      (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    let output := generalCutOutputData source wellFormed
      (Finset.univ.erase site) false
    ∃ schedule : source.incidence.Definition73AtomLinearization,
      ∀ port : output.incidence.Port,
        output.incidence.edgeForm (output.incidence.portEdge port) = .nonemptyEnd .fixed →
        (output.incidence.portSide port = .bottom →
          (schedule.indexOf site).val + 1 = source.incidence.atomCount) ∧
        (output.incidence.portSide port = .top →
          (schedule.indexOf site).val = 0) := by
  classical
  intro output
  obtain ⟨_, fixedPort, _, _, _, _, _, _, _, uniqueFixed, _, _, _, readback⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers
      source wellFormed full site siteKind shape
  have originalBondSide (original : source.incidence.Port)
      (atSite : source.incidence.portAtom original = site)
      (bond : source.incidence.edgeForm (source.incidence.portEdge original) = .bond) :
      source.incidence.portSide original = output.incidence.portSide fixedPort := by
    let retained : {port : source.incidence.Port //
        decide (source.incidence.portAtom port ∈ Finset.univ.erase site) = false} :=
      ⟨original, by
        apply decide_eq_false
        rw [atSite]
        exact Finset.notMem_erase site Finset.univ⟩
    let port := (generalCutOutputPortEquiv source wellFormed
      (Finset.univ.erase site) false).symm retained
    have decoded : (generalCutOutputPortEquiv source wellFormed
        (Finset.univ.erase site) false port).val = original :=
      congrArg Subtype.val ((generalCutOutputPortEquiv source wellFormed
        (Finset.univ.erase site) false).apply_symm_apply retained)
    have sideRead := (readback port).2.1
    have fixedIff := (readback port).2.2.2
    rw [decoded] at sideRead fixedIff
    have fixed := fixedIff.mpr bond
    exact sideRead.symm.trans
      (congrArg output.incidence.portSide ((uniqueFixed port).mp fixed))
  let base := wellFormed.parentAcyclic.definition73AtomLinearization
  cases side : output.incidence.portSide fixedPort with
  | bottom =>
      have noParent (parent : source.incidence.Atom) :
          ¬ source.incidence.Parent parent site := by
        rintro ⟨edge, form, _, incidence⟩
        obtain ⟨port, atSite, atTop, edgeRead⟩ :=
          (source.incidence.edgeAtAtomOnSide_iff site .top edge).mp incidence
        have bond : source.incidence.edgeForm (source.incidence.portEdge port) = .bond := by
          rw [edgeRead]
          exact form
        have impossible := (originalBondSide port atSite bond).symm.trans atTop
        rw [side] at impossible
        cases impossible
      obtain ⟨schedule, last⟩ := exists_last_schedule base site noParent
      refine ⟨schedule, ?_⟩
      intro port fixed
      have equal := (uniqueFixed port).mp fixed
      subst port
      exact ⟨fun _ => last, fun top => False.elim (by rw [side] at top; cases top)⟩
  | top =>
      have noChild (child : source.incidence.Atom) :
          ¬ source.incidence.Parent site child := by
        rintro ⟨edge, form, incidence, _⟩
        obtain ⟨port, atSite, atBottom, edgeRead⟩ :=
          (source.incidence.edgeAtAtomOnSide_iff site .bottom edge).mp incidence
        have bond : source.incidence.edgeForm (source.incidence.portEdge port) = .bond := by
          rw [edgeRead]
          exact form
        have impossible := (originalBondSide port atSite bond).symm.trans atBottom
        rw [side] at impossible
        cases impossible
      obtain ⟨schedule, first⟩ := exists_first_schedule base site noChild
      refine ⟨schedule, ?_⟩
      intro port fixed
      have equal := (uniqueFixed port).mp fixed
      subst port
      exact ⟨fun bottom => False.elim (by rw [side] at bottom; cases bottom),
        fun _ => first⟩

end

end Boltzmann.Molecule.ActualNormalCSchedule
