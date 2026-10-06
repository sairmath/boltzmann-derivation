module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAllCore
public import Boltzmann.Molecule.Cutting.ToyThreeCompAllOnes
public import Boltzmann.Molecule.Cutting.ToyThreeCompCleanupSplit
public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialForestGain

/-!
# The first actual round of every 3COMPUP run

The selected region, two-mark sweep, initial degree-two cleanup, one-mark
component sweeps, and return to selection are extracted from the given
trace. Their existing carrier identities pay the potential drop with the
actual chronological outputs of that same round.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every nonempty supplied run from selection back to selection has a
first actual round satisfying (11.11). The suffix, all cuts, and their order
are retained exactly; no alternate execution is selected. -/
theorem ToyThreeCompRun.first_round_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} {fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin)
    (hfinal : fin.stage = .selectRegion) (hne : steps ≠ [])
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    ∃ front T suffix, steps = front ++ suffix ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial S) front (M.toyThreeCompInitial T) ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial T) suffix fin ∧
      T ⊆ S ∧ T.card < S.card ∧ M.NoCTopFixedEndIn T T ∧
      (M.bondSimpleGraph T).IsAcyclic ∧
      (∀ n ∈ T, M.degreeIn T n = 3 ∨ M.degreeIn T n = 4) ∧
      (∀ c : M.BondComponent T,
        2 ≤ (M.toyBondComponentAtoms T c ∩ M.toyDegreeThreeAtoms T).card) ∧
      (∀ entry ∈ front, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (front.map fun e => (e.1.up, e.2)) = 0 ∧
      M.toyComponentPotential S - M.toyComponentPotential T ≤
        (M.toyUpCount M.PieceIsThirtyThree (front.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨A, sweep, sweepEnd, cleanup, cleanupEnd, suffix, hsteps, _,
      hAbottom, hAconn, htwo, _, hsweep, hsweepStages, hsweepStage, _, _,
      hfinishSweep, hcleanup, hcleanupStages, hcleanupStage, hfinishCleanup, hsuffix⟩ :=
    hrun.split_select_round rfl hfinal hne
  change M.ToyNoBottomIn S A at hAbottom
  change (A ∩ M.toyDegreeThreeAtoms S).card = 2 at htwo
  obtain ⟨_, _, _, hlastTwo, hlastOne, _⟩ := hfinishCleanup.cleanup_exit
    (Or.inl hcleanupStage) (by simp [toyThreeCompInitial])
  obtain ⟨twos, mid, ones, hcleanupList, htwos, htwosStages, hmidStage,
      hmidTwo, hones, honesStages⟩ :=
    hcleanup.split_initial_cleanup rfl hcleanupStages hcleanupStage hlastTwo
  obtain ⟨hcore, hmidRem, hmidFocus, hmidTop, hcoreElem, hcoreFour, hcoreGain⟩ :=
    M.toyThreeComp_core_gain_of_runs hpath hacyclic hC htop hbottom h104 hconn
      S A hnoTop hAbottom hforest hAconn htwo hdegree hsweep hsweepStages
      hsweepStage hfinishSweep htwos htwosStages hmidStage hmidTwo
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
  have haA := (Finset.mem_inter.mp ha).1
  have hA : A.Nonempty := ⟨a, haA⟩
  have hmidSub : mid.up.remaining ⊆ S := hmidRem ▸ Finset.sdiff_subset
  have hmidForest := M.toy_bondSimpleGraph_acyclic_of_subset hmidSub hforest
  have hmidDegree : ∀ n ∈ mid.up.remaining,
      M.degreeIn mid.up.remaining n = 3 ∨ M.degreeIn mid.up.remaining n = 4 := by
    rw [hmidRem]
    exact fun _ hn => M.toyThreeClosure_remaining_degrees hpath hacyclic hC h104
      hAbottom.1 hforest hA hAconn hdegree hn
  have hmidPositive : ∀ c : M.BondComponent mid.up.remaining,
      0 < (M.toyBondComponentAtoms mid.up.remaining c ∩
        M.toyDegreeThreeAtoms mid.up.remaining).card := by
    rw [hmidRem]
    exact fun c => M.toyThreeClosure_components_have_mark hpath hacyclic hC h104
      hAbottom.1 hforest hA hAconn hdegree hcomponents c
  obtain ⟨hafterRem, _, hafterTop, hafterForest, hafterDegree, hafterTwo,
      honesElem, honesFour⟩ := hones.cleanup_ones_spec M hpath hacyclic hC
    htop hbottom h104 hconn hmidStage hmidFocus hmidTop hmidForest hmidDegree
    hmidPositive honesStages hcleanupStage hlastTwo hlastOne
  let core := (M.toyThreeCompInitial S, ∅) :: sweep ++ (sweepEnd, ∅) :: twos
  let front := core ++ ones ++ [(cleanupEnd, ∅)]
  have hfront : M.ToyThreeCompRun (M.toyThreeCompInitial S) front
      (M.toyThreeCompInitial cleanupEnd.up.remaining) :=
    (hcore.append hones).append (.cons hfinishCleanup (.nil _))
  have hafterMid : cleanupEnd.up.remaining ⊆ mid.up.remaining :=
    hafterRem ▸ M.toySelectedComponentAtoms_subset _ _
  have hafterS := hafterMid.trans hmidSub
  have hnotAfter : a ∉ cleanupEnd.up.remaining := by
    intro haAfter
    have hamid := hafterMid haAfter
    rw [hmidRem] at hamid
    exact (Finset.mem_sdiff.mp hamid).2 (M.toyThreeClosure_contains S A haA)
  have hlt : cleanupEnd.up.remaining.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hafterS, fun heq => hnotAfter (heq.symm ▸ hAbottom.1 haA)⟩)
  have hnotFour (R : Finset M.Atom) : ¬ M.PieceIsFour R ∅ := by
    intro h
    have hc := M.card_eq_one_of_pieceIsFour h
    simp only [Finset.card_empty] at hc
    omega
  have hcount33 : M.toyUpCount M.PieceIsThirtyThree (core.map fun e => (e.1.up, e.2)) ≤
      M.toyUpCount M.PieceIsThirtyThree (front.map fun e => (e.1.up, e.2)) := by
    simp only [front, List.map_append, toyUpCount, List.filter_append, List.length_append]
    omega
  have hpotential := M.toy_equation1115_potential_forest hpath hacyclic hC h104
    hAbottom.1 hforest hA hAconn hdegree hcomponents
  have hpay := hpotential.trans ((toy_equation1115_numeric _).trans hcoreGain)
  rw [← hmidRem, ← hafterRem] at hpay
  refine ⟨front, cleanupEnd.up.remaining, suffix, ?_, hfront, hsuffix,
    hafterS, hlt, hafterTop, hafterForest, hafterDegree, hafterTwo, ?_, ?_, ?_⟩
  · rw [hsteps, hcleanupList]
    simp only [front, core, List.cons_append, List.append_assoc, List.nil_append]
  · intro entry he hnonempty
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hcoreElem entry he hnonempty
      · exact honesElem entry he hnonempty
    · have heq : entry = (cleanupEnd, ∅) := List.mem_singleton.mp he
      subst entry
      exact False.elim (Finset.not_nonempty_empty hnonempty)
  · simp only [front, List.map_append, toyUpCount, List.filter_append,
      List.length_append, List.map_cons, List.map_nil, List.filter_cons,
      hnotFour, decide_false, Bool.false_eq_true, reduceIte, List.filter_nil,
      List.length_nil, Nat.add_zero]
    change M.toyUpCount M.PieceIsFour (core.map fun e => (e.1.up, e.2)) +
      M.toyUpCount M.PieceIsFour (ones.map fun e => (e.1.up, e.2)) = 0
    rw [hcoreFour, honesFour, Nat.zero_add]
  · exact hpay.trans (by exact_mod_cast hcount33)

end Boltzmann.Molecule.RawIncidence
