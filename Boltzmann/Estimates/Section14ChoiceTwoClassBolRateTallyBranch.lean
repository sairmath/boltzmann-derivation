module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateBranchGeneric
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateFarPair
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNear
public import Boltzmann.Molecule.Section14GainPackage

/-!
# The gain terminals of a branch of a tally spine (node B5, generic)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and (14.30).

For a gain package on ANY regular molecule without empty edges whose fixed ends
are top ends, and a near/far branch, each gain block gets ONE gain terminal of
the tally sided spine:

* near (`branch i = 0`): the reference creator of `TallyNearStatement`;
* far (`branch i = 1`): the first atom, in peel order, of the block's first
  `{33A}` step (`tallyPairEntry i`), the step forming one word block.

`tallyGainTerminal` is injective (the gain atoms lie in the disjoint blocks of
the package), every gain terminal is a `{3}` leaf, and the far steps are a `{3}`
leaf followed by a `{2}` leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration Section14FixedTopCutStepLaw RawIncidence
open scoped ENNReal

noncomputable section

section TallyBranch

variable {data : MoleculeData} (wf : data.WellFormed)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (fixedTop : MixedFixedRootCompositionTopFixed.FixedEndsAreTop data) (regular : data.incidence.IsRegular)
  {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}
  {I : Type} [Fintype I] (pkg : Section14GainPackage data epsilon support I)
  (leaves : TallyLeafStatement) (nearS : TallyNearStatement) (farS : TallyFarPairStatement)
  (branch : I → Fin 2)

set_option quotPrecheck false in
local notation "Tr" => Sigma.fst (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)
set_option quotPrecheck false in
local notation "Sp" => Sigma.snd (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)

/-- The recorded first `{33A}` step of a gain block. -/
def tallyPairEntry (i : I) : Finset data.incidence.Atom × Finset data.incidence.Atom :=
  ((pkg.pairs i).remaining, {(pkg.pairs i).firstAtom, (pkg.pairs i).secondAtom})

theorem tallyPairEntry_inBlock (i : I) : tallyPairEntry pkg i ∈ (pkg.blocks (pkg.index i)).steps :=
  (congrArg (fun steps => tallyPairEntry pkg i ∈ steps) (pkg.pairs i).record).mpr
    (List.mem_append_right _ List.mem_cons_self)

theorem mem_tally_of_inBlock {j : Fin pkg.blockCount} {entry : Finset data.incidence.Atom × Finset data.incidence.Atom}
    (member : entry ∈ (pkg.blocks j).steps) : entry ∈ pkg.tally.steps := by
  rw [pkg.record, List.mem_flatten]
  exact ⟨(pkg.blocks j).steps, List.mem_ofFn.mpr ⟨j, rfl⟩, member⟩

theorem tallyPairEntry_mem (i : I) : tallyPairEntry pkg i ∈ pkg.tally.steps :=
  mem_tally_of_inBlock pkg (tallyPairEntry_inBlock pkg i)

include noEmpty fixedTop regular leaves in
/-- The peel order of a gain block's first `{33A}` step: a `{3}` leaf then a
`{2}` leaf. -/
theorem tallyPairEntry_atoms (i : I) :
    ∃ first second : data.incidence.Atom,
      stepAtoms data.incidence (tallyPairEntry pkg i).1 (tallyPairEntry pkg i).2 = [first, second] ∧
        ThreeLeaf (Sp) (terminalOfOriginalAtom (Tr) first) ∧ TwoLeaf (Sp) (terminalOfOriginalAtom (Tr) second) :=
  (leaves wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular pkg.shapes (tallyPairEntry pkg i)
    (tallyPairEntry_mem pkg i)).2.2 (pkg.pairs i).shape

/-- The first atom, in peel order, of a gain block's first `{33A}` step. -/
def tallyFarFirst (i : I) : data.incidence.Atom :=
  Classical.choose (tallyPairEntry_atoms wf noEmpty fixedTop regular pkg leaves i)

/-- The second atom, in peel order, of a gain block's first `{33A}` step. -/
def tallyFarSecond (i : I) : data.incidence.Atom :=
  Classical.choose (Classical.choose_spec (tallyPairEntry_atoms wf noEmpty fixedTop regular pkg leaves i))

theorem tallyFarPair_spec (i : I) :
    stepAtoms data.incidence (tallyPairEntry pkg i).1 (tallyPairEntry pkg i).2 =
        [tallyFarFirst wf noEmpty fixedTop regular pkg leaves i,
          tallyFarSecond wf noEmpty fixedTop regular pkg leaves i] ∧
      ThreeLeaf (Sp) (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i)) ∧
      TwoLeaf (Sp) (terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)) :=
  Classical.choose_spec (Classical.choose_spec (tallyPairEntry_atoms wf noEmpty fixedTop regular pkg leaves i))

/-- The near creator of a gain block (`TallyNearStatement`). -/
def tallyNearCreator (i : I) : data.incidence.Atom :=
  Classical.choose (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular pkg.shapes pkg.blocks
    pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))

/-- The recorded steps of different blocks have disjoint pieces. -/
theorem tally_block_pieces_disjoint {j j' : Fin pkg.blockCount} (different : j ≠ j')
    {entry entry' : Finset data.incidence.Atom × Finset data.incidence.Atom}
    (member : entry ∈ (pkg.blocks j).steps) (member' : entry' ∈ (pkg.blocks j').steps) :
    Disjoint entry.2 entry'.2 := by
  have disjoint := RawIncidence.q1217_run_pairwise_disjoint pkg.tally.toproposition1217Run
  rw [pkg.record, List.pairwise_flatten] at disjoint
  rcases lt_or_gt_of_ne different with order | order
  · exact (List.pairwise_ofFn.mp disjoint.2 order) _ member _ member'
  · exact ((List.pairwise_ofFn.mp disjoint.2 order) _ member' _ member).symm

/-- The step of a reference creator. -/
theorem creator_step_inBlock (i : I)
    (ref : RawIncidence.Section14FreeReference data.incidence (pkg.blocks (pkg.index i)).steps) :
    (ref.remaining, {ref.creator}) ∈ (pkg.blocks (pkg.index i)).steps :=
  (congrArg (fun steps => (ref.remaining, {ref.creator}) ∈ steps) ref.record).mpr
    (List.mem_append_right _ List.mem_cons_self)

theorem tallyNearCreator_cases (i : I) :
    tallyNearCreator wf noEmpty fixedTop regular pkg nearS i = (pkg.first i).creator ∨
      tallyNearCreator wf noEmpty fixedTop regular pkg nearS i = (pkg.second i).creator :=
  (Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular pkg.shapes pkg.blocks
    pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).1

include leaves in
/-- The near creator's terminal is a `{3}` leaf. -/
theorem tallyNearCreator_threeLeaf (i : I) :
    ThreeLeaf (Sp) (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) := by
  have threeOf (ref : RawIncidence.Section14FreeReference data.incidence (pkg.blocks (pkg.index i)).steps) :
      ThreeLeaf (Sp) (terminalOfOriginalAtom (Tr) ref.creator) :=
    (leaves wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular pkg.shapes _
      (mem_tally_of_inBlock pkg (creator_step_inBlock pkg i ref))).1 ref.three ref.creator
      (Finset.mem_singleton_self _)
  rcases tallyNearCreator_cases wf noEmpty fixedTop regular pkg nearS i with same | same
  · rw [same]; exact threeOf (pkg.first i)
  · rw [same]; exact threeOf (pkg.second i)

/-- The gain atom of a block in a branch. -/
def tallyGainAtom (i : I) : data.incidence.Atom :=
  if branch i = 0 then tallyNearCreator wf noEmpty fixedTop regular pkg nearS i
  else tallyFarFirst wf noEmpty fixedTop regular pkg leaves i

theorem tallyGainAtom_mem_block (i : I) :
    ∃ entry ∈ (pkg.blocks (pkg.index i)).steps,
      tallyGainAtom wf noEmpty fixedTop regular pkg leaves nearS branch i ∈ entry.2 := by
  unfold tallyGainAtom
  split_ifs
  · rcases tallyNearCreator_cases wf noEmpty fixedTop regular pkg nearS i with same | same
    · rw [same]
      exact ⟨_, creator_step_inBlock pkg i (pkg.first i), Finset.mem_singleton_self _⟩
    · rw [same]
      exact ⟨_, creator_step_inBlock pkg i (pkg.second i), Finset.mem_singleton_self _⟩
  · refine ⟨tallyPairEntry pkg i, tallyPairEntry_inBlock pkg i, ?_⟩
    have spec := (stepAtoms_spec data.incidence (pkg.peel _ (tallyPairEntry_mem pkg i))).2.1
    rw [← spec, (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1]
    simp

omit [Fintype I] in
/-- One-atom terminals: distinct atoms lie in distinct terminals. -/
theorem oneAtom_terminalOfOriginalAtom_injective {data' : MoleculeData} {wf' : data'.WellFormed}
    (tree : CutTree data' wf') (one : ∀ t, (terminalData tree t).incidence.atomCount = 1) :
    Function.Injective (terminalOfOriginalAtom tree) := by
  intro a b same
  have key : ∀ p q : Σ t : TerminalComponent tree, (terminalData tree t).incidence.Atom, p.1 = q.1 → p = q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    simp only at h
    subst h
    rw [eq_soleAtom tree one t x, eq_soleAtom tree one t x']
  exact (terminalAtomSigmaEquiv tree).symm.injective (key _ _ same)

/-- The gain terminal of a block in a branch. -/
def tallyGainTerminal (i : I) : TerminalComponent (Tr) :=
  terminalOfOriginalAtom (Tr) (tallyGainAtom wf noEmpty fixedTop regular pkg leaves nearS branch i)

/-- **Distinct blocks have distinct gain terminals.** -/
theorem tallyGainTerminal_injective :
    Function.Injective (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch) := by
  intro i i' same
  have one := tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty
  have atoms : tallyGainAtom wf noEmpty fixedTop regular pkg leaves nearS branch i =
      tallyGainAtom wf noEmpty fixedTop regular pkg leaves nearS branch i' := by
    exact oneAtom_terminalOfOriginalAtom_injective (Tr) one same
  by_contra different
  have indices : pkg.index i ≠ pkg.index i' := fun equal => different (pkg.index.injective equal)
  obtain ⟨entry, member, inEntry⟩ := tallyGainAtom_mem_block wf noEmpty fixedTop regular pkg leaves nearS branch i
  obtain ⟨entry', member', inEntry'⟩ := tallyGainAtom_mem_block wf noEmpty fixedTop regular pkg leaves nearS branch i'
  have apart := tally_block_pieces_disjoint pkg indices member member'
  rw [atoms] at inEntry
  exact Finset.disjoint_left.mp apart inEntry inEntry'

theorem tallyGainTerminal_of_near (i : I) (near : branch i = 0) :
    tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i =
      terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i) := by
  unfold tallyGainTerminal tallyGainAtom
  rw [ite_eq_left near]

theorem tallyGainTerminal_of_far (i : I) (far : branch i ≠ 0) :
    tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i =
      terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i) := by
  unfold tallyGainTerminal tallyGainAtom
  rw [ite_eq_right far]

/-- Every gain terminal is a `{3}` leaf. -/
theorem tallyGainTerminal_threeLeaf (i : I) :
    ThreeLeaf (Sp) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) := by
  by_cases near : branch i = 0
  · rw [tallyGainTerminal_of_near wf noEmpty fixedTop regular pkg leaves nearS branch i near]
    exact tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i
  · rw [tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch i near]
    exact (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.1

/-! ## The near predicate -/

/-- The near predicate of a block (`TallyNearStatement`). -/
def tallyNearPred (hd : 2 ≤ d) (he : 0 < epsilon) (i : I) :=
  Classical.choose ((Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular
    pkg.shapes pkg.blocks pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).2
    (tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i) hd epsilon he)

theorem tallyNearPred_causal (hd : 2 ≤ d) (he : 0 < epsilon) (i : I)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d) (t : TerminalComponent (Tr))
    (y : Definition73AllEdgeRealAssociatedVariables d (terminalData (Tr) t).incidence)
    (later : terminalEquivFin (Tr) (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg
      nearS i)) < terminalEquivFin (Tr) t) :
    tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed (update (Tr) d x t y) ↔
      tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x :=
  (Classical.choose_spec ((Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular
    pkg.shapes pkg.blocks pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).2
    (tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i) hd epsilon he)).1 fixed x t y later

theorem tallyNearPred_measurable (hd : 2 ≤ d) (he : 0 < epsilon) (i : I)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d) :
    MeasurableSet {y : Definition73AllEdgeRealAssociatedVariables d (terminalData (Tr) (terminalOfOriginalAtom (Tr)
        (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))).incidence |
      tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed
        (update (Tr) d x (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) y)} :=
  (Classical.choose_spec ((Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular
    pkg.shapes pkg.blocks pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).2
    (tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i) hd epsilon he)).2.1 fixed x

theorem tallyNearPred_support (hd : 2 ≤ d) (he : 0 < epsilon) (i : I)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d)
    (family : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, originalState (Tr) d fixed x ∈ (family atom).definition73RegularContactStateSet epsilon)
    (near : dist ((originalState (Tr) d fixed x).1 (data.incidence.portEdge (pkg.first i).port)).1
      ((originalState (Tr) d fixed x).1 (data.incidence.portEdge (pkg.second i).port)).1 ≤
        RawIncidence.nearThreshold d epsilon) :
    tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x :=
  (Classical.choose_spec ((Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular
    pkg.shapes pkg.blocks pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).2
    (tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i) hd epsilon he)).2.2.1
    fixed x family contact near

theorem tallyNearPred_bound (hd : 2 ≤ d) (he : 0 < epsilon) (i : I) (tau : PositiveLayerWidth)
    (smallLog : epsilon < Real.exp (-1))
    (small : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    {beta : ℝ} (betaNonneg : 0 ≤ beta) (Cv speed : ℝ) (cap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))).incidence.Definition73AtomBranchPresentationFamily)
    (centers : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))).incidence.Edge → Position d)
    (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData (Tr) (terminalOfOriginalAtom (Tr)
        (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))).incidence epsilon) *
      (∫⁻ y, localFactor (Tr) d fixed (terminalOfOriginalAtom (Tr)
            (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))
          (HardSphere.section14LeafFactor _ family tau epsilon beta centers radius speed)
          (update (Tr) d x (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) y) *
        ({x' | tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x'} :
          Set (Inputs (Tr) d)).indicator 1
          (update (Tr) d x (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) y)
        ∂sidedSpineTerminalKernel (Sp) d epsilon
          (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))
          (terminalFixedParameters (Tr) d fixed x
            (terminalOfOriginalAtom (Tr) (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)))) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) :=
  (Classical.choose_spec ((Classical.choose_spec (nearS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular
    pkg.shapes pkg.blocks pkg.record (pkg.index i) (pkg.first i) (pkg.second i) (pkg.notSame i))).2
    (tallyNearCreator_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS i) hd epsilon he)).2.2.2
    tau smallLog small betaNonneg Cv speed cap family centers radius fixed x

end TallyBranch

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
