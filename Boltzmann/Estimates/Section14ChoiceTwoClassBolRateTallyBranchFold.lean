module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranchFar

/-!
# The reverse integration of a branch of a tally spine (node B5, generic)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and (14.28), Section 9.2
Part 3 ((9.66)), Proposition 9.1, Definition 9.4(3).

For a gain package on a regular molecule without empty edges whose fixed ends
are top ends, and one near/far branch, `tally_branch_le` bounds the ordered
integral along the tally sided spine of any test dominated by `C` times the
product of the branch factors (`genericE` with the gain terminals
`tallyGainTerminal` and the gain indicators `tallyBranchInd`) and the projected
clock test, by `C * gainValue^{|I|} * mass^{|three|} * volume(domain)`: it is
`generic_branch_le` with the leaf certificates (`TallyLeafStatement`), the
single-atom leaf factories, the near statement at the single blocks of the
near gains and the far statement at the pair blocks of the far gains.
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

section TallyBranchFold

variable {data : MoleculeData} (wf : data.WellFormed)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (fixedTop : MixedFixedRootCompositionTopFixed.FixedEndsAreTop data) (regular : data.incidence.IsRegular)
  {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}
  {I : Type} [Fintype I] (pkg : Section14GainPackage data epsilon support I)
  (leaves : TallyLeafStatement) (nearS : TallyNearStatement) (farS : TallyFarPairStatement)
  (branch : I → Fin 2) (hd : 2 ≤ d) (he : 0 < epsilon)

set_option quotPrecheck false in
local notation "Tr" => Sigma.fst (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)
set_option quotPrecheck false in
local notation "Sp" => Sigma.snd (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)

/-- The gain indicator of a block in the branch. -/
def tallyBranchInd (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I) (x : Inputs (Tr) d) :
    ℝ≥0∞ :=
  if branch i = 0 then
    ({x' | tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x'} :
      Set (Inputs (Tr) d)).indicator 1 x
  else
    ({x' | tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x'} :
      Set (Inputs (Tr) d)).indicator 1 x

/-- The far steps of the branch. -/
def tallyFarStep (entry : Finset data.incidence.Atom × Finset data.incidence.Atom) : Prop :=
  ∃ i, branch i ≠ 0 ∧ entry = tallyPairEntry pkg i

/-- The word blocks of the branch. -/
def tallyBranchBlocks : List (WordBlock (TerminalComponent (Tr))) :=
  tallyBlocks data.incidence (terminalOfOriginalAtom (Tr)) (tallyFarStep pkg branch) pkg.tally.steps

include noEmpty in
theorem tallyBranchBlocks_steps :
    wordSteps (tallyBranchBlocks wf pkg branch) = ActualTerminalExecutionOrder.terminalExecutionOrder (Tr) := by
  unfold tallyBranchBlocks
  rw [wordSteps_tallyBlocks, ← sidedSpineAtoms_sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf,
    executionOrder_eq_map (Sp) noEmpty (baseSmall_sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)]

theorem tallyBranchInd_le (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I)
    (x : Inputs (Tr) d) :
    tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i x ≤ 1 := by
  unfold tallyBranchInd
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) x
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) x

/-- Two steps of the tally whose pieces share an atom are the same step. -/
theorem tally_entry_eq {first second : Finset data.incidence.Atom × Finset data.incidence.Atom}
    (firstMem : first ∈ pkg.tally.steps) (secondMem : second ∈ pkg.tally.steps) {a : data.incidence.Atom}
    (inFirst : a ∈ first.2) (inSecond : a ∈ second.2) : first = second := by
  by_contra different
  have pairwise := RawIncidence.q1217_run_pairwise_disjoint pkg.tally.toproposition1217Run
  haveI : Std.Symm (fun s t : Finset data.incidence.Atom × Finset data.incidence.Atom => Disjoint s.2 t.2) :=
    ⟨fun _ _ h => h.symm⟩
  exact Finset.disjoint_left.mp (pairwise.forall firstMem secondMem different) inFirst inSecond

/-- A gain terminal in a single block is a near gain. -/
theorem tallyBranch_single_near (i : I)
    (single : WordBlock.single (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) ∈
      tallyBranchBlocks wf pkg branch) :
    branch i = 0 := by
  by_contra far
  obtain ⟨entry, inSteps, a, inStep, same, notPair⟩ := mem_tallyBlocks_single data.incidence
    (terminalOfOriginalAtom (Tr)) (tallyFarStep pkg branch) pkg.tally.steps _ single
  have one := tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty
  rw [tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch i far] at same
  have atom := oneAtom_terminalOfOriginalAtom_injective (Tr) one same
  have inPiece : a ∈ entry.2 := by
    rw [← (stepAtoms_spec data.incidence (pkg.peel entry inSteps)).2.1]
    exact List.mem_toFinset.mpr inStep
  have inPair : a ∈ (tallyPairEntry pkg i).2 := by
    rw [← (stepAtoms_spec data.incidence (pkg.peel _ (tallyPairEntry_mem pkg i))).2.1,
      (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1, ← atom]
    simp
  have equal := tally_entry_eq pkg inSteps (tallyPairEntry_mem pkg i) inPiece inPair
  subst equal
  exact notPair _ _ (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1 ⟨i, far, rfl⟩

/-- A pair block is the far step of a far block: its first step is the gain
terminal and its second step the far second atom. -/
theorem tallyBranch_pair (a b : TerminalComponent (Tr))
    (pair : WordBlock.pair a b ∈ tallyBranchBlocks wf pkg branch) :
    ∃ i, branch i ≠ 0 ∧ tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i = a ∧
      b = terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i) := by
  obtain ⟨entry, _, ⟨i, far, rfl⟩, a', b', listed, sameA, sameB⟩ := mem_tallyBlocks_pair data.incidence
    (terminalOfOriginalAtom (Tr)) (tallyFarStep pkg branch) pkg.tally.steps a b pair
  rw [(tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1] at listed
  simp only [List.cons.injEq, and_true] at listed
  obtain ⟨firstEq, secondEq⟩ := listed
  refine ⟨i, far, ?_, ?_⟩
  · rw [tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch i far, sameA, firstEq]
  · rw [sameB, secondEq]

/-- The gain indicators are causal. -/
theorem tallyBranchInd_causal (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I)
    (x : Inputs (Tr) d) (t : TerminalComponent (Tr))
    (y : Definition73AllEdgeRealAssociatedVariables d (terminalData (Tr) t).incidence)
    (later : terminalEquivFin (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) <
      terminalEquivFin (Tr) t) :
    tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i (update (Tr) d x t y) =
      tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i x := by
  unfold tallyBranchInd
  split_ifs with near
  · rw [tallyGainTerminal_of_near wf noEmpty fixedTop regular pkg leaves nearS branch i near] at later
    have same := tallyNearPred_causal wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x t y later
    simp only [Set.indicator, Set.mem_ofPred_eq, same, Pi.one_apply]
  · rw [tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch i near] at later
    have same := tallyFarPred_causal wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x t y later.le
    simp only [Set.indicator, Set.mem_ofPred_eq, same, Pi.one_apply]

/-- The gain indicators are measurable in the replacement of their gain
terminal. -/
theorem tallyBranchInd_measurable (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I)
    (x : Inputs (Tr) d) :
    Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)).incidence =>
      tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i
        (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y)) := by
  by_cases near : branch i = 0
  · have gain := tallyGainTerminal_of_near wf noEmpty fixedTop regular pkg leaves nearS branch i near
    have measurableSet := tallyNearPred_measurable wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x
    unfold tallyBranchInd
    simp only [ite_eq_left near]
    rw [gain]
    have equal : (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData (Tr) (terminalOfOriginalAtom (Tr)
          (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i))).incidence =>
        ({x' | tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x'} :
          Set (Inputs (Tr) d)).indicator (1 : Inputs (Tr) d → ℝ≥0∞) (update (Tr) d x (terminalOfOriginalAtom (Tr)
            (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) y)) =
        ({y | tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed
          (update (Tr) d x (terminalOfOriginalAtom (Tr)
            (tallyNearCreator wf noEmpty fixedTop regular pkg nearS i)) y)}).indicator
          (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [equal]
    exact measurable_const.indicator measurableSet
  · have constant (y : Definition73AllEdgeRealAssociatedVariables d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)).incidence) :
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y) =
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i x := by
      unfold tallyBranchInd
      simp only [ite_eq_right near]
      have same := tallyFarPred_causal wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x
        (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y
        (by rw [tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch i near])
      simp only [Set.indicator, Set.mem_ofPred_eq, same, Pi.one_apply]
    simp_rw [constant]
    exact measurable_const

/-- **A single block at a gain terminal pays the near gain.** -/
theorem tallyBranch_singleGain (tau : PositiveLayerWidth) (smallLog : epsilon < Real.exp (-1))
    (smallNear : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    {beta : ℝ} (betaNonneg : 0 ≤ beta) (Cv speed : ℝ) (cap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Definition73AtomBranchPresentationFamily)
    (centers : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Edge → Position d)
    (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I)
    (single : WordBlock.single (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) ∈
      tallyBranchBlocks wf pkg branch) (x : Inputs (Tr) d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)).incidence epsilon) *
      (∫⁻ y, localFactor (Tr) d fixed (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)
          (HardSphere.section14LeafFactor _ (family (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS
            branch i)) tau epsilon beta (centers (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS
            branch i)) radius speed)
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y) *
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y)
        ∂sidedSpineTerminalKernel (Sp) d epsilon (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)
          (terminalFixedParameters (Tr) d fixed x
            (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i))) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have near := tallyBranch_single_near wf noEmpty fixedTop regular pkg leaves nearS branch i single
  have gain := tallyGainTerminal_of_near wf noEmpty fixedTop regular pkg leaves nearS branch i near
  have indicator (x' : Inputs (Tr) d) :
      tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i x' =
        ({x' | tallyNearPred wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x'} :
          Set (Inputs (Tr) d)).indicator 1 x' := by
    unfold tallyBranchInd
    rw [ite_eq_left near]
  simp_rw [indicator]
  generalize tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i = t at gain ⊢
  subst gain
  exact tallyNearPred_bound wf noEmpty fixedTop regular pkg leaves nearS hd he i tau smallLog smallNear betaNonneg Cv
    speed cap (family _) (centers _) radius fixed x

/-- **A pair block at a gain terminal pays the far gain.** -/
theorem tallyBranch_pairGain (tau : PositiveLayerWidth) {T : ℝ}
    (smallTube : epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T)
    (window : max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {beta : ℝ} (betaNonneg : 0 ≤ beta) (Cv speed : ℝ) (cap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Definition73AtomBranchPresentationFamily)
    (centers : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Edge → Position d)
    (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I) (b : TerminalComponent (Tr))
    (pair : WordBlock.pair (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) b ∈
      tallyBranchBlocks wf pkg branch) (x : Inputs (Tr) d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)).incidence epsilon) *
      (∫⁻ y, localFactor (Tr) d fixed (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)
          (HardSphere.section14LeafFactor _ (family (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS
            branch i)) tau epsilon beta (centers (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS
            branch i)) radius speed)
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y) *
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData (Tr) b).incidence epsilon) *
          ∫⁻ y', localFactor (Tr) d fixed b
              (HardSphere.section14LeafFactor _ (family b) tau epsilon beta (centers b) radius speed)
              (update (Tr) d (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)
                y) b y')
            ∂sidedSpineTerminalKernel (Sp) d epsilon b
              (terminalFixedParameters (Tr) d fixed
                (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i) y) b))
        ∂sidedSpineTerminalKernel (Sp) d epsilon (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i)
          (terminalFixedParameters (Tr) d fixed x
            (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch i))) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  obtain ⟨k, farK, gainK, secondK⟩ := tallyBranch_pair wf noEmpty fixedTop regular pkg leaves nearS branch _ b pair
  have same := tallyGainTerminal_injective wf noEmpty fixedTop regular pkg leaves nearS branch gainK
  subst same
  have gain := tallyGainTerminal_of_far wf noEmpty fixedTop regular pkg leaves nearS branch k farK
  have indicator (x' : Inputs (Tr) d) :
      tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed k x' =
        ({x' | tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he k fixed x'} :
          Set (Inputs (Tr) d)).indicator 1 x' := by
    unfold tallyBranchInd
    rw [ite_eq_right farK]
  by_cases far : tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he k fixed x
  · have one (y : Definition73AllEdgeRealAssociatedVariables d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k)).incidence) :
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed k
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k) y) = 1 := by
      rw [indicator]
      have stays := tallyFarPred_causal wf noEmpty fixedTop regular pkg leaves farS hd he k fixed x
        (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k) y (by rw [gain])
      simp only [Set.indicator, Set.mem_ofPred_eq, stays.mpr far, ite_true, Pi.one_apply]
    simp_rw [one, mul_one]
    generalize tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k = t at gain ⊢
    subst gain secondK
    exact tallyFarPred_bound wf noEmpty fixedTop regular pkg leaves farS hd he k tau smallTube window betaNonneg Cv
      speed cap (family _) (centers _) (family _) (centers _) radius fixed x far
  · have zero (y : Definition73AllEdgeRealAssociatedVariables d
        (terminalData (Tr) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k)).incidence) :
        tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed k
          (update (Tr) d x (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k) y) = 0 := by
      rw [indicator]
      have stays := tallyFarPred_causal wf noEmpty fixedTop regular pkg leaves farS hd he k fixed x
        (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch k) y (by rw [gain])
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rw [ite_eq_right (fun holds => far (stays.mp holds))]
    simp_rw [zero, mul_zero, zero_mul, lintegral_zero, mul_zero]
    exact bot_le

/-- **On the branch region the gain indicators are `1`:** the near and far
support clauses, on a support of regular-contact states. -/
theorem tallyBranchInd_one (family : data.incidence.Definition73AtomBranchPresentationFamily)
    (contactSupport : ∀ z ∈ support, ∀ atom, z ∈ (family atom).definition73RegularContactStateSet epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (i : I) (x : Inputs (Tr) d)
    (region : originalState (Tr) d fixed x ∈ pkg.caseRegion branch) :
    tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed i x = 1 := by
  have contact := contactSupport _ region.1
  have side := region.2 i
  unfold tallyBranchInd
  split_ifs with near
  · rw [near] at side
    have holds := tallyNearPred_support wf noEmpty fixedTop regular pkg leaves nearS hd he i fixed x family contact
      side
    simp only [Set.indicator, Set.mem_ofPred_eq, holds, ite_true, Pi.one_apply]
  · rw [Fin.eq_one_of_ne_zero _ near] at side
    have far := tallyFarPorts_far wf noEmpty fixedTop regular pkg leaves i _ region.1 side
    have holds := tallyFarPred_support wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x family contact far
    simp only [Set.indicator, Set.mem_ofPred_eq, holds, ite_true, Pi.one_apply]

/-- **The reverse integration of a branch of a tally spine** (`generic_branch_le`
with the tally leaves, the near gains at the single blocks and the far gains at
the pair blocks). -/
theorem tally_branch_le (tau : PositiveLayerWidth) {T : ℝ} (smallLog : epsilon < Real.exp (-1))
    (smallNear : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    (smallTube : epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T)
    (window : max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {beta : ℝ} (betaPositive : 0 < beta) (Cv speed : ℝ) (cap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Definition73AtomBranchPresentationFamily)
    (centers : (t : TerminalComponent (Tr)) → (terminalData (Tr) t).incidence.Edge → Position d)
    (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (domain : Set (↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ genericThree (Sp) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch)).image
        (originalAtomEquiv (Tr) (tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty))) → ℝ))
    (measurableDomain : MeasurableSet domain)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (dominated : ∀ x : Inputs (Tr) d, G (originalState (Tr) d fixed x) ≤
      C * (((wordSteps (tallyBranchBlocks wf pkg branch)).map (fun t => genericE fixed
          (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch)
          (tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed)
          (fun t => HardSphere.section14LeafFactor _ (family t) tau epsilon beta (centers t) radius speed) t x)).prod *
        clockMask (originalAtomEquiv (Tr) (tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty))
          (Finset.univ \ genericThree (Sp) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch))
          domain
          (wordClock (Tr) d (soleAtom (Tr) (tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty)) x)))
    (inputs : Inputs (Tr) d) :
    orderedIntegral (Tr) d id epsilon (sidedSpineTerminalKernel (Sp) d epsilon) fixed
        (ActualTerminalExecutionOrder.terminalExecutionOrder (Tr)) G inputs ≤
      C * (ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) ^ Fintype.card I *
        (collisionLocalizationMass (beta / 8) d ^
          (genericThree (Sp) (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch)).card *
          volume domain)) := by
  have one := tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty
  have classify := tally_terminal_leaf wf pkg.tally pkg.start pkg.peel leaves noEmpty fixedTop regular pkg.shapes
  have dPositive : 0 < d := by omega
  refine generic_branch_le (Sp) fixed (tallyGainTerminal wf noEmpty fixedTop regular pkg leaves nearS branch)
    (tallyBranchInd wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed) one classify
    (fun t => HardSphere.section14LeafFactor _ (family t) tau epsilon beta (centers t) radius speed)
    (fun t => HardSphere.measurable_section14LeafFactor _ (family t) tau epsilon beta (centers t) radius speed)
    ?_ (collisionLocalizationMass (beta / 8) d) (collisionLocalizationMass_ne_top (by positivity)) ?_ ?_ ?_
    (tallyGainTerminal_injective wf noEmpty fixedTop regular pkg leaves nearS branch)
    (tallyGainTerminal_threeLeaf wf noEmpty fixedTop regular pkg leaves nearS branch)
    (tallyBranchInd_le wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed)
    (tallyBranchInd_causal wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed)
    (tallyBranchInd_measurable wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he fixed)
    (ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)))
    ENNReal.ofReal_ne_top (tallyBranchBlocks wf pkg branch) (tallyBranchBlocks_steps wf noEmpty pkg branch)
    ?_ ?_ ?_ domain measurableDomain G C finiteC dominated inputs
  · intro t y
    unfold HardSphere.section14LeafFactor
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_le_self' (fun _ _ => zero_le_one) y))
  · intro t fp
    rcases classify t with three | two
    · exact (threeLeaf_facts (Sp) t three (soleAtom (Tr) one t) hd he).1 fp
    · exact (twoLeaf_facts (Sp) t two dPositive he).1 fp
  · intro t three fp G' measurableG
    exact (threeLeaf_facts (Sp) t three (soleAtom (Tr) one t) hd he).2 (family t) tau beta (centers t) radius speed
      G' measurableG fp
  · intro t two fp
    exact (twoLeaf_facts (Sp) t two dPositive he).2 (family t) tau beta (centers t) radius speed fp
  · intro i single x
    exact tallyBranch_singleGain wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he tau smallLog smallNear
      betaPositive.le Cv speed cap family centers radius fixed i single x
  · intro a b pair
    obtain ⟨i, _, gain, second⟩ := tallyBranch_pair wf noEmpty fixedTop regular pkg leaves nearS branch a b pair
    refine ⟨⟨i, gain⟩, ?_⟩
    rw [second]
    exact (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.2
  · intro i b pair x
    exact tallyBranch_pairGain wf noEmpty fixedTop regular pkg leaves nearS farS branch hd he tau smallTube window
      betaPositive.le Cv speed cap family centers radius fixed i b pair x

end TallyBranchFold

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
