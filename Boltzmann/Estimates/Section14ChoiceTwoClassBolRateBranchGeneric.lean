module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateClassify
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWordMeasurable
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeaves

/-!
# The reverse integration of a gain branch of a sided spine (node B5, generic)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and (14.28), Section 9.2
Part 3 ((9.66)), Proposition 9.1, Proposition 9.8.

`generic_branch_le`: for ANY sided spine whose terminals are one-atom `{3}`
or `{2}` leaves, with one gain terminal `g i` (a `{3}` leaf) per gain block
`i`, every gain terminal being either a single block (paid by `singleGain`)
or the first step of a pair block whose second step is a `{2}` leaf (paid by
`pairGain`), the ordered integral of a test dominated by `C` times the
product of the factors `genericE` (a local leaf factor times, at the gain
terminal of block `i`, the indicator `ind i`) and the projected clock test is
at most `C * gainValue^{|I|} * mass^{|three|} * volume(domain)`.

The retained clocks `genericThree` are the `{3}` leaves that are not gain
terminals: each integrates its clock against the clock test with cost `mass`.
A `{2}` leaf costs `1`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory ProbabilityTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Generic

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree)
  {d : ℕ} (fixed : Definition73FixedPhaseConfiguration d data.incidence) {I : Type} [Fintype I]
  (g : I → TerminalComponent tree) (ind : I → Inputs tree d → ℝ≥0∞)

/-- The extra indicator: block `i`'s indicator at its gain terminal, `1`
elsewhere. -/
def genericExtra (t : TerminalComponent tree) (x : Inputs tree d) : ℝ≥0∞ :=
  if h : ∃ i, g i = t then ind (Classical.choose h) x else 1

/-- The factor of a terminal: its local leaf factor times its extra indicator. -/
def genericE (leaf : (t : TerminalComponent tree) →
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (t : TerminalComponent tree) (x : Inputs tree d) : ℝ≥0∞ :=
  localFactor tree d fixed t (leaf t) x * genericExtra g ind t x

/-- The retained clocks: the `{3}` leaves that are not gain terminals. -/
def genericThree : Finset (TerminalComponent tree) :=
  (Finset.univ.filter fun t => ThreeLeaf spine t) \ Finset.univ.image g

/-- The cost of a block step: `gainValue` at a gain terminal, `1` elsewhere. -/
def genericB (gainValue : ℝ≥0∞) (t : TerminalComponent tree) : ℝ≥0∞ :=
  if ∃ i, g i = t then gainValue else 1

theorem genericExtra_gain (injective : Function.Injective g) (i : I) (x : Inputs tree d) :
    genericExtra g ind (g i) x = ind i x := by
  have exists_i : ∃ k, g k = g i := ⟨i, rfl⟩
  unfold genericExtra
  rw [dite_eq_left exists_i]
  congr 1
  exact injective (Classical.choose_spec exists_i)

theorem genericExtra_not_gain (t : TerminalComponent tree) (notGain : ¬ ∃ i, g i = t) (x : Inputs tree d) :
    genericExtra g ind t x = 1 := by
  unfold genericExtra
  rw [dite_eq_right notGain]

/-- **The reverse integration of a gain branch.** -/
theorem generic_branch_le {epsilon : ℝ}
    (one : ∀ t, (terminalData tree t).incidence.atomCount = 1)
    (classify : ∀ t, ThreeLeaf spine t ∨ TwoLeaf spine t)
    (leaf : (t : TerminalComponent tree) →
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (leafMeasurable : ∀ t, Measurable (leaf t)) (leafFinite : ∀ t y, leaf t y ≠ ⊤)
    (mass : ℝ≥0∞) (finiteMass : mass ≠ ⊤)
    (readback : ∀ t (fp : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence),
      ∀ᵐ y ∂sidedSpineTerminalKernel spine d epsilon t fp,
        definition73RestrictFixedPhase d (terminalData tree t).incidence y.1 = fp)
    (threeClock : ∀ t, ThreeLeaf spine t → ∀ (fp : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence)
      (G : ℝ → ℝ≥0∞), Measurable G →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ y, G (y.2 (soleAtom tree one t)) * leaf t y ∂sidedSpineTerminalKernel spine d epsilon t fp) ≤
        (∫⁻ s : ℝ, G s ∂volume) * mass)
    (twoUnit : ∀ t, TwoLeaf spine t → ∀ (fp : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence),
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ y, leaf t y ∂sidedSpineTerminalKernel spine d epsilon t fp) ≤ 1)
    (injective : Function.Injective g) (gainThree : ∀ i, ThreeLeaf spine (g i))
    (indLe : ∀ i x, ind i x ≤ 1)
    (indCausal : ∀ i x (t : TerminalComponent tree)
      (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence),
      terminalEquivFin tree (g i) < terminalEquivFin tree t → ind i (update tree d x t y) = ind i x)
    (indMeasurable : ∀ i x, Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree (g i)).incidence => ind i (update tree d x (g i) y)))
    (gainValue : ℝ≥0∞) (finiteGain : gainValue ≠ ⊤)
    (blocks : List (WordBlock (TerminalComponent tree)))
    (steps : wordSteps blocks = ActualTerminalExecutionOrder.terminalExecutionOrder tree)
    (singleGain : ∀ i, WordBlock.single (g i) ∈ blocks → ∀ x : Inputs tree d,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree (g i)).incidence epsilon) *
        (∫⁻ y, localFactor tree d fixed (g i) (leaf (g i)) (update tree d x (g i) y) *
            ind i (update tree d x (g i) y)
          ∂sidedSpineTerminalKernel spine d epsilon (g i) (terminalFixedParameters tree d fixed x (g i))) ≤
        gainValue)
    (pairShape : ∀ a b, WordBlock.pair a b ∈ blocks → (∃ i, g i = a) ∧ TwoLeaf spine b)
    (pairGain : ∀ i b, WordBlock.pair (g i) b ∈ blocks → ∀ x : Inputs tree d,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree (g i)).incidence epsilon) *
        (∫⁻ y, localFactor tree d fixed (g i) (leaf (g i)) (update tree d x (g i) y) *
            ind i (update tree d x (g i) y) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree b).incidence epsilon) *
            ∫⁻ y', localFactor tree d fixed b (leaf b) (update tree d (update tree d x (g i) y) b y')
              ∂sidedSpineTerminalKernel spine d epsilon b
                (terminalFixedParameters tree d fixed (update tree d x (g i) y) b))
          ∂sidedSpineTerminalKernel spine d epsilon (g i) (terminalFixedParameters tree d fixed x (g i))) ≤
        gainValue)
    (domain : Set (↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ genericThree spine g).image (originalAtomEquiv tree one)) → ℝ))
    (measurableDomain : MeasurableSet domain)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (dominated : ∀ x : Inputs tree d, G (originalState tree d fixed x) ≤
      C * (((wordSteps blocks).map (fun t => genericE fixed g ind leaf t x)).prod *
        clockMask (originalAtomEquiv tree one) (Finset.univ \ genericThree spine g) domain
          (wordClock tree d (soleAtom tree one) x)))
    (inputs : Inputs tree d) :
    orderedIntegral tree d id epsilon (sidedSpineTerminalKernel spine d epsilon) fixed
        (ActualTerminalExecutionOrder.terminalExecutionOrder tree) G inputs ≤
      C * (gainValue ^ Fintype.card I * (mass ^ (genericThree spine g).card * volume domain)) := by
  let three := genericThree spine g
  let B := genericB g gainValue
  have notThreeOfTwo (t : TerminalComponent tree) (two : TwoLeaf spine t) : t ∉ three := by
    intro member
    exact threeLeaf_not_twoLeaf spine t (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2 two
  have notGainOfTwo (t : TerminalComponent tree) (two : TwoLeaf spine t) : ¬ ∃ i, g i = t := by
    rintro ⟨i, rfl⟩
    exact threeLeaf_not_twoLeaf spine (g i) (gainThree i) two
  have gainNotThree (i : I) : g i ∉ three := fun member =>
    (Finset.mem_sdiff.mp member).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  -- the factors at a gain terminal and elsewhere
  have eGain (i : I) (x : Inputs tree d) :
      genericE fixed g ind leaf (g i) x = localFactor tree d fixed (g i) (leaf (g i)) x * ind i x := by
    unfold genericE
    rw [genericExtra_gain g ind injective]
  have eNotGain (t : TerminalComponent tree) (notGain : ¬ ∃ i, g i = t) (x : Inputs tree d) :
      genericE fixed g ind leaf t x = localFactor tree d fixed t (leaf t) x := by
    unfold genericE
    rw [genericExtra_not_gain g ind t notGain, mul_one]
  have finite (t : TerminalComponent tree) (x : Inputs tree d) : genericE fixed g ind leaf t x ≠ ⊤ := by
    unfold genericE genericExtra
    apply ENNReal.mul_ne_top (leafFinite t _)
    split_ifs with gain
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (indLe _ x)
    · exact ENNReal.one_ne_top
  have measurableE (t : TerminalComponent tree) (x : Inputs tree d) :
      Measurable (fun y => genericE fixed g ind leaf t (update tree d x t y)) := by
    by_cases gain : ∃ i, g i = t
    · obtain ⟨i, rfl⟩ := gain
      simp_rw [eGain i]
      exact (measurable_localFactor_update tree d fixed x (g i) (leaf (g i)) (leafMeasurable _)).mul
        (indMeasurable i x)
    · simp_rw [eNotGain t gain]
      exact measurable_localFactor_update tree d fixed x t (leaf t) (leafMeasurable _)
  have causal (t other : TerminalComponent tree) (before : terminalEquivFin tree t < terminalEquivFin tree other)
      (x : Inputs tree d) (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree other).incidence) :
      genericE fixed g ind leaf t (update tree d x other y) = genericE fixed g ind leaf t x := by
    by_cases gain : ∃ i, g i = t
    · obtain ⟨i, rfl⟩ := gain
      rw [eGain i, eGain i, localFactor_update_later tree d fixed before, indCausal i x other y before]
    · rw [eNotGain t gain, eNotGain t gain, localFactor_update_later tree d fixed before]
  -- the leaf integrals of local factors
  have leafIntegral (t : TerminalComponent tree) (x : Inputs tree d)
      (F : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞) :
      (∫⁻ y, F y * localFactor tree d fixed t (leaf t) (update tree d x t y)
        ∂sidedSpineTerminalKernel spine d epsilon t (terminalFixedParameters tree d fixed x t)) =
        ∫⁻ y, F y * leaf t y ∂sidedSpineTerminalKernel spine d epsilon t (terminalFixedParameters tree d fixed x t) :=
    lintegral_localFactor_update_self tree d fixed t (leaf t) x _ (readback t _) F
  -- the fold
  have bound := ordered_word_le tree d fixed epsilon (sidedSpineTerminalKernel spine d epsilon)
    (genericE fixed g ind leaf) finite measurableE causal (soleAtom tree one) three mass finiteMass B
    (fun t => by unfold B genericB; split_ifs <;> simp [finiteGain])
    (fun t member => by
      unfold B genericB
      rw [ite_eq_right]
      rintro ⟨i, rfl⟩
      exact gainNotThree i member)
    blocks steps
    (fun t single notThree x => by
      by_cases gain : ∃ i, g i = t
      · obtain ⟨i, rfl⟩ := gain
        have value : B (g i) = gainValue := by unfold B genericB; rw [ite_eq_left ⟨i, rfl⟩]
        rw [value]
        simp_rw [eGain i]
        exact singleGain i single x
      · have notThreeLeaf : ¬ ThreeLeaf spine t := by
          intro three'
          exact notThree (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, three'⟩,
            fun member => by
              obtain ⟨i, _, same⟩ := Finset.mem_image.mp member
              exact gain ⟨i, same⟩⟩)
        have two := (classify t).resolve_left notThreeLeaf
        have value : B t = 1 := by unfold B genericB; rw [ite_eq_right gain]
        rw [value]
        simp_rw [eNotGain t gain]
        have integral := leafIntegral t x (fun _ => 1)
        simp only [one_mul] at integral
        rw [integral]
        exact twoUnit t two _)
    (fun t member x G measurableG => by
      have gain : ¬ ∃ i, g i = t := by
        rintro ⟨i, rfl⟩
        exact gainNotThree i member
      have three' : ThreeLeaf spine t := (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2
      simp_rw [eNotGain t gain]
      rw [leafIntegral t x (fun y => G (y.2 (soleAtom tree one t)))]
      exact threeClock t three' _ G measurableG)
    (fun a b member => by
      obtain ⟨⟨i, rfl⟩, two⟩ := pairShape a b member
      exact ⟨gainNotThree i, notThreeOfTwo b two⟩)
    (fun a b member x => by
      obtain ⟨⟨i, rfl⟩, two⟩ := pairShape _ b member
      have gain := notGainOfTwo b two
      simp_rw [eGain i]
      haveI : IsSFiniteKernel (sidedSpineTerminalKernel spine d epsilon b) :=
        isSFiniteKernel_terminalLeafKernel tree _ d epsilon b
      have inner : Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree (g i)).incidence =>
          ∫⁻ y', genericE fixed g ind leaf b (update tree d (update tree d x (g i) y) b y')
            ∂sidedSpineTerminalKernel spine d epsilon b
              (terminalFixedParameters tree d fixed (update tree d x (g i) y) b)) := by
        simp_rw [eNotGain b gain]
        exact measurable_pair_inner tree d fixed x (g i) b _ (leaf b) (leafMeasurable b)
      exact ((measurable_localFactor_update tree d fixed x (g i) (leaf (g i)) (leafMeasurable _)).mul
        (indMeasurable i x)).mul (measurable_const.mul inner))
    (fun a b member x => by
      obtain ⟨⟨i, rfl⟩, two⟩ := pairShape _ b member
      have gain := notGainOfTwo b two
      have valueA : B (g i) = gainValue := by unfold B genericB; rw [ite_eq_left ⟨i, rfl⟩]
      have valueB : B b = 1 := by unfold B genericB; rw [ite_eq_right gain]
      rw [valueA, valueB, mul_one]
      simp_rw [eGain i, eNotGain b gain]
      exact pairGain i b member x)
    (clockMask (originalAtomEquiv tree one) (Finset.univ \ three) domain)
    (measurable_clockMask _ _ measurableDomain)
    (by
      have depends := depends_clockMask (originalAtomEquiv tree one) (Finset.univ \ three) domain
      rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ three)] at depends)
    G C finiteC dominated inputs
  -- the products and the clock marginal
  have stepsUniv : (wordSteps blocks).toFinset = Finset.univ := by
    rw [steps]
    exact Finset.eq_univ_of_forall fun t =>
      List.mem_toFinset.mpr (ActualTerminalExecutionOrder.mem_terminalExecutionOrder tree t)
  have nodup : (wordSteps blocks).Nodup := by
    rw [steps]; exact ActualTerminalExecutionOrder.nodup_terminalExecutionOrder tree
  have product : ((wordSteps blocks).map B).prod = gainValue ^ Fintype.card I := by
    rw [← List.prod_toFinset _ nodup, stepsUniv]
    let gainSet := Finset.univ.image g
    rw [← Finset.prod_mul_prod_compl gainSet]
    have outside : ∏ t ∈ gainSetᶜ, B t = 1 := by
      apply Finset.prod_eq_one
      intro t member
      unfold B genericB
      rw [ite_eq_right]
      rintro ⟨i, same⟩
      exact (Finset.mem_compl.mp member) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, same⟩)
    rw [outside, mul_one, Finset.prod_image (fun i _ j _ same => injective same)]
    have each (i : I) : B (g i) = gainValue := by unfold B genericB; rw [ite_eq_left ⟨i, rfl⟩]
    rw [Finset.prod_congr rfl (fun i _ => each i), Finset.prod_const, Finset.card_univ]
  have threeEq : (wordSteps blocks).toFinset ∩ three = three := by
    rw [stepsUniv, Finset.univ_inter]
  have marginal := lmarginal_clockMask (originalAtomEquiv tree one) (Finset.univ \ three) measurableDomain
    (wordClock tree d (soleAtom tree one) inputs)
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ three)] at marginal
  simp only [threeEq] at bound
  rw [product, marginal] at bound
  exact bound

end Generic

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
