module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranch

/-!
# The far steps of a branch of a tally spine (node B5, generic)

Locked arXiv:2408.07818v3, Definition 9.4(3b) ((9.47)), Section 14.3 Point 5.

The far step of a gain block is executed in its peel order
`[tallyFarFirst, tallyFarSecond]`; its fixed ports in that order are the
recorded pair's ports, possibly swapped (`tallyFarFirstPort`,
`tallyFarSecondPort`). On the support of the package the far case of the
block's references is the far case of these ports (`tallyFarPorts_far`). The
far predicate is that of `TallyFarPairStatement` (`tallyFarPred`).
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

section TallyBranchFar

variable {data : MoleculeData} (wf : data.WellFormed)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (fixedTop : MixedFixedRootCompositionTopFixed.FixedEndsAreTop data) (regular : data.incidence.IsRegular)
  {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}
  {I : Type} [Fintype I] (pkg : Section14GainPackage data epsilon support I)
  (leaves : TallyLeafStatement) (farS : TallyFarPairStatement)

set_option quotPrecheck false in
local notation "Tr" => Sigma.fst (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)
set_option quotPrecheck false in
local notation "Sp" => Sigma.snd (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf)

/-- The two atoms of the far step, in peel order, are the recorded pair. -/
theorem tallyFarAtoms_cases (i : I) :
    (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).firstAtom ∧
        tallyFarSecond wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).secondAtom) ∨
      (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).secondAtom ∧
        tallyFarSecond wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).firstAtom) := by
  have spec := stepAtoms_spec data.incidence (pkg.peel _ (tallyPairEntry_mem pkg i))
  rw [(tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1] at spec
  obtain ⟨nodup, finset, _⟩ := spec
  have different : tallyFarFirst wf noEmpty fixedTop regular pkg leaves i ≠
      tallyFarSecond wf noEmpty fixedTop regular pkg leaves i := by
    simpa only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_true] using nodup
  have firstMem : tallyFarFirst wf noEmpty fixedTop regular pkg leaves i ∈
      ({(pkg.pairs i).firstAtom, (pkg.pairs i).secondAtom} : Finset _) := by
    change _ ∈ (tallyPairEntry pkg i).2
    rw [← finset]; simp
  have secondMem : tallyFarSecond wf noEmpty fixedTop regular pkg leaves i ∈
      ({(pkg.pairs i).firstAtom, (pkg.pairs i).secondAtom} : Finset _) := by
    change _ ∈ (tallyPairEntry pkg i).2
    rw [← finset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at firstMem secondMem
  rcases firstMem with first | first <;> rcases secondMem with second | second
  · exact absurd (first.trans second.symm) different
  · exact Or.inl ⟨first, second⟩
  · exact Or.inr ⟨first, second⟩
  · exact absurd (first.trans second.symm) different

/-- The fixed port of the far first atom. -/
def tallyFarFirstPort (i : I) : data.incidence.Port :=
  if tallyFarFirst wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).firstAtom
  then (pkg.pairs i).firstFixed else (pkg.pairs i).secondFixed

/-- The fixed port of the far second atom. -/
def tallyFarSecondPort (i : I) : data.incidence.Port :=
  if tallyFarFirst wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).firstAtom
  then (pkg.pairs i).secondFixed else (pkg.pairs i).firstFixed

theorem tallyFarPorts_spec (i : I) :
    data.incidence.portAtom (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i) =
        tallyFarFirst wf noEmpty fixedTop regular pkg leaves i ∧
      data.incidence.portForm (tallyPairEntry pkg i).1 (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i) =
        .nonemptyEnd .fixed ∧
      data.incidence.portAtom (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i) =
        tallyFarSecond wf noEmpty fixedTop regular pkg leaves i ∧
      data.incidence.portForm (tallyPairEntry pkg i).1 (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i) =
        .nonemptyEnd .fixed := by
  have different := (pkg.pairs i).different
  unfold tallyFarFirstPort tallyFarSecondPort
  rcases tallyFarAtoms_cases wf noEmpty fixedTop regular pkg leaves i with ⟨first, second⟩ | ⟨first, second⟩
  · simp only [ite_eq_left first]
    rw [first, second]
    exact ⟨(pkg.pairs i).firstOwner, (pkg.pairs i).firstForm, (pkg.pairs i).secondOwner,
      (pkg.pairs i).secondForm⟩
  · have notFirst : ¬ tallyFarFirst wf noEmpty fixedTop regular pkg leaves i = (pkg.pairs i).firstAtom := by
      rw [first]; exact fun same => different same.symm
    simp only [ite_eq_right notFirst]
    rw [first, second]
    exact ⟨(pkg.pairs i).secondOwner, (pkg.pairs i).secondForm, (pkg.pairs i).firstOwner,
      (pkg.pairs i).firstForm⟩

/-- **On the support, the far case of the references is the far case of the
far ports.** -/
theorem tallyFarPorts_far (i : I) (z : Definition94Variables d data.incidence) (inside : z ∈ support)
    (far : RawIncidence.nearThreshold d epsilon <
      dist (z.1 (data.incidence.portEdge (pkg.first i).port)).1 (z.1 (data.incidence.portEdge (pkg.second i).port)).1) :
    RawIncidence.nearThreshold d epsilon <
      dist (z.1 (data.incidence.portEdge (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i))).1
        (z.1 (data.incidence.portEdge (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i))).1 := by
  have firstPhase := (pkg.pairs i).firstPhase z inside
  have secondPhase := (pkg.pairs i).secondPhase z inside
  unfold tallyFarFirstPort tallyFarSecondPort
  split_ifs
  · rw [firstPhase, secondPhase]; exact far
  · rw [firstPhase, secondPhase, dist_comm]; exact far

/-- The far predicate of a block (`TallyFarPairStatement`). -/
def tallyFarPred (hd : 2 ≤ d) (he : 0 < epsilon) (i : I) :=
  Classical.choose (farS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular (tallyPairEntry pkg i)
    (tallyPairEntry_mem pkg i) (pkg.pairs i).shape
    (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.2
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.2 hd epsilon he)

theorem tallyFarPred_causal (hd : 2 ≤ d) (he : 0 < epsilon) (i : I)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d) (t : TerminalComponent (Tr))
    (y : Definition73AllEdgeRealAssociatedVariables d (terminalData (Tr) t).incidence)
    (later : terminalEquivFin (Tr) (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg
      leaves i)) ≤ terminalEquivFin (Tr) t) :
    tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he i fixed (update (Tr) d x t y) ↔
      tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x :=
  (Classical.choose_spec (farS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular (tallyPairEntry pkg i)
    (tallyPairEntry_mem pkg i) (pkg.pairs i).shape
    (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.2
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.2 hd epsilon he)).1 fixed x t y later

theorem tallyFarPred_support (hd : 2 ≤ d) (he : 0 < epsilon) (i : I)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d)
    (family : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, originalState (Tr) d fixed x ∈ (family atom).definition73RegularContactStateSet epsilon)
    (far : RawIncidence.nearThreshold d epsilon <
      dist ((originalState (Tr) d fixed x).1
          (data.incidence.portEdge (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i))).1
        ((originalState (Tr) d fixed x).1
          (data.incidence.portEdge (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i))).1) :
    tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x :=
  (Classical.choose_spec (farS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular (tallyPairEntry pkg i)
    (tallyPairEntry_mem pkg i) (pkg.pairs i).shape
    (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.2
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.2 hd epsilon he)).2.1 fixed x family contact far

theorem tallyFarPred_bound (hd : 2 ≤ d) (he : 0 < epsilon) (i : I) (tau : PositiveLayerWidth) {T : ℝ}
    (small : epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T)
    (window : max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {beta : ℝ} (betaNonneg : 0 ≤ beta) (Cv speed : ℝ) (cap : speed ≤ |Real.log epsilon| ^ Cv)
    (firstFamily : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i))).incidence.Definition73AtomBranchPresentationFamily)
    (firstCenters : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i))).incidence.Edge → Position d)
    (secondFamily : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i))).incidence.Definition73AtomBranchPresentationFamily)
    (secondCenters : (terminalData (Tr) (terminalOfOriginalAtom (Tr)
      (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i))).incidence.Edge → Position d)
    (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs (Tr) d)
    (far : tallyFarPred wf noEmpty fixedTop regular pkg leaves farS hd he i fixed x) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData (Tr) (terminalOfOriginalAtom (Tr)
        (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i))).incidence epsilon) *
      (∫⁻ y, localFactor (Tr) d fixed (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg
            leaves i))
          (HardSphere.section14LeafFactor _ firstFamily tau epsilon beta firstCenters radius speed)
          (update (Tr) d x (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i)) y) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData (Tr) (terminalOfOriginalAtom (Tr)
            (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i))).incidence epsilon) *
          ∫⁻ y', localFactor (Tr) d fixed (terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg
                leaves i))
              (HardSphere.section14LeafFactor _ secondFamily tau epsilon beta secondCenters radius speed)
              (update (Tr) d (update (Tr) d x (terminalOfOriginalAtom (Tr)
                  (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i)) y)
                (terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)) y')
            ∂sidedSpineTerminalKernel (Sp) d epsilon
              (terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i))
              (terminalFixedParameters (Tr) d fixed (update (Tr) d x (terminalOfOriginalAtom (Tr)
                  (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i)) y)
                (terminalOfOriginalAtom (Tr) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i))))
        ∂sidedSpineTerminalKernel (Sp) d epsilon
          (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i))
          (terminalFixedParameters (Tr) d fixed x
            (terminalOfOriginalAtom (Tr) (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i)))) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) :=
  (Classical.choose_spec (farS wf pkg.tally pkg.start pkg.peel noEmpty fixedTop regular (tallyPairEntry pkg i)
    (tallyPairEntry_mem pkg i) (pkg.pairs i).shape
    (tallyFarFirst wf noEmpty fixedTop regular pkg leaves i) (tallyFarSecond wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarFirstPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarSecondPort wf noEmpty fixedTop regular pkg leaves i)
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.1
    (tallyFarPorts_spec wf noEmpty fixedTop regular pkg leaves i).2.2.2
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.1
    (tallyFarPair_spec wf noEmpty fixedTop regular pkg leaves i).2.2 hd epsilon he)).2.2
    tau small window betaNonneg Cv speed cap firstFamily firstCenters secondFamily secondCenters radius fixed x far

end TallyBranchFar

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
