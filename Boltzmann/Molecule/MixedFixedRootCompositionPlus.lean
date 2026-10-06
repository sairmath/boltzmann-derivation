module

public import Boltzmann.Molecule.MixedFixedRootCompositionInduction
public import Boltzmann.Molecule.ActualOperationSameObservablePlus
public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput
public import Boltzmann.Molecule.MixedFixedRootCompositionDisjoint
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC

/-!
# The generic-Q Proposition 8.18 endpoint in co-spine form

Locked arXiv:2408.07818v3, Proposition 8.18, (8.8)–(8.9) (printed p. 74),
with the operation sequence of Definition 8.10 and the cutting of
Definition 8.3, and the normalized integral (7.6) (printed p. 64).

NATIVE's frozen generic-Q operation chain (`ActualOperationSameObservablePlus`,
commit f9328afc5, byte-identical snapshot, manifest in
`cc_audit/native_plus_snapshot_manifest.json`) bounds the normalized
original integral of `event.indicator Q`, for EVERY measurable nonnegative
`Q`, by a double branch sum of integrals against the actual terminal joint
measure of each target branch. That measure is the target's own normalized
regular joint measure (`terminalDistributionMeasure_eq_original`). Here
every such summand is rewritten, by the proved co-spine composition, as the
co-spine integral of ANY co-spine on the same full target whose kept leaves
satisfy their leaf laws. The branch cell and the SAME original `Q`, read
through the actual deletion reconstruction, remain inside the integrand.

The same-PLUS scalar of the actual route, including exactly one corrected
gain factor, is an instance of the generic `Q`; this file inserts no gain.

Every kept leaf kind now has its proved one-step law: the four existing kinds
(`MixedFixedRootCompositionSteps`), the isolated leaf
(`MixedFixedRootCompositionDisjoint`) and the C `{2}` leaf in both
orientations (`MixedFixedRootCompositionTwoC`). Hence the composition target
`MixedFixedRootCompositionStatement` holds unconditionally
(`mixedFixedRootComposition`), and the generic-Q P8.18 bound holds for
EVERY family of co-spines on the actual branch targets.

Not claimed: the co-spine produced from a legal word (separate file),
fixed-root sources, or any quantitative bound. The statement is a
nonnegative inequality, not a signed or L1 identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory Set
open ActualProfileCutTree ActualProfileCutTree.P818 ActualTerminalDistributionRealization
open NonfullFixedCoordinateTransfer ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

/-- An actual cut tree on a molecule together with its co-spine certificate. -/
abbrev CoSpineOn (data : MoleculeData) (wf : data.WellFormed) :=
  Σ tree : CutTree data wf, CoSpine tree

/-- The actual terminal joint measure of ANY cut tree, under ANY admissible
profile choices, integrates a joint test as the target's own normalized
scheduled regular measure read through the exact coordinate chart. -/
theorem lintegral_branchChoices_measure {d : ℕ} {target : MoleculeData}
    (c : BranchChoices target d) {twf : target.WellFormed} (tree : CutTree target twf)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {R : Definition73RealAssociatedVariables d target.incidence ×
      Definition73FixedPhaseConfiguration d target.incidence → ℝ≥0∞}
    (hR : Measurable R) :
    (∫⁻ joint, R joint ∂c.measure tree hd hepsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
        ∫⁻ state, R (nonfullFixedCoordinateMeasurableEquiv state)
          ∂c.schedule.definition73ScheduledRegularJointMeasure c.presentations epsilon := by
  unfold BranchChoices.measure
  rw [terminalDistributionMeasure_eq_original, lintegral_smul_measure,
    nonfullFixedRegularJointMeasure,
    lintegral_map hR (nonfullFixedCoordinateMeasurableEquiv (d := d)
      (M := target.incidence)).measurable, smul_eq_mul]

/-- **Generic-Q Proposition 8.18 in co-spine form.** For co-spines on the
targets of the actual branches, geometric choices exist before the profiles,
epsilon and the test such that the normalized original integral of
`event.indicator Q` is bounded by the sum over the two actual branch levels
of the co-spine integrals of the SAME branch-restricted original `Q`. -/
theorem exists_indicator_le_sum_coSpine {d : ℕ} {source : MoleculeData}
    (wf : source.WellFormed) (hfull : source.IsFull) (s : Staged d source)
    (spines : ∀ β : Staged.Branch s, CutStaged.Branch (Staged.cutStaged β) →
      CoSpineOn (Staged.target β) (Staged.target_wellFormed β))
    (lawful : ∀ β γ, KeptLawful (spines β γ).2) :
    ∃ geometry : ∀ β γ, Choices (spines β γ).2,
      (∀ β γ, ∃ orientations : Orientations (spines β γ).2,
        IncomingWitness (spines β γ).2 (geometry β γ) orientations) ∧
      ∀ (_choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d),
      0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) ≤
          ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β),
            ∫⁻ theta, coSpineIntegral (spines β γ).2 (geometry β γ)
                (ODeletionPrefix.target_isFull (Staged.trace wf β) hfull) d epsilon theta
                (fun state => (Staged.branchOriginalCell wf hfull β γ sourcePresentations
                    epsilon event).indicator
                  (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon Q)
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (spines β γ).2 d := by
  have each := fun (β : Staged.Branch s) (γ : CutStaged.Branch (Staged.cutStaged β)) =>
    composition_of_keptLawful (spines β γ).2 (lawful β γ)
      (ODeletionPrefix.target_isFull (Staged.trace wf β) hfull)
  choose geometry orientations incoming law using each
  refine ⟨geometry, fun β γ => ⟨orientations β γ, incoming β γ⟩, ?_⟩
  intro choices hd epsilon hepsilon Q hQ sourceSchedule sourcePresentations event hevent
  refine (indicator_le_sum_sameOriginal wf hfull s choices Q hQ sourceSchedule
    sourcePresentations hd hepsilon event hevent).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  have hR : Measurable ((Staged.branchOriginalCell wf hfull β γ sourcePresentations
      epsilon event).indicator
      (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon Q)) :=
    (Staged.measurable_branchOriginalQ wf hfull β sourcePresentations epsilon Q hQ).indicator
      (Staged.measurableSet_branchOriginalCell wf hfull β γ sourcePresentations epsilon
        event hevent)
  rw [lintegral_branchChoices_measure (choices β) (CutStaged.finalTree γ) hd hepsilon hR]
  exact law β γ d hd epsilon hepsilon (choices β).schedule (choices β).presentations _
    (hR.comp (nonfullFixedCoordinateMeasurableEquiv (d := d)
      (M := (Staged.target β).incidence)).measurable)

/-- The unconditional instance on existing-kind co-spines. -/
theorem exists_indicator_le_sum_existingCoSpine {d : ℕ} {source : MoleculeData}
    (wf : source.WellFormed) (hfull : source.IsFull) (s : Staged d source)
    (spines : ∀ β : Staged.Branch s, CutStaged.Branch (Staged.cutStaged β) →
      CoSpineOn (Staged.target β) (Staged.target_wellFormed β))
    (existing : ∀ β γ, ExistingKinds (spines β γ).2) :
    ∃ geometry : ∀ β γ, Choices (spines β γ).2,
      (∀ β γ, ∃ orientations : Orientations (spines β γ).2,
        IncomingWitness (spines β γ).2 (geometry β γ) orientations) ∧
      ∀ (_choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d),
      0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) ≤
          ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β),
            ∫⁻ theta, coSpineIntegral (spines β γ).2 (geometry β γ)
                (ODeletionPrefix.target_isFull (Staged.trace wf β) hfull) d epsilon theta
                (fun state => (Staged.branchOriginalCell wf hfull β γ sourcePresentations
                    epsilon event).indicator
                  (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon Q)
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (spines β γ).2 d :=
  exists_indicator_le_sum_coSpine wf hfull s spines
    (fun β γ => keptLawful_of_existingKinds (spines β γ).2 (existing β γ))


/-- **Every kept leaf kind satisfies its normalized one-step law.** -/
theorem keptStepLaw_all {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection) :
    KeptStepLaw step := by
  cases step with
  | normalThree deletion shape => exact keptStepLaw_normalThree deletion shape
  | sameSideTwo deletion shape sameSide => exact keptStepLaw_sameSideTwo deletion shape sameSide
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact keptStepLaw_mixedTwo deletion shape upper lower upperSide lowerSide upperFixed
        lowerFixed
  | normalC site kind shape geometry => exact keptStepLaw_normalC site kind shape geometry
  | twoC site kind shape side sideShape =>
      exact keptStepLaw_twoC data wf site kind shape side sideShape
  | isolated selection unaffected => exact keptStepLaw_isolated data wf selection unaffected

/-- **The every-fixed-root mixed C/O cut composition (Propositions 8.14 and
8.18 on co-spines), unconditionally.** -/
theorem mixedFixedRootComposition : MixedFixedRootCompositionStatement :=
  statement_of_keptStepLaws keptStepLaw_all

theorem keptLawful_all {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : KeptLawful spine :=
  keptLawful_of_keptStepLaws keptStepLaw_all spine

/-- **Generic-Q Proposition 8.18 in co-spine form, for EVERY family of
co-spines** on the targets of the actual branches. -/
theorem exists_indicator_le_sum_anyCoSpine {d : ℕ} {source : MoleculeData}
    (wf : source.WellFormed) (hfull : source.IsFull) (s : Staged d source)
    (spines : ∀ β : Staged.Branch s, CutStaged.Branch (Staged.cutStaged β) →
      CoSpineOn (Staged.target β) (Staged.target_wellFormed β)) :
    ∃ geometry : ∀ β γ, Choices (spines β γ).2,
      (∀ β γ, ∃ orientations : Orientations (spines β γ).2,
        IncomingWitness (spines β γ).2 (geometry β γ) orientations) ∧
      ∀ (_choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d),
      0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            wf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) ≤
          ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β),
            ∫⁻ theta, coSpineIntegral (spines β γ).2 (geometry β γ)
                (ODeletionPrefix.target_isFull (Staged.trace wf β) hfull) d epsilon theta
                (fun state => (Staged.branchOriginalCell wf hfull β γ sourcePresentations
                    epsilon event).indicator
                  (Staged.branchOriginalQ wf hfull β sourcePresentations epsilon Q)
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (spines β γ).2 d :=
  exists_indicator_le_sum_coSpine wf hfull s spines (fun β γ => keptLawful_all (spines β γ).2)

end

end Boltzmann.Molecule.MixedFixedRootComposition
