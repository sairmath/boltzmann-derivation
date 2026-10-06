module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateParallel
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain

/-!
# The branch domination of the per-piece (14.28) assembly (node B5, item 2, proof)

Locked arXiv:2408.07818v3, Section 14.3 Points 1--5 (printed pp. 175--177) and (14.28),
Proposition 9.8 ((9.84)--(9.85)).

`branchDomination : BranchDominationStatement`. At a reassembled state `s` of a cut tree of the
regularized molecule with the constant root tuple `z = freeTransport (-query) phase`:

* a zero branch test is trivially dominated;
* a nonzero branch test lies in its branch region and comes from a copied regular-contact state
  `original` of the root boundary with `q original ≠ 0` (`branch_support`); the root top end of
  `original` carries `z` (`stateRecover_root_eq`), so the root weight is read at `phase`, and the
  allocation `copied_allocation` bounds the weighted test by `B` times the product of the
  supported terminal factors at `s`;
* every branch factor `genericE` is that supported terminal factor: the gain indicators are `1` on
  the branch region, and the localization indicator of `regLeaf` is `1` since every terminal edge
  reads an original edge of `original` (`terminalState_phase_eq_original`), whose position and
  speed are localized on the support of `q`; the word steps are the terminal execution order, a
  list of all terminals without repetition;
* the clock test is `1`: it reads the clocks of `s` (`clockMask_original`), which are those of
  `original`, in the time domain of the root boundary, which is that of `M`
  (`section14RootBoundary_timeDomain_iff`), so their projection lies in the projected domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality ActualTerminalLocalLaws Section14SelectedNativeIntegration
open Section14FixedTopCutStepLaw RawIncidence MixedFixedRootCompositionTopFixed
open Section14CausalNearEnvelope
open scoped ENNReal

noncomputable section

namespace BranchDominationProof

/-! ## Generic readers -/

/-- Gluing the restrictions of a phase configuration recovers it. -/
theorem glue_restrict (d : ℕ) (M : RawIncidence) (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- A terminal state read on an original state reads the original phases. -/
theorem originalRead_phase {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (d : ℕ) (t : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (terminalData tree t).incidence.Edge) :
    (originalRead tree d t state).1 edge =
      state.1 (ActualTerminalAllEdgeOrigin.terminalOriginalEdge tree t edge) := by
  unfold originalRead
  rw [ActualTerminalAllEdgeOrigin.terminalState_phase_eq_original]
  dsimp only
  rw [glue_restrict]

/-- The product over the terminal execution order is the product over all terminals. -/
theorem executionOrder_prod {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (f : TerminalComponent tree → ℝ≥0∞) :
    ((ActualTerminalExecutionOrder.terminalExecutionOrder tree).map f).prod = ∏ t, f t := by
  rw [← List.prod_toFinset f (ActualTerminalExecutionOrder.nodup_terminalExecutionOrder tree)]
  have whole : (ActualTerminalExecutionOrder.terminalExecutionOrder tree).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun t =>
      List.mem_toFinset.mpr (ActualTerminalExecutionOrder.mem_terminalExecutionOrder tree t)
  rw [whole]

/-! ## The branch factors at a copied state -/

section Domination

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "Reg" => M.section14RegularizedData uniqueRoot connected hasAtom noLinks
local notation "regWf" => M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer

/-- At a reassembled state copied from a localized original state, with the gain indicators
equal to `1`, every branch factor is the supported terminal factor. -/
theorem genericE_eq_factor
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tree : CutTree (Reg) (regWf)) {d : ℕ} (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (centers : (Bd).data.incidence.Edge → Position d) (radius speed : ℝ)
    {I : Type} [Fintype I] (g : I → TerminalComponent tree) (ind : I → Inputs tree d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d (Reg).incidence) (x : Inputs tree d)
    (original : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence)
    (copied : Section14RootSegment.stateCopy (Root) original = originalState tree d fixed x)
    (located : ∀ edge, ‖(original.1 edge).1 - centers edge‖ ≤ radius)
    (cutoff : ∀ edge, ‖(original.1 edge).2‖ ≤ speed)
    (indOne : ∀ i, ind i x = 1) (t : TerminalComponent tree) :
    genericE fixed g ind (regLeaf M uniqueRoot connected hasAtom noLinks singleLayer presentations tree
        tau epsilon beta centers radius speed) t x =
      ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor (terminalData tree t)
        (terminalPresentations tree (Section14RootSegment.presentations (Root)
          (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
            (presentations atom))) t) tau epsilon (beta / 8)
        (originalRead tree d t (originalState tree d fixed x))) := by
  have extra : genericExtra g ind t x = 1 := by
    unfold genericExtra
    split_ifs
    · exact indOne _
    · rfl
  have readPhase (edge : (terminalData tree t).incidence.Edge) :
      (originalRead tree d t (originalState tree d fixed x)).1 edge =
        original.1 (Section14RootSegment.originalEdge (Root)
          ((Section14RootSegment.edgeNaming (Root)).symm
            (ActualTerminalAllEdgeOrigin.terminalOriginalEdge tree t edge))) := by
    rw [originalRead_phase, ← copied]
    rfl
  have localized : originalRead tree d t (originalState tree d fixed x) ∈
      HardSphere.section14LeafLocalization (terminalData tree t)
        (fun edge => centers (Section14RootSegment.originalEdge (Root)
          ((Section14RootSegment.edgeNaming (Root)).symm
            (ActualTerminalAllEdgeOrigin.terminalOriginalEdge tree t edge))))
        radius speed := by
    unfold HardSphere.section14LeafLocalization
    rw [Set.mem_ofPred_eq]
    intro edge
    rw [readPhase]
    exact ⟨located _, cutoff _⟩
  unfold genericE localFactor
  rw [extra, mul_one, ← originalRead_originalState tree d fixed x t]
  unfold regLeaf HardSphere.section14LeafFactor
  rw [Set.indicator_of_mem localized, Pi.one_apply, mul_one]

/-- **The branch domination at an abstract cut tree of the regularized molecule.** -/
theorem branch_domination_core
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonnegative : 0 ≤ beta)
    {ell : ℕ} (positive : 1 ≤ ell) (inRange : ell - 1 ≤ L)
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd,
      ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then
          Boltzmann.layerBeta L beta (ell - 1) - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2)))
    {B speed : ℝ} (one : 1 ≤ B)
    (velocity : ∀ v : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖v edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2))
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau ∧
      ∀ edge, ‖(state.1 edge).2‖ ≤ speed)
    (centers : (Bd).data.incidence.Edge → Position d) (radius : ℝ)
    (located : ∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius)
    {I : Type} [Fintype I]
    (pkg : Section14GainPackage (Reg) epsilon
      (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d) epsilon) I)
    (qCase : (I → Fin 2) → Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞)
    (branch : I → Fin 2)
    (dominated : ∀ state, qCase branch state ≤
      q (Section14RootSegment.stateRecover (Root) state))
    (caseSupport : ∀ state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch)
    (tree : CutTree (Reg) (regWf)) (oneAtom : ∀ t, (terminalData tree t).incidence.atomCount = 1)
    (blocks : List (WordBlock (TerminalComponent tree)))
    (steps : wordSteps blocks = ActualTerminalExecutionOrder.terminalExecutionOrder tree)
    (g : I → TerminalComponent tree) (ind : I → Inputs tree d → ℝ≥0∞)
    (phase : Boltzmann.PhasePoint d) (query : ℝ)
    (indOne : ∀ i (x : Inputs tree d),
      originalState tree d (fun _ => freeTransport (-query) phase) x ∈ pkg.caseRegion branch →
        ind i x = 1)
    (two : Finset (TerminalComponent tree)) (x : Inputs tree d) :
    maxwellianWeight (Boltzmann.layerBeta L beta ell) phase *
        qCase branch (originalState tree d (fun _ => freeTransport (-query) phase) x) ≤
      ENNReal.ofReal B *
        (((wordSteps blocks).map (fun t => genericE (fun _ => freeTransport (-query) phase) g ind
            (regLeaf M uniqueRoot connected hasAtom noLinks singleLayer presentations tree tau epsilon beta
              centers radius speed) t x)).prod *
          clockMask (originalAtomEquiv tree oneAtom) two
            (ActualProjectedClockDomain.projectedDomain M.data.layers tau
              (two.image (originalAtomEquiv tree oneAtom)))
            (wordClock tree d (soleAtom tree oneAtom) x)) := by
  by_cases zero : qCase branch (originalState tree d (fun _ => freeTransport (-query) phase) x) = 0
  · rw [zero, mul_zero]
    exact zero_le
  obtain ⟨region, original, contact, copied, recovered, nonzero⟩ :=
    branch_support M uniqueRoot connected hasAtom noLinks presentations q pkg qCase branch dominated
      caseSupport _ zero
  obtain ⟨domain, cutoff⟩ := support original nonzero
  -- the root top end of the original state carries the root tuple
  have rootEq : original.1 (Root).1.1 = freeTransport (-query) phase := by
    rw [← recovered]
    exact stateRecover_root_eq M uniqueRoot connected hasAtom noLinks singleLayer tree _ x
  have rootSpeed : ‖(original.1 (Root).1.1).2‖ = ‖phase.2‖ := by
    rw [rootEq]
    rfl
  -- the allocation at the copied state
  have allocation := copied_allocation M uniqueRoot connected hasAtom noLinks singleLayer presentations
    positiveLayers betaNonnegative positive inRange V subset q gaussian one velocity tree tau original
    domain contact cutoff phase rootSpeed
  rw [copied] at allocation
  -- the branch factors are the supported terminal factors
  have product : ((wordSteps blocks).map (fun t => genericE (fun _ => freeTransport (-query) phase) g ind
      (regLeaf M uniqueRoot connected hasAtom noLinks singleLayer presentations tree tau epsilon beta
        centers radius speed) t x)).prod =
      regularizedTerminalProduct M uniqueRoot connected hasAtom noLinks singleLayer presentations tree tau
        epsilon beta (originalState tree d (fun _ => freeTransport (-query) phase) x) := by
    rw [steps, executionOrder_prod]
    unfold regularizedTerminalProduct
    apply Finset.prod_congr rfl
    intro t _
    exact genericE_eq_factor M uniqueRoot connected hasAtom noLinks singleLayer presentations tree tau
      epsilon beta centers radius speed g ind _ x original copied (located original nonzero) cutoff
      (fun i => indOne i x region) t
  -- the clock test is one
  have mask : clockMask (originalAtomEquiv tree oneAtom) two
      (ActualProjectedClockDomain.projectedDomain M.data.layers tau
        (two.image (originalAtomEquiv tree oneAtom)))
      (wordClock tree d (soleAtom tree oneAtom) x) = 1 := by
    have clocks : wordClock tree d (soleAtom tree oneAtom) x = fun t =>
        (originalRead tree d t (originalState tree d (fun _ => freeTransport (-query) phase) x)).2
          (soleAtom tree oneAtom t) := by
      funext t
      rw [originalRead_originalState]
      rfl
    rw [clocks]
    refine (clockMask_original tree oneAtom two _ d _).trans ?_
    apply Set.indicator_of_mem
    have times : (originalState tree d (fun _ => freeTransport (-query) phase) x).2 = original.2 := by
      rw [← copied]
      rfl
    have inDomain : (originalState tree d (fun _ => freeTransport (-query) phase) x).2 ∈
        definition73RealAssociatedTimeDomain M.data.layers tau := by
      rw [times]
      exact (M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau original.2).mp domain
    exact Set.mem_image_of_mem _ inDomain
  rw [product, mask, mul_one]
  calc maxwellianWeight (Boltzmann.layerBeta L beta ell) phase *
        qCase branch (originalState tree d (fun _ => freeTransport (-query) phase) x)
      ≤ maxwellianWeight (Boltzmann.layerBeta L beta ell) phase * q original := by
        gcongr
        calc qCase branch (originalState tree d (fun _ => freeTransport (-query) phase) x)
            ≤ q (Section14RootSegment.stateRecover (Root)
                (originalState tree d (fun _ => freeTransport (-query) phase) x)) := dominated _
          _ = q original := by rw [recovered]
    _ ≤ _ := allocation

end Domination

end BranchDominationProof

/-- **The branch domination holds** (`BranchDominationStatement`). -/
theorem branchDomination : BranchDominationStatement := by
  intro M uniqueRoot connected hasAtom noLinks singleLayer presentations d L positiveLayers beta
    betaNonnegative ell positive inRange V subset q gaussian B speed one velocity tau epsilon _he support
    centers radius located I _ pkg qCase branch dominated caseSupport blocks steps g ind phase query indOne x
  exact BranchDominationProof.branch_domination_core M uniqueRoot connected hasAtom noLinks singleLayer
    presentations positiveLayers betaNonnegative positive inRange V subset q gaussian one velocity tau
    support centers radius located pkg qCase branch dominated caseSupport _ _ blocks steps g ind phase query
    indOne _ x

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
