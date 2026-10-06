module

public import Boltzmann.Estimates.Prop1217ActualNativeComplementKernel

/-!
# Actual Three source in its native and literal complementary coordinates

The complete original fixed tuple and all other terminal inputs form the
complement; the current terminal's input is removed. Actual whole-Three
geometry chooses a genuine native kernel and the constructed correlated
complement kernel, both S-finite before Q. The original source of the
actual complement/native pair equals their exact iterated integral.

The SAME native fixed boundary is read from strictly earlier complement
coordinates in every genuine native fiber. Later and empty terminals are
retained. This does not identify this correlated complement kernel with a
canonical fixed-tail native law; that further composition remains open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualCutTreeRegularContact ActualNonownerNativeCopyFactor
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalPrefixBoundary
open BackwardPrefixSuccessor FixedTopLiveLineSurface
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" =>
  RawIncidence.ParentAcyclic.definition73AtomLinearization
    (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "read" => fun original : State => terminalState tree d
  (definition73RestrictFixedPhase d data.incidence (Prod.fst original))
  (definition73RestrictStarPhase d data.incidence (Prod.fst original), Prod.snd original) terminal

/-- The actual original source jointly retains a copied whole-Three
native state and its true complement, with two genuine S-finite kernels,
literal native fixed-side formulas, and the SAME causal boundary. -/
theorem q1217_actual_three_complement_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : (N).PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    let Context := Definition73FixedPhaseConfiguration d data.incidence ×
      ((other : {part : TerminalComponent tree // part ≠ terminal}) →
        Definition73RealAssociatedVariables d (terminalData tree other.val).incidence)
    let erase := fun original : State =>
      (definition73RestrictFixedPhase d data.incidence original.1,
        fun other : {part : TerminalComponent tree // part ≠ terminal} =>
          terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) other.val)
    let boundary := fun context : Context =>
      terminalPrefixFixedParameters tree d terminal context.1
        (fun earlier => context.2 ⟨earlier.val,
          fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩)
    Measurable erase ∧ Measurable boundary ∧
    ∃ (atom : (N).Atom) (nativeP : (N).Definition73AtomBranchPresentationFamily)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
      (source : Kernel (PhasePoint d) Native),
      let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
      let owners := actualBottomOwnerPair schedule chosen index
      let Rest := Spectators d owners.2 owners.1
      ∃ complement : Kernel (Rest × Native) Context,
        (N).atomCount = 1 ∧ (∀ other : (N).Atom, other = atom) ∧ (N).atomKind atom = .O ∧
        (∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔ edge = (nativeFixed tree terminal copy).val) ∧
        Direct (terminalPresentations tree chosen terminal atom) (nativeP atom) ∧
        IsSFiniteKernel source ∧ IsSFiniteKernel complement ∧
        (∀ anchor : PhasePoint d, ∀ᵐ native ∂source anchor,
          ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon) ∧
        (((nativeFixed tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
          (nativeStar tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
          ∀ anchor, source anchor = retainedFixedBottomKernel nativeSchedule nativeP epsilon
            (fun _ => anchor)) ∨
         ((nativeFixed tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
          (nativeStar tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
          ∀ anchor, source anchor = retainedFixedTopKernel nativeSchedule nativePath nativeP epsilon
            (fun _ => anchor))) ∧
        (∀ point : Rest × Native, complement point =
          (q1217ActualNativeRestKernel tree schedule terminal atom chosen nativeP epsilon point).map erase) ∧
        (∀ (spectators : Rest) (native : Native),
          (∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon) →
            ∀ᵐ context ∂complement (spectators, native),
              boundary context = definition73RestrictFixedPhase d N native.1) ∧
        ∀ (Q : Context × Native → ℝ≥0∞), Measurable Q →
          (∫⁻ original, Q (erase original, read original)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Rest,
            ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                ∫⁻ native, ∫⁻ context, Q (context, native)
                  ∂complement (spectators, native) ∂source anchor) := by
  intro Context erase boundary
  obtain ⟨atom, nativeP, chosen, source, one, onlyAtom, kind, fixedCarrier, direct,
    finiteSource, contactSource, sides, _finiteRest, law⟩ :=
    q1217_actual_three_kernel_source tree schedule terminal presentations shape copy hd he
  obtain ⟨herase, hboundary, finiteComplement, formula, support, test⟩ :=
    q1217_actual_native_complement_kernel tree schedule terminal atom chosen nativeP one direct he
  refine ⟨herase, hboundary, atom, nativeP, chosen, source, ?_⟩
  intro index owners Rest
  let complement := (q1217ActualNativeRestKernel
    tree schedule terminal atom chosen nativeP epsilon).map erase
  refine ⟨complement, one, onlyAtom, kind, fixedCarrier, direct,
    finiteSource, finiteComplement, contactSource, sides, formula, support, ?_⟩
  intro Q hQ
  have htest : Measurable (fun point : State × Native => Q (erase point.1, point.2)) :=
    hQ.comp (herase.prodMap measurable_id)
  refine (law (fun point : State × Native => Q (erase point.1, point.2)) htest).trans ?_
  apply lintegral_congr
  intro spectators
  apply lintegral_congr
  intro anchor
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) *
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) * value))
  apply lintegral_congr
  intro native
  exact (test Q hQ spectators native).symm

end

end Boltzmann.HardSphere
