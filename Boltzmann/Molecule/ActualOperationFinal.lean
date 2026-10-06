module

public import Boltzmann.Molecule.ActualOperationReadback
public import Boltzmann.Molecule.ActualNativeTerminalCanonicalPairing

/-!
# (8.8) and (8.9) on actual staged operation sequences

Locked source: arXiv:2408.07818v3, Proposition 8.18, printed p. 74.

The identities of the assembly module are stated for supplied trees of the
legacy schedule.  Here they are consumed on the ACTUAL staged sequences:
deletions and splittings interleaved (`Staged`), then, on each branch, the
actual cutting phase (`CutStaged`) whose cuts refine existing blocks of the
current actual tree and whose splittings are decided on the terminal
coordinates of the current actual tree.

* `literal_indicator_eq_sum_actual` is (8.9): the original integral of
  `Q_M 1_P` equals the double sum over the deletion-phase branches `β` and
  the cutting-phase branches `γ`, each summand being the restored observable
  of `Q_M 1_{P ∩ cell β}` on the cell of `γ`, integrated against the actual
  terminal joint measure of the ACTUAL final tree `finalTree γ` reached by
  the cuts of `γ`.  The cells are the actual stage readers: `cell β` pulls
  every deletion-stage splitting back through the transport of the deletions
  before it, and `cell γ` reads every cut-stage splitting through the chart
  of the tree current when it was decided.
* `last_split_readback` reads a splitting performed after the deletions
  back as the literal restriction `1_P` of the restored target integrand.
* `cutting_sequence_actual_eq` and `cutting_sequence_actual_after_deletion_le`
  are (8.8): for a cutting phase without splittings the branch sum is one
  term whose actual tree is the tree built by the cuts, as an equality
  without deletions and as the Proposition 8.13 inequality after deletions.
* `corresponds_actual` records that every actual final tree corresponds, in
  the ordered atom-block sense, to the legacy run of its schedule, with the
  legacy legality PRODUCED by the staged data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open ODeletionPrefixAppend ActualNativeTerminalCanonicalPairing Filter
open scoped ENNReal Topology CompactlySupported

noncomputable section

variable {d : ℕ}

/-! ## 1. (8.9) on an actual staged sequence -/

/-- **(8.9), actual form.** -/
theorem literal_indicator_eq_sum_actual {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    let allEdgeQ := fun (β : Staged.Branch s)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (Staged.cumulativeCell hfull (.done source wf) β ∩ event).indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) =
      ∑ β : Staged.Branch s, ∑ γ : CutStaged.Branch (Staged.cutStaged β), ∫⁻ joint,
        {input | input.1 ∈ CutStaged.cumulativeCell γ}.indicator
          (fun input => restoredObservable (Staged.trace wf β) sourceSchedule sourcePresentations
            epsilon (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (Staged.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (CutStaged.finalTree γ) hd hepsilon := by
  intro literalQ allEdgeQ
  have key := Staged.literal_indicator_eq_sum_staged wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans (Finset.sum_congr rfl fun β _ => ?_)
  refine Fintype.sum_equiv (CutStaged.branchEquiv (Staged.cutStaged β)).symm _ _ ?_
  intro b
  have hcell : OperationTree.P818.Branch.cells (t := Staged.tree β) b =
      CutStaged.cumulativeCell (CutStaged.ofBranch (Staged.cutStaged β) b) :=
    CutStaged.cells_ofBranch (Staged.cutStaged β) b
  have htree : Branch.toCutTree (Staged.trace wf β).target_wellFormed b =
      CutStaged.finalTree (CutStaged.ofBranch (Staged.cutStaged β) b) := by
    conv_lhs => rw [← CutStaged.toBranch_ofBranch (Staged.cutStaged β) b]
    exact CutStaged.toCutTree_toBranch _
  rw [hcell]
  exact congrArg₂ MeasureTheory.lintegral
    (congrArg (fun tree => (choices β).measure tree hd hepsilon) htree) rfl

/-! ## 2. Reading a last-stage splitting back on the target -/

/-- **A splitting after the deletions is the literal restriction of the
restored target integrand.**  For a branch whose deletions are `before`,
followed by a splitting into `cells` and then the cutting phase, the
restored observable of `Q_M 1_{P ∩ cell}` is `1_{cells j}` (read on the
target variables) times the restored observable of `Q_M 1_P`. -/
theorem last_split_readback {source cur : MoleculeData} (hfull : source.IsFull)
    (before : ODeletionPrefix source cur) (wf : cur.WellFormed)
    (cs : CutStaged d (CutTree.leaf cur wf)) (n : ℕ)
    (cells : Fin n → Set (Definition73RealAssociatedVariables d cur.incidence))
    (hwf : SplitWellFormed cells) (hmeas : ∀ j, MeasurableSet (cells j)) (j : Fin n)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (f : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) (hf : Measurable f) :
    restoredObservable before schedule presentations epsilon
        (fun state =>
          (Staged.cumulativeCell hfull before
            (Staged.Branch.split (next := fun _ => Staged.cutPhase wf cs) (hwf := hwf)
              (hmeas := hmeas) j Staged.Branch.cutPhase) ∩ event).indicator f
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (before.target_isFull hfull)).symm ⁻¹' cells j).indicator
        (restoredObservable before schedule presentations epsilon
          (fun state => event.indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))) := by
  have hcell : Staged.cumulativeCell hfull before
      (Staged.Branch.split (next := fun _ => Staged.cutPhase wf cs) (hwf := hwf)
        (hmeas := hmeas) j Staged.Branch.cutPhase) = pullbackCell before hfull (cells j) := by
    show pullbackCell before hfull (cells j) ∩ Set.univ = _
    exact Set.inter_univ _
  rw [hcell]
  exact restoredObservable_indicator_pullbackCell before hfull schedule presentations epsilon
    (cells j) (hmeas j) event hevent f hf

/-! ## 3. (8.8) on an actual cutting phase without splittings -/

/-- The cutting phase contains no splitting. -/
def CutStaged.NoSplit {data : MoleculeData} {wf : data.WellFormed} :
    {tree : CutTree data wf} → CutStaged d tree → Prop
  | _, .leaf => True
  | _, .cut _ _ _ _ next => NoSplit next
  | _, .split _ _ _ _ _ => False

theorem CutStaged.isCuttingSequence_normalize {data : MoleculeData} {wf : data.WellFormed} :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree), cs.NoSplit →
      (CutStaged.normalize cs).IsCuttingSequence
  | _, .leaf, _ => trivial
  | _, .cut _ _ _ _ next, h => isCuttingSequence_normalize next h
  | _, .split _ _ _ _ _, h => False.elim h

/-- The unique branch of a cutting phase without splittings. -/
def CutStaged.cuttingBranch {data : MoleculeData} {wf : data.WellFormed} :
    {tree : CutTree data wf} → (cs : CutStaged d tree) → cs.NoSplit → CutStaged.Branch cs
  | _, .leaf, _ => .leaf
  | _, .cut _ _ _ _ next, h => .cut (cuttingBranch next h)
  | _, .split _ _ _ _ _, h => False.elim h

theorem CutStaged.toBranch_cuttingBranch {data : MoleculeData} {wf : data.WellFormed} :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit),
      CutStaged.toBranch (cuttingBranch cs h) =
        P818.cuttingBranch (CutStaged.normalize cs) (isCuttingSequence_normalize cs h)
  | _, .leaf, _ => rfl
  | _, .cut _ _ _ _ next, h =>
      congrArg OperationTree.Branch.cut (toBranch_cuttingBranch next h)
  | _, .split _ _ _ _ _, h => False.elim h

/-- The actual tree built by a cutting phase without splittings. -/
theorem CutStaged.toCutTree_cuttingBranch {data : MoleculeData} {wf : data.WellFormed}
    (cs : CutStaged d (CutTree.leaf data wf)) (h : cs.NoSplit) :
    Branch.toCutTree wf
        (P818.cuttingBranch (CutStaged.normalize cs) (isCuttingSequence_normalize cs h)) =
      CutStaged.finalTree (cuttingBranch cs h) := by
  rw [← toBranch_cuttingBranch cs h]
  exact toCutTree_toBranch _

/-- **(8.8) as an equality on the actual cutting phase** (no deletion, no
splitting): the original integral of `Q_M 1_P` equals its integral against
the actual terminal joint measure of the tree built by the cuts. -/
theorem cutting_sequence_actual_eq {data : MoleculeData} (wf : data.WellFormed)
    (cs : CutStaged d (CutTree.leaf data wf)) (h : cs.NoSplit)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1
        ∂terminalDistributionMeasure (CutStaged.finalTree (CutStaged.cuttingBranch cs h))
          schedule presentations hd hepsilon vectorProfiles radialProfiles
          vectorNonnegative radialNonnegative vectorCompact radialCompact
          vectorMass radialMass := by
  intro literalQ
  have key := cutting_sequence_literal_indicator_eq wf (CutStaged.normalize cs)
    (CutStaged.isCuttingSequence_normalize cs h) schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative vectorCompact
    radialCompact vectorMass radialMass hfull lowest labels tau fA initialLinks event hevent
  rw [CutStaged.toCutTree_cuttingBranch cs h] at key
  exact key

/-- **(8.8) after deletions, on the actual cutting phase** (Proposition 8.13
inequality with the target's own literal input). -/
theorem cutting_sequence_actual_after_deletion_le {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (cs : CutStaged d (CutTree.leaf target trace.target_wellFormed)) (h : cs.NoSplit) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∫⁻ joint, targetQ joint.1
        ∂terminalDistributionMeasure (CutStaged.finalTree (CutStaged.cuttingBranch cs h))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  have key := cutting_sequence_after_deletion_le trace hfull lowest labels tau fA initialLinks
    sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass (CutStaged.normalize cs)
    (CutStaged.isCuttingSequence_normalize cs h)
  rw [CutStaged.toCutTree_cuttingBranch cs h] at key
  exact key

/-! ## 4. C825 at every actual final tree -/

/-- **Remark 8.15 / (8.7) at the actual final tree of every branch** (the
existing C825 theorem, instantiated verbatim). -/
theorem branch_native_realization_actual {data : MoleculeData} {wf : data.WellFormed}
    {cs : CutStaged d (CutTree.leaf data wf)} (γ : CutStaged.Branch cs)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (Q : C_c(Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence, ℝ)) :
    let phaseBump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let realBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let vectors := fun (_ : data.incidence.Atom) (_ : Bool) => phaseBump.normed volume
    let radial := fun (_ : data.incidence.Atom) => realBump.normed volume
    (∀ scale : ℝ, 0 < scale →
      nativeTerminalProfilePairing (CutStaged.finalTree γ) presentations epsilon vectors radial
          Q scale =
        terminalProfilePairing (CutStaged.finalTree γ) presentations epsilon vectors radial
          Q scale) ∧
    Tendsto (nativeTerminalProfilePairing (CutStaged.finalTree γ) presentations epsilon
        vectors radial Q) atTop
      (𝓝 (∫ joint, Q joint
        ∂terminalDistributionMeasure (CutStaged.finalTree γ) schedule presentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass)) := by
  intro phaseBump realBump vectors radial
  have key := native_canonical_pairing_eq_and_tendsto (CutStaged.finalTree γ) schedule
    presentations hd hepsilon Q
  refine ⟨key.1, ?_⟩
  rw [terminalDistributionMeasure_eq_original]
  exact key.2

/-! ## 5. The legacy correspondence on every actual branch -/

/-- Every actual final tree corresponds to the legacy run of its schedule;
the legacy legality is produced by the actual cutting phase. -/
theorem corresponds_actual {source : MoleculeData}
    (s : Staged d source) (β : Staged.Branch s)
    (hne : (Finset.univ : Finset (Staged.target β).incidence.Atom) ≠ ∅)
    (γ : CutStaged.Branch (Staged.cutStaged β)) :
    Corresponds (CutStaged.finalTree γ)
      (OperationTree.Branch.run (CutStaged.toBranch γ)
        (initialState (Staged.target β).incidence _)).molecule := by
  have := CutStaged.corresponds_finalTree (wf := Staged.target_wellFormed β) γ hne
  exact this

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
