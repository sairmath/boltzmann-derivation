module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.ActualSameSideTwoUnitKernel
public import Boltzmann.Molecule.ActualMixedTwoUnitKernel
public import Boltzmann.Molecule.Definition73CollisionJointReversal

/-!
# The kept `{2}` leaves of a co-spine have normalized mass at most one

Locked arXiv:2408.07818v3, Definition 9.4 (a `{2}` component is normal),
Proposition 8.14 at one co-step and the bound (9.78) (printed pp. 76, 72–73,
88–90).

For each actual kept `{2}` leaf of a co-spine (`KeptStep.sameSideTwo`,
`KeptStep.mixedTwo`, `KeptStep.twoC`), its OWN canonical kernel
`step.kernel`, at EVERY current free state (hence at the canonical copied
boundary of that state), has epsilon-normalized mass at most one:
`ofReal (ε-factor of the fixed output) * step.kernel full d ε state univ ≤ 1`.
A consumer bounds a leaf integral of any measurable `W ≤ b` by `b` by
monotonicity of the integral, with no identification of this kernel with any
other kernel.

The two O kinds reuse the established unit bounds of the same chosen kernels
(`sameSideStepKernel_unit_bound`, `mixedStepKernel_unit_bound`). For the C
`{2}` leaf whose fixed ends lie on one side, the fixed output has one C atom
and the epsilon factor is one; the retained fixed-bottom law is the forward
regular-contact fiber and the retained fixed-top law is the reverse collision
fiber at the one atom, each zero or a Dirac mass.

Not claimed: a mass identity, a lower bound, any statement for the normal
`{3}` or isolated leaves, or any transfer from an ambient AE statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixSuccessor LiveLineJointReversal CollisionJointReversal
open scoped ENNReal

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- The local regular-contact fiber is zero or a Dirac mass. -/
private theorem regularContact_univ_le_one {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    definition73RegularContactKernel d kind (epsilon, z) Set.univ ≤ 1 := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac kind z strict radius]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), le_refl]
  · rw [definition73RegularContactKernel_eq_zero kind epsilon z contact]
    exact bot_le

/-- The retained one-side law of a one-atom C molecule whose fixed ends are
exactly its ends on that side has epsilon-normalized mass at most one at
every fixed tuple. -/
private theorem fixedSideKernel_oneC_unit_bound (target : MoleculeData)
    (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (one : target.incidence.atomCount = 1)
    (allC : ∀ atom : target.incidence.Atom, target.incidence.atomKind atom = .C)
    (side : Side)
    (sideShape : match side with
      | .bottom => ∀ edge : target.incidence.Edge,
          edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsBottomEnd edge
      | .top => ∀ edge : target.incidence.Edge,
          edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsTopEnd edge)
    (d : ℕ) (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ _state, (1 : ℝ≥0∞) ∂fixedSideKernel target twf presentations side d epsilon fixed) ≤
        1 := by
  cases side with
  | bottom =>
      have fixedB : ∀ edge : target.incidence.Edge,
          edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsBottomEnd edge := sideShape
      rw [ActualTwoFixedBottomSource.associatedEpsilonFactor_eq_one
        twf.linePathWellFormed presentations fixedB epsilon, ENNReal.ofReal_one, one_mul]
      simp only [fixedSideKernel, Kernel.comap_apply]
      rw [ActualTwoFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
        (canonicalSchedule twf) presentations one fixedB epsilon _ measurable_const]
      simp only [lintegral_const, one_mul]
      exact definition73PhaseTimeRegularContactKernel_apply_univ_le_one _ _ _
  | top =>
      have fixedT : ∀ edge : target.incidence.Edge,
          edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsTopEnd edge := sideShape
      rw [ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
        twf.linePathWellFormed presentations fixedT epsilon, ENNReal.ofReal_one, one_mul]
      simp only [fixedSideKernel, Kernel.comap_apply]
      rw [ActualTwoFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
        (canonicalSchedule twf) twf.linePathWellFormed presentations one
        (fun edge => (fixedT edge.1).mpr edge.2) epsilon _ measurable_const,
        actualReverseLiveKernel_of_C (canonicalSchedule twf) twf.linePathWellFormed presentations
          _ epsilon (allC _),
        reverseCollisionLiveLineKernel_apply]
      rw [lintegral_map measurable_const (by fun_prop), reverseContactKernel_apply,
        lintegral_map measurable_const measurable_reverseOutput]
      simp only [lintegral_const, one_mul]
      exact regularContact_univ_le_one _ _ _

/-- **The same-side O `{2}` kept leaf has normalized mass at most one** at
every current free state. -/
theorem sameSideTwo_normalizedMass_le_one {data : MoleculeData} {wf : data.WellFormed}
    {target : MoleculeData} (deletion : ODeletion data target)
    (shape : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
        edge ∈ (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
        edge ∈ (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf (Finset.univ.erase deletion.site.atom) true).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
      (KeptStep.sameSideTwo (wf := wf) deletion shape sameSide).kernel full d epsilon state
        Set.univ ≤ 1 := by
  have bound := ActualSameSideTwoUnitKernel.sameSideStepKernel_unit_bound deletion full shape
    sameSide d epsilon state
  rw [lintegral_one] at bound
  exact bound

/-- **The top/bottom O `{2}` kept leaf has normalized mass at most one** at
every current free state. -/
theorem mixedTwo_normalizedMass_le_one {data : MoleculeData} {wf : data.WellFormed}
    {target : MoleculeData} (deletion : ODeletion data target)
    (shape : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (upper lower : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Port)
    (upperSide : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portSide
      upper = .top)
    (lowerSide : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portSide
      lower = .bottom)
    (upperFixed : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
        .nonemptyEnd .fixed)
    (lowerFixed : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
        .nonemptyEnd .fixed)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf (Finset.univ.erase deletion.site.atom) true).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
      (KeptStep.mixedTwo (wf := wf) deletion shape upper lower upperSide lowerSide upperFixed
        lowerFixed).kernel full d epsilon state Set.univ ≤ 1 := by
  have bound := ActualMixedTwoUnitKernel.mixedStepKernel_unit_bound deletion full shape upper
    lower upperSide lowerSide upperFixed lowerFixed d epsilon state
  rw [lintegral_one] at bound
  exact bound

/-- **The one-side C `{2}` kept leaf has normalized mass at most one** at
every current free state: its fixed output is one C atom, the epsilon factor
is one, and the retained one-side law at the copied boundary is zero or a
Dirac mass. -/
theorem twoC_normalizedMass_le_one {data : MoleculeData} {wf : data.WellFormed}
    (site : data.incidence.Atom) (kind : data.incidence.atomKind site = .C)
    (shape : (Out data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (side : Side)
    (sideShape : ∀ edge : (Out data wf (Finset.univ.erase site) false).incidence.Edge,
      edge ∈ (Out data wf (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
        match side with
        | .bottom => (Out data wf (Finset.univ.erase site) false).incidence.IsBottomEnd edge
        | .top => (Out data wf (Finset.univ.erase site) false).incidence.IsTopEnd edge)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf (Finset.univ.erase site) true).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (Out data wf (Finset.univ.erase site) false).incidence epsilon) *
      (KeptStep.twoC site kind shape side sideShape).kernel full d epsilon state Set.univ ≤ 1 := by
  let S := Finset.univ.erase site
  let bwf := generalCutOutputData_wellFormed data wf S false
  obtain ⟨sole, allAtoms, _degree⟩ := shape
  have one : (Out data wf S false).incidence.atomCount = 1 := by
    have card := congrArg Finset.card allAtoms
    rw [Finset.card_univ, Finset.card_singleton, Identity.card] at card
    exact card
  have allC (atom : (Out data wf S false).incidence.Atom) :
      (Out data wf S false).incidence.atomKind atom = .C := by
    rw [generalCutOutput_atomKind data wf S false atom]
    have outside := (generalCutOutputAtomEquiv data wf S false atom).property
    have decoded : (generalCutOutputAtomEquiv data wf S false atom).val = site := by
      by_contra other
      have member : (generalCutOutputAtomEquiv data wf S false atom).val ∈ S :=
        Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩
      simp only [member, decide_true, Bool.true_eq_false] at outside
    rw [decoded]
    exact kind
  have mass := lintegral_recoveredStepKernel data wf S full d
    (fixedSideKernel (Out data wf S false) bwf (canonicalFamily bwf) side d epsilon) state
    (Q := fun _ => (1 : ℝ≥0∞)) measurable_const
  have bound : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (Out data wf S false).incidence epsilon) *
      (∫⁻ _state, (1 : ℝ≥0∞) ∂fixedSideKernel (Out data wf S false) bwf (canonicalFamily bwf)
        side d epsilon (copiedBoundary data wf S full d state)) ≤ 1 := by
    cases side with
    | bottom =>
        exact fixedSideKernel_oneC_unit_bound (Out data wf S false) bwf (canonicalFamily bwf)
          one allC .bottom sideShape d epsilon (copiedBoundary data wf S full d state)
    | top =>
        exact fixedSideKernel_oneC_unit_bound (Out data wf S false) bwf (canonicalFamily bwf)
          one allC .top sideShape d epsilon (copiedBoundary data wf S full d state)
  rw [← mass, lintegral_one] at bound
  exact bound

end

end Boltzmann.Molecule.MixedFixedRootComposition
