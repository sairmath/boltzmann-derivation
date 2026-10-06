module

public import Boltzmann.Molecule.ActualPrefixJointDensity
public import Boltzmann.Molecule.ActualPrefixFreshness

/-!
# The actual next original clock outside the retained spectator source

The actual finite-prefix density is used throughout, not a supplied test
or a source-matching assumption. Original-atom freshness selects exactly
one remaining signed clock. Its finite marginal is split once, then
Tonelli moves the other retained original clocks outside the retained
spectators. All residuals and actual earlier angular tuples remain outer.

The resulting inner marginal and signed-time integral is exactly the
source shape consumed by C2079. This is only the original clock/source
assembly: no new angular variable, contact limit or finite induction is
claimed. Ignored source-only draft; ROOT alone compiles and promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixClockMarginal

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero
open ActualFinitePrefixIntegral ActualPrefixFreshness ActualPrefixJointDensity
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Split only the next actual original clock and expose the C2079 source
inside the remaining original-clock marginal. The same full prefix density
contains all earlier Jacobians/fluxes, all residual vector factors and Q.
No test-measurability or source law is provided as a new premise. -/
theorem finitePrefixIntegral_eq_next_clock_marginal
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (hQ : Measurable Q) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) :
    let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected := fun i : ↥active => (⟨incoming i,
      incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let retainedSpectators := (Finset.univ : Finset S) \ (order.take m).toFinset.image selected
    let retainedClocks := (Finset.univ : Finset data.incidence.Atom) \
      (order.take m).toFinset.image originalAtom
    let density := prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q m
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q m =
      ∫⁻ residual : ↥active → PhasePoint d,
        (∫⁻ theta : PrefixIndex tree active m → Angular d,
          lmarginal (fun _ : data.incidence.Atom => (volume : Measure ℝ))
            (retainedClocks.erase (originalAtom next))
            (fun times =>
              lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) retainedSpectators
                (fun sp => ∫⁻ time : ℝ,
                  density (((residual, theta), sp),
                    Function.update times (originalAtom next) time))
                (fun _ => 0))
            (fun _ => 0)
          ∂Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d))
        ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d))) := by
  intro S order next selected originalAtom retainedSpectators retainedClocks density
  let μS := fun _ : S => (volume : Measure (PhasePoint d))
  let μT := fun _ : data.incidence.Atom => (volume : Measure ℝ)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have nextMember : originalAtom next ∈ retainedClocks :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (actualPrefix_next_coordinate_atom_fresh tree active incoming outgoing different
        ownIncoming ownOutgoing atom m hasNext).2⟩
  have hDensity : Measurable density :=
    measurable_prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q hv hr hQ m
  refine (finitePrefixIntegral_eq_density tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy common d fixed epsilon vectors radial Q m).trans ?_
  apply lintegral_congr
  intro residual
  apply lintegral_congr
  intro theta
  let F : (S → PhasePoint d) × (data.incidence.Atom → ℝ) → ℝ≥0∞ :=
    fun point => density (((residual, theta), point.1), point.2)
  have hFixedInput : Measurable (fun point : (S → PhasePoint d) ×
      (data.incidence.Atom → ℝ) => (((residual, theta), point.1), point.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hF : Measurable F := hDensity.comp hFixedInput
  let G : (S → PhasePoint d) × (data.incidence.Atom → ℝ) → ℝ≥0∞ :=
    fun point => ∫⁻ time : ℝ, F (point.1, Function.update point.2 (originalAtom next) time)
  have hNextInput : Measurable (fun point :
      ((S → PhasePoint d) × (data.incidence.Atom → ℝ)) × ℝ =>
      (point.1.1, Function.update point.1.2 (originalAtom next) point.2)) :=
    measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))
  have hG : Measurable G := (hF.comp hNextInput).lintegral_prod_right'
  calc
    _ = lmarginal μS retainedSpectators
        (fun sp => lmarginal μT (retainedClocks.erase (originalAtom next))
          (fun times => G (sp, times)) (fun _ => 0)) (fun _ => 0) := by
      apply congrArg (fun f : (S → PhasePoint d) → ℝ≥0∞ =>
        lmarginal μS retainedSpectators f (fun _ => 0))
      funext sp
      have hClockSlice : Measurable (fun times : data.incidence.Atom → ℝ => F (sp, times)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      exact congrFun (lmarginal_erase' (μ := μT)
        (fun times => F (sp, times)) hClockSlice nextMember) (fun _ => 0)
    _ = _ := by
      let JS := ↥retainedSpectators
      let JT := ↥(retainedClocks.erase (originalAtom next))
      have hSpectatorFill : Measurable (fun sp : JS → PhasePoint d =>
          Function.updateFinset (fun _ : S => (0 : PhasePoint d)) retainedSpectators sp) :=
        measurable_updateFinset
      have hClockFill : Measurable (fun times : JT → ℝ =>
          Function.updateFinset (fun _ : data.incidence.Atom => (0 : ℝ))
            (retainedClocks.erase (originalAtom next)) times) := measurable_updateFinset
      have hFilled : Measurable (fun point : (JS → PhasePoint d) × (JT → ℝ) =>
          G (Function.updateFinset (fun _ : S => (0 : PhasePoint d)) retainedSpectators point.1,
            Function.updateFinset (fun _ : data.incidence.Atom => (0 : ℝ))
              (retainedClocks.erase (originalAtom next)) point.2)) :=
        hG.comp ((hSpectatorFill.comp measurable_fst).prodMk
          (hClockFill.comp measurable_snd))
      change (∫⁻ sp : JS → PhasePoint d,
          (∫⁻ times : JT → ℝ,
            G (Function.updateFinset (fun _ : S => (0 : PhasePoint d)) retainedSpectators sp,
              Function.updateFinset (fun _ : data.incidence.Atom => (0 : ℝ))
                (retainedClocks.erase (originalAtom next)) times)
            ∂Measure.pi (fun _ : JT => (volume : Measure ℝ)))
          ∂Measure.pi (fun _ : JS => (volume : Measure (PhasePoint d)))) = _
      exact lintegral_lintegral_swap hFilled.aemeasurable

end

end Boltzmann.Molecule.ActualPrefixClockMarginal
