module

public import Boltzmann.Molecule.ActualPrefixClockMarginal
public import Boltzmann.Molecule.ActualPrefixPolarCoordinate
public import Boltzmann.Molecule.ActualPrefixPolarAppend
public import Boltzmann.Molecule.PrefixAngularPacking

/-!
# The actual finite native polar-prefix integral successor

The original clock marginal exposes the actual next coordinate. The
proved polar law and pointwise append identity replace it by precisely
one new attached angular tuple. Tonelli preserves the retained spectator
and original-clock marginals, and the scalar-one angular equivalence gives
the literal take-(m+1) integral. All measurability comes from the actual
joint prefix density and the original profile/test hypotheses.

The nativeIncoming argument is the local output of the SAME once-chosen
C2054/C2073 family, not a new source law. There is no L1, finite-mass,
factorization, contact or limit premise. ROOT alone compiles this draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFinitePrefixSuccessor

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTreeConsumedMasks ActualOrderedNativeElimination
open ActualOrderedComplementZero ActualFinitePrefixIntegral ActualPrefixJointDensity
open ActualPrefixClockMarginal ActualPrefixPolarCoordinate ActualPrefixPolarAppend
open ActualAttachedPrefixSuccessor ActualPrefixAngularMeasure PrefixAngularPacking
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}

/-- Only the concrete clock/spectator/angular Tonelli permutation used
below. The public consumer obtains its measurable function internally. -/
private theorem clock_spectator_angular
    {S T : Type*} [DecidableEq S] [DecidableEq T]
    (d : ℕ) (spectatorSet : Finset S) (clockSet : Finset T)
    (F : Angular d × ((S → PhasePoint d) × (T → ℝ)) → ℝ≥0∞)
    (hF : Measurable F) :
    lmarginal (fun _ : T => (volume : Measure ℝ)) clockSet
      (fun times => lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) spectatorSet
        (fun sp => ∫⁻ angular, F (angular, (sp, times)) ∂angularBaseMeasure d)
        (fun _ => 0)) (fun _ => 0) =
      ∫⁻ angular,
        lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) spectatorSet
          (fun sp => lmarginal (fun _ : T => (volume : Measure ℝ)) clockSet
            (fun times => F (angular, (sp, times))) (fun _ => 0)) (fun _ => 0)
        ∂angularBaseMeasure d := by
  let JS := ↥spectatorSet
  let JT := ↥clockSet
  let μS := Measure.pi (fun _ : JS => (volume : Measure (PhasePoint d)))
  let μT := Measure.pi (fun _ : JT => (volume : Measure ℝ))
  let fillS := fun sp : JS → PhasePoint d =>
    Function.updateFinset (fun _ : S => (0 : PhasePoint d)) spectatorSet sp
  let fillT := fun times : JT → ℝ =>
    Function.updateFinset (fun _ : T => (0 : ℝ)) clockSet times
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hs : Measurable fillS := measurable_updateFinset
  have ht : Measurable fillT := measurable_updateFinset
  let G : Angular d × ((JS → PhasePoint d) × (JT → ℝ)) → ℝ≥0∞ :=
    fun point => F (point.1, (fillS point.2.1, fillT point.2.2))
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    ((hs.comp measurable_snd.fst).prodMk (ht.comp measurable_snd.snd)))
  change (∫⁻ times : JT → ℝ,
      (∫⁻ sp : JS → PhasePoint d,
        (∫⁻ angular, G (angular, (sp, times)) ∂angularBaseMeasure d) ∂μS) ∂μT) =
    ∫⁻ angular, (∫⁻ sp : JS → PhasePoint d,
      (∫⁻ times : JT → ℝ, G (angular, (sp, times)) ∂μT) ∂μS) ∂angularBaseMeasure d
  calc
    _ = ∫⁻ times : JT → ℝ, (∫⁻ angular,
        (∫⁻ sp : JS → PhasePoint d, G (angular, (sp, times)) ∂μS)
        ∂angularBaseMeasure d) ∂μT := by
      apply lintegral_congr
      intro times
      have hSlice : Measurable (fun point : (JS → PhasePoint d) × Angular d =>
          G (point.2, (point.1, times))) :=
        hG.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
      exact lintegral_lintegral_swap hSlice.aemeasurable
    _ = ∫⁻ angular, (∫⁻ times : JT → ℝ,
        (∫⁻ sp : JS → PhasePoint d, G (angular, (sp, times)) ∂μS) ∂μT)
        ∂angularBaseMeasure d := by
      have hWhole : Measurable (fun point : ((JT → ℝ) × Angular d) ×
          (JS → PhasePoint d) => G (point.1.2, (point.2, point.1.1))) :=
        hG.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
      exact lintegral_lintegral_swap hWhole.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro angular
      have hSlice : Measurable (fun point : (JT → ℝ) × (JS → PhasePoint d) =>
          G (angular, (point.2, point.1))) :=
        hG.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
      exact lintegral_lintegral_swap hSlice.aemeasurable

/-- Pack the actual pointwise polar successor into the genuine next
angular measure, while retaining the SAME full original-clock input. -/
private theorem next_polar_eq_successor_angular
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (hd : 0 < d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (hQ : Measurable Q) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (nativeIncoming : ∀ (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
      let next := (selectedExecutionOrder tree active)[m]'hasNext
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) next.val
      (terminalPresentations tree common next.val (atom next)).incomingPhasePair native.1 =
        (roots.2 (copy next).1.val, Sum.elim roots.1 roots.2 (incoming next)))
    (residual : ↥active → PhasePoint d) (theta : PrefixIndex tree active m → Angular d)
    (times : data.incidence.Atom → ℝ) :
    let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected := fun i : ↥active => (⟨incoming i,
      incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let retained := (Finset.univ : Finset S) \ (order.take m).toFinset.image selected
    let density := prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q
    lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) retained
      (fun sp => ∫⁻ time : ℝ,
        density m (((residual, theta), sp), Function.update times (originalAtom next) time))
      (fun _ => 0) =
      lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) (retained.erase (selected next))
        (fun sp => ∫⁻ angular,
          density (m + 1)
            (((residual, prefixAngularEquiv tree active m hasNext d (theta, angular)), sp), times)
          ∂angularBaseMeasure d) (fun _ => 0) := by
  intro S order next selected originalAtom retained density
  have hDensity : Measurable (density (m + 1)) :=
    measurable_prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q hv hr hQ (m + 1)
  refine (lmarginal_actualPrefix_next_polar tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy common d hd fixed epsilon he vectors radial hv hr Q hQ residual
      m hasNext theta nativeIncoming times).trans ?_
  apply congrArg (fun f : (S → PhasePoint d) → ℝ≥0∞ =>
    lmarginal (fun _ : S => (volume : Measure (PhasePoint d)))
      (retained.erase (selected next)) f (fun _ => 0))
  funext sp
  let F : Angular d → ℝ≥0∞ := fun angular =>
    density (m + 1)
      (((residual, prefixAngularEquiv tree active m hasNext d (theta, angular)), sp), times)
  have hAngular : Measurable (fun angular : Angular d =>
      prefixAngularEquiv tree active m hasNext d (theta, angular)) :=
    (prefixAngularEquiv tree active m hasNext d).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hF : Measurable F := hDensity.comp
    (((measurable_const.prodMk hAngular).prodMk measurable_const).prodMk measurable_const)
  rw [lintegral_angularBaseMeasure d F hF]
  apply lintegral_congr
  intro velocity
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro radius
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro normal
  exact actualPrefix_polar_integrand_eq_succ tree active incoming outgoing different
    ownIncoming ownOutgoing atom copy common d fixed epsilon vectors radial Q residual m
      hasNext theta (velocity, time, radius, normal) sp times

/-- The genuine actual finite integral successor. The only local native
pair witness is the once-chosen producer's output at THIS actual next
terminal. Every measurable source/test needed for the swaps is derived. -/
theorem finitePrefixIntegral_succ
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (hd : 0 < d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (hQ : Measurable Q) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (nativeIncoming : ∀ (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
      let next := (selectedExecutionOrder tree active)[m]'hasNext
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) next.val
      (terminalPresentations tree common next.val (atom next)).incomingPhasePair native.1 =
        (roots.2 (copy next).1.val, Sum.elim roots.1 roots.2 (incoming next))) :
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q m =
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q (m + 1) := by
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let order := selectedExecutionOrder tree active
  let next := order[m]'hasNext
  let selected := fun i : ↥active => (⟨incoming i,
    incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
  let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let oldS := (Finset.univ : Finset S) \ (order.take m).toFinset.image selected
  let oldT := (Finset.univ : Finset data.incidence.Atom) \
    (order.take m).toFinset.image originalAtom
  let newS := (Finset.univ : Finset S) \ (order.take (m + 1)).toFinset.image selected
  let newT := (Finset.univ : Finset data.incidence.Atom) \
    (order.take (m + 1)).toFinset.image originalAtom
  let μS := fun _ : S => (volume : Measure (PhasePoint d))
  let μT := fun _ : data.incidence.Atom => (volume : Measure ℝ)
  let density := prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
    atom copy common d fixed epsilon vectors radial Q
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have setImages := actualPrefix_extracted_sets_succ tree active incoming outgoing different
    ownIncoming ownOutgoing atom m hasNext
  have spectatorSet : oldS.erase (selected next) = newS := by
    change ((Finset.univ : Finset S) \ (order.take m).toFinset.image selected).erase
      (selected next) = (Finset.univ : Finset S) \ (order.take (m + 1)).toFinset.image selected
    rw [setImages.1]
    ext value
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert]
    tauto
  have clockSet : oldT.erase (originalAtom next) = newT := by
    change ((Finset.univ : Finset data.incidence.Atom) \
      (order.take m).toFinset.image originalAtom).erase (originalAtom next) =
      (Finset.univ : Finset data.incidence.Atom) \ (order.take (m + 1)).toFinset.image originalAtom
    rw [setImages.2]
    ext value
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert]
    tauto
  have hDensity : Measurable (density (m + 1)) :=
    measurable_prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q hv hr hQ (m + 1)
  refine (finitePrefixIntegral_eq_next_clock_marginal tree active incoming outgoing different
    ownIncoming ownOutgoing atom copy common d fixed epsilon vectors radial Q hv hr hQ
      m hasNext).trans ?_
  rw [finitePrefixIntegral_eq_density tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy common d fixed epsilon vectors radial Q (m + 1)]
  apply lintegral_congr
  intro residual
  let K : (PrefixIndex tree active (m + 1) → Angular d) → ℝ≥0∞ := fun thetaSucc =>
    lmarginal μS newS (fun sp => lmarginal μT newT
      (fun times => density (m + 1) (((residual, thetaSucc), sp), times))
      (fun _ => 0)) (fun _ => 0)
  have hK : Measurable K := by
    let JS := ↥newS
    let JT := ↥newT
    have hSFill : Measurable (fun sp : JS → PhasePoint d =>
        Function.updateFinset (fun _ : S => (0 : PhasePoint d)) newS sp) :=
      measurable_updateFinset
    have hTFill : Measurable (fun times : JT → ℝ =>
        Function.updateFinset (fun _ : data.incidence.Atom => (0 : ℝ)) newT times) :=
      measurable_updateFinset
    have hFilled : Measurable (fun point :
        (((PrefixIndex tree active (m + 1) → Angular d) × (JS → PhasePoint d)) × (JT → ℝ)) =>
        density (m + 1)
          (((residual, point.1.1), Function.updateFinset
            (fun _ : S => (0 : PhasePoint d)) newS point.1.2),
            Function.updateFinset (fun _ : data.incidence.Atom => (0 : ℝ)) newT point.2)) :=
      hDensity.comp (((measurable_const.prodMk measurable_fst.fst).prodMk
        (hSFill.comp measurable_fst.snd)).prodMk (hTFill.comp measurable_snd))
    exact hFilled.lintegral_prod_right'.lintegral_prod_right'
  change (∫⁻ theta : PrefixIndex tree active m → Angular d,
      lmarginal μT (oldT.erase (originalAtom next))
        (fun times => lmarginal μS oldS
          (fun sp => ∫⁻ time : ℝ,
            density m (((residual, theta), sp), Function.update times (originalAtom next) time))
          (fun _ => 0)) (fun _ => 0)
      ∂Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d)) =
    ∫⁻ thetaSucc, K thetaSucc
      ∂Measure.pi (fun _ : PrefixIndex tree active (m + 1) => angularBaseMeasure d)
  refine Eq.trans ?_ (lintegral_prefixAngularEquiv tree active m hasNext d K hK).symm
  apply lintegral_congr
  intro theta
  let F : Angular d × ((S → PhasePoint d) × (data.incidence.Atom → ℝ)) → ℝ≥0∞ :=
    fun point => density (m + 1)
      (((residual, prefixAngularEquiv tree active m hasNext d (theta, point.1)),
        point.2.1), point.2.2)
  have hAngular : Measurable (fun angular : Angular d =>
      prefixAngularEquiv tree active m hasNext d (theta, angular)) :=
    (prefixAngularEquiv tree active m hasNext d).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hF : Measurable F := hDensity.comp
    (((measurable_const.prodMk (hAngular.comp measurable_fst)).prodMk
      measurable_snd.fst).prodMk measurable_snd.snd)
  calc
    _ = lmarginal μT (oldT.erase (originalAtom next))
        (fun times => lmarginal μS (oldS.erase (selected next))
          (fun sp => ∫⁻ angular, F (angular, (sp, times)) ∂angularBaseMeasure d)
          (fun _ => 0)) (fun _ => 0) := by
      apply congrArg (fun f : (data.incidence.Atom → ℝ) → ℝ≥0∞ =>
        lmarginal μT (oldT.erase (originalAtom next)) f (fun _ => 0))
      funext times
      exact next_polar_eq_successor_angular tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy common d hd fixed epsilon he vectors radial Q hv hr hQ
          m hasNext nativeIncoming residual theta times
    _ = ∫⁻ angular, lmarginal μS (oldS.erase (selected next))
        (fun sp => lmarginal μT (oldT.erase (originalAtom next))
          (fun times => F (angular, (sp, times))) (fun _ => 0)) (fun _ => 0)
        ∂angularBaseMeasure d :=
      clock_spectator_angular d (oldS.erase (selected next))
        (oldT.erase (originalAtom next)) F hF
    _ = _ := by
      rw [spectatorSet, clockSet]

end

end Boltzmann.Molecule.ActualFinitePrefixSuccessor
