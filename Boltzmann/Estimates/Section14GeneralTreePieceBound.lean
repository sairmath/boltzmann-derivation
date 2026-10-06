module

public import Boltzmann.Estimates.Section14GeneralTreeVelocityClock
public import Boltzmann.Estimates.Section14AngularGaussianClock
public import Boltzmann.Estimates.Section14RegularizedDensityIdentity

/-!
# Section 14: the every-phase weighted bound of a general `rho = 0` tree

Locked arXiv:2408.07818v3, Section 14.3 (the `rho = 0` sub-leading trees with
`|M|_p ≥ Lambda_ell`, paid by the time factor), Proposition 14.3 Part 3,
Proposition 9.8 and (14.9).

For an exact `T` representative `M` with `rho(M) = 0` (ANY single-root tree of
the class sum, not only the trees whose atoms all descend from the root atom)
and its root boundary `B`:

* `generalTree_source_majorant`: if the outgoing relative-speed product times a
  measurable weight is, almost everywhere on every backward fiber at the root
  phase `z`, at most `P` times the Gaussian of the free tops, then the
  normalized retained integral of the weight against any clock test is at most
  `P` times the clock integral times the `n`-th power of the native sphere and
  Gaussian mass. The proof inserts the good set on every fiber and passes to
  the pinned-line realization (`section14RootBoundary_retained_angular`), whose
  flux, free energy and clocks are read exactly.
* `generalTree_normalized_gaussian_bound`: with the exact-`T` source bound,
  the normalized retained Gaussian integral over the original strict clock
  domain is at most the general-tree clock factor times the mass power.
* `generalTree_piece_weighted_bound`: **the per-piece (14.28) estimate.** For
  every measurable test `q` dominated by the bottom Gaussian of weight
  `inWeight` and supported in the original strict clock domain, at EVERY output
  phase, `maxwellianWeight outWeight * density(q)` is at most
  `generalTreeClockFactor * mass(freeWeight)^n`, whenever
  `outWeight + 2 gamma ≤ inWeight` and `freeWeight + 2 gamma ≤ inWeight`,
  `gamma = beta / (10^5 L)`.

The bound is a supremum bound (every phase), as required by the Bol norm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory Kinetic BackwardPrefixSuccessor RegularJointBackwardAssembly
open RetainedFixedTopDisintegration
open scoped ENNReal BigOperators

noncomputable section

private theorem gaussian_product {n d : ℕ} (beta : ℝ) (velocities : Fin n → Velocity d) :
    ENNReal.ofReal (Real.exp (-beta * ∑ index, ‖velocities index‖ ^ 2)) =
      ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖velocities index‖ ^ 2)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)

/-- A complementary top tuple reads the literal fixed tuple at a fixed-top line. -/
theorem topSplit_symm_apply_fixed {N : RawIncidence} {d : ℕ} (path : N.LinePathWellFormed)
    (fixed : FixedTopPhase d N) (other : ComplementTopPhase d path) (line : N.Line)
    (member : (path.lineEnds.topEndOf line).1 ∈ N.fixedEndEdges) :
    (topSplit path).symm (fixed, other) line = fixed ⟨path.lineEnds.topEndOf line, member⟩ := by
  have readers := (topSplit path).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at readers
  have atEdge := congrFun (congrArg Prod.fst readers) ⟨path.lineEnds.topEndOf line, member⟩
  change (topSplit path).symm (fixed, other) (N.lineOfEdge (path.lineEnds.topEndOf line).1) =
    fixed ⟨path.lineEnds.topEndOf line, member⟩ at atEdge
  rw [path.lineEnds.lineOfEdge_topEndOf] at atEdge
  exact atEdge

section Piece

variable (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "root" => boundaryRootLine M uniqueRoot connected hasAtom
set_option quotPrecheck false in
local notation "State" => Definition73AllEdgeRealAssociatedVariables d
  (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence
set_option quotPrecheck false in
local notation "Lines" => Definition73LinePhaseConfiguration d
  (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- The root top is the fixed end of the root boundary. -/
theorem section14RootBoundary_root_fixed :
    ((B).wellFormed.linePathWellFormed.lineEnds.topEndOf root).1 ∈ (B).data.incidence.fixedEndEdges := by
  have member : root ∈ ({root} : Finset (B).data.incidence.Line) := Finset.mem_singleton_self root
  rw [← section14RootBoundary_fixedTopLines M uniqueRoot connected hasAtom] at member
  exact (Finset.mem_filter.mp member).2

/-- Every complementary top tuple reads the supplied root phase. -/
theorem section14RootBoundary_top_root (z : PhasePoint d)
    (other : ComplementTopPhase d (B).wellFormed.linePathWellFormed) :
    (topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other) root = z :=
  topSplit_symm_apply_fixed _ _ _ _ (section14RootBoundary_root_fixed M uniqueRoot connected hasAtom)

include rhoZero in
/-- **The general-tree source majorant.** If, on every backward fiber at the
root phase `z`, the outgoing relative-speed product times the weight `w` is
almost everywhere at most `P` times the Gaussian of the free tops, then the
normalized retained integral of `w` against the clock test `G` is at most `P`
times the clock integral of `G` times the `n`-th power of the native mass. -/
theorem generalTree_source_majorant (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    (freeWeight P : ℝ) (nonnegativeP : 0 ≤ P)
    (w : State → ℝ) (hw : Measurable w)
    (G : Definition73RealAtomTimes (B).data.incidence → ℝ≥0∞) (hG : Measurable G)
    (source : ∀ other : ComplementTopPhase d (B).wellFormed.linePathWellFormed,
      ∀ᵐ state ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
          ((topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other)),
        (∏ atom : (B).data.incidence.Atom,
          (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) * w state ≤
          P * Real.exp (-freeWeight * ∑ line ∈ Finset.univ \ {root},
            ‖((topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other) line).2‖ ^ 2)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (w state) * G state.2
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) ≤
      ENNReal.ofReal P * ((∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) *
        Estimates.collisionLocalizationMass freeWeight d ^ M.data.incidence.atomCount) := by
  let path := (B).wellFormed.linePathWellFormed
  let speed := fun state : State => ∏ atom : (B).data.incidence.Atom,
    (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 - (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)
  let energy := fun Y : Lines => ∑ line ∈ Finset.univ \ {root}, ‖(Y line).2‖ ^ 2
  let good : Set (Lines × State) :=
    {point | speed point.2 * w point.2 ≤ P * Real.exp (-freeWeight * energy point.1)}
  have hspeed : Measurable speed := by dsimp only [speed]; fun_prop
  have henergy : Measurable energy := by dsimp only [energy]; fun_prop
  have hgood : MeasurableSet good := measurableSet_le
    ((hspeed.comp measurable_snd).mul (hw.comp measurable_snd))
    (measurable_const.mul ((measurable_const.mul (henergy.comp measurable_fst)).exp))
  let test := fun state : State => ENNReal.ofReal (w state) * G state.2
  have htest : Measurable test := hw.ennreal_ofReal.mul (hG.comp measurable_snd)
  let restricted := fun point : Lines × State => if point ∈ good then test point.2 else 0
  have hrestricted : Measurable restricted := (htest.comp measurable_snd).piecewise hgood measurable_const
  have insertion : (∫⁻ state, test state ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => z)) =
      ∫⁻ other, ∫⁻ state, restricted ((topSplit path).symm ((fun _ => z), other), state)
        ∂backwardRegularStateKernel schedule path presentations epsilon ((topSplit path).symm ((fun _ => z), other))
        ∂(volume : Measure (ComplementTopPhase d path)) := by
    rw [lintegral_retainedFixedTopKernel schedule path presentations epsilon (fun _ => z) htest]
    apply lintegral_congr
    intro other
    apply lintegral_congr_ae
    filter_upwards [source other] with state bound
    exact (ite_eq_left bound).symm
  have angular := section14RootBoundary_retained_angular M uniqueRoot connected hasAtom rhoZero schedule
    presentations hd he z hrestricted
  let realized := fun parameters : Fin (B).data.incidence.atomCount → Parameters =>
    generalTreeRealize schedule path presentations epsilon (B).data.incidence.atomCount le_rfl {root}
      (fun _ => z) parameters
  let raw := fun parameters : Fin (B).data.incidence.atomCount → Parameters =>
    terminalStateMeasurableEquiv schedule path presentations (realized parameters).1.2
  have tree := section14RootBoundary_prefixTree M uniqueRoot connected hasAtom rhoZero schedule presentations
  have transversal := section14RootBoundary_prefixTransversal M uniqueRoot connected hasAtom schedule presentations
  have bound (parameters : Fin (B).data.incidence.atomCount → Parameters) :
      (realized parameters).2 * restricted ((realized parameters).1.1, raw parameters) ≤
        ENNReal.ofReal P * (G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-freeWeight * ‖(parameters index).2.2‖ ^ 2))) := by
    have clocks := generalTreeRealize_raw_clocks schedule path presentations epsilon {root} (fun _ => z) parameters
    have energies := generalTreeRealize_free_energy schedule path presentations tree he
      (B).data.incidence.atomCount le_rfl {root} transversal (fun _ => z) parameters
    by_cases inside : ((realized parameters).1.1, raw parameters) ∈ good
    · change (realized parameters).2 * (if _ then test (raw parameters) else 0) ≤ _
      rw [ite_eq_left inside]
      have nonnegativeSpeed : 0 ≤ speed (raw parameters) := Finset.prod_nonneg fun _ _ => by positivity
      have product : ENNReal.ofReal (speed (raw parameters)) =
          ∏ atom : (B).data.incidence.Atom,
            ENNReal.ofReal (1 + ‖((raw parameters).1 ((presentations atom).topEdgeAtSlot 0)).2 -
              ((raw parameters).1 ((presentations atom).topEdgeAtSlot 1)).2‖) :=
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)
      have flux := (generalTreeRealize_raw_flux_le schedule path presentations he {root} (fun _ => z)
        parameters).trans_eq product.symm
      have weight : (realized parameters).2 * ENNReal.ofReal (w (raw parameters)) ≤
          ENNReal.ofReal P * ENNReal.ofReal (Real.exp (-freeWeight * energy (realized parameters).1.1)) := by
        calc
          _ ≤ ENNReal.ofReal (speed (raw parameters)) * ENNReal.ofReal (w (raw parameters)) :=
            mul_le_mul_left flux _
          _ = ENNReal.ofReal (speed (raw parameters) * w (raw parameters)) :=
            (ENNReal.ofReal_mul nonnegativeSpeed).symm
          _ ≤ ENNReal.ofReal (P * Real.exp (-freeWeight * energy (realized parameters).1.1)) :=
            ENNReal.ofReal_le_ofReal inside
          _ = _ := ENNReal.ofReal_mul nonnegativeP
      have gaussian : ENNReal.ofReal (Real.exp (-freeWeight * energy (realized parameters).1.1)) =
          ∏ index, ENNReal.ofReal (Real.exp (-freeWeight * ‖(parameters index).2.2‖ ^ 2)) :=
        (congrArg (fun value : ℝ => ENNReal.ofReal (Real.exp (-freeWeight * value))) energies).trans
          (gaussian_product freeWeight (fun index => (parameters index).2.2))
      calc
        _ = ((realized parameters).2 * ENNReal.ofReal (w (raw parameters))) * G (raw parameters).2 :=
          (mul_assoc _ _ _).symm
        _ ≤ (ENNReal.ofReal P * ENNReal.ofReal (Real.exp (-freeWeight * energy (realized parameters).1.1))) *
            G (raw parameters).2 := mul_le_mul_left weight _
        _ = _ := by rw [gaussian, show (raw parameters).2 = _ from clocks]; ac_rfl
    · change (realized parameters).2 * (if _ then test (raw parameters) else 0) ≤ _
      rw [ite_eq_right inside, mul_zero]
      exact zero_le
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
        ∫⁻ other, ∫⁻ state, restricted ((topSplit path).symm ((fun _ => z), other), state)
          ∂backwardRegularStateKernel schedule path presentations epsilon ((topSplit path).symm ((fun _ => z), other))
          ∂(volume : Measure (ComplementTopPhase d path)) := by
      rw [← insertion]
    _ = ∫⁻ parameters : Fin (B).data.incidence.atomCount → Parameters,
        (realized parameters).2 * restricted ((realized parameters).1.1, raw parameters)
        ∂Measure.pi (fun _ : Fin (B).data.incidence.atomCount => Measure.prod (volume : Measure ℝ)
          (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) := angular
    _ ≤ ∫⁻ parameters : Fin (B).data.incidence.atomCount → Parameters,
        ENNReal.ofReal P * (G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-freeWeight * ‖(parameters index).2.2‖ ^ 2)))
        ∂Measure.pi (fun _ : Fin (B).data.incidence.atomCount => Measure.prod (volume : Measure ℝ)
          (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) :=
      lintegral_mono bound
    _ = ENNReal.ofReal P * ∫⁻ parameters : Fin (B).data.incidence.atomCount → Parameters,
        G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-freeWeight * ‖(parameters index).2.2‖ ^ 2))
        ∂Measure.pi (fun _ : Fin (B).data.incidence.atomCount => Measure.prod (volume : Measure ℝ)
          (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal P * value)
      (section14_lintegral_angular_gaussian_wholeClock schedule d freeWeight hG)

include member rhoZero in
/-- **The normalized Gaussian bound of a general `rho = 0` tree.** At every
root phase `z`, the normalized retained integral of the input Gaussian of
weight `inWeight` with the output root weight, over the original strict clock
domain, is at most the general-tree clock factor times the `n`-th power of the
native mass of weight `freeWeight`. -/
theorem generalTree_normalized_gaussian_bound (hd : 0 < d) {beta : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    {epsilon : ℝ} (he : 0 < epsilon) {inWeight outWeight freeWeight : ℝ}
    (gapOut : outWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight)
    (gapFree : freeWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight) (z : PhasePoint d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (Real.exp (-inWeight *
          (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) + outWeight * ‖z.2‖ ^ 2)) *
        (if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then 1 else 0)
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) ≤
      ENNReal.ofReal (generalTreeClockFactor p.L p.recollisionCap T beta tau.1 M.data.incidence.atomCount) *
        Estimates.collisionLocalizationMass freeWeight d ^ M.data.incidence.atomCount := by
  obtain ⟨P, nonnegativeP, source, clock⟩ := section14GeneralTree_top_source p M member uniqueRoot connected
    hasAtom rhoZero schedule presentations (d := d) betaPositive betaUpper tau timeBudget he gapOut gapFree
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  let G : Definition73RealAtomTimes (B).data.incidence → ℝ≥0∞ := fun times => if times ∈ D then 1 else 0
  have hD : MeasurableSet D := measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau
  have hG : Measurable G := measurable_const.piecewise hD measurable_const
  let w := fun state : State => Real.exp (-inWeight *
    (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) + outWeight * ‖z.2‖ ^ 2)
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have main := generalTree_source_majorant M uniqueRoot connected hasAtom rhoZero schedule presentations hd he z
    freeWeight P nonnegativeP w hw G hG (fun other => by
      filter_upwards [source ((topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other))]
        with state bound
      rw [section14RootBoundary_top_root M uniqueRoot connected hasAtom z other] at bound
      exact bound)
  have volumeEq : (∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) =
      definition73RealAtomTimeLebesgueVolume (B).data.incidence D := by
    change (∫⁻ times, D.indicator (fun _ => (1 : ℝ≥0∞)) times
      ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) = _
    rw [lintegral_indicator hD, setLIntegral_one]
  refine main.trans ?_
  rw [volumeEq, ← mul_assoc, clock]

include member rhoZero in
/-- **The per-piece (14.28) estimate of a general `rho = 0` tree.** For every
measurable test `q` dominated by the bottom Gaussian of weight `inWeight` and
supported in the original strict clock domain, at EVERY output phase the
Maxwellian-weighted regularized density is at most the general-tree clock
factor times the `n`-th power of the native mass of weight `freeWeight`. -/
theorem generalTree_piece_weighted_bound (hd : 0 < d) {beta : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    {epsilon : ℝ} (he : 0 < epsilon) {inWeight outWeight freeWeight : ℝ}
    (gapOut : outWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight)
    (gapFree : freeWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight) (query : ℝ)
    (q : State → ℝ≥0∞) (hq : Measurable q)
    (gaussian : ∀ state, q state ≤ ENNReal.ofReal (Real.exp (-inWeight *
      ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)))
    (domain : ∀ state, q state ≠ 0 → state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau)
    (phase : PhasePoint d) :
    maxwellianWeight outWeight phase *
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query q
          phase ≤
      ENNReal.ofReal (generalTreeClockFactor p.L p.recollisionCap T beta tau.1 M.data.incidence.atomCount) *
        Estimates.collisionLocalizationMass freeWeight d ^ M.data.incidence.atomCount := by
  rw [M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom schedule presentations he
    query q hq phase]
  have actual := generalTree_normalized_gaussian_bound p M member uniqueRoot connected hasAtom rhoZero schedule
    presentations hd betaPositive betaUpper tau timeBudget he gapOut gapFree (freeTransport (-query) phase)
  refine le_trans ?_ actual
  rw [mul_left_comm]
  gcongr
  rw [← lintegral_const_mul' (maxwellianWeight outWeight phase) q
    (by unfold maxwellianWeight; exact ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro state
  dsimp only
  by_cases zero : q state = 0
  · rw [zero, mul_zero]
    exact zero_le
  · rw [ite_eq_left (domain state zero), mul_one]
    calc
      maxwellianWeight outWeight phase * q state ≤
          ENNReal.ofReal (Real.exp (outWeight * ‖phase.2‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-inWeight *
              ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
        unfold maxwellianWeight
        gcongr
        exact gaussian state
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        change _ = _ + outWeight * ‖phase.2‖ ^ 2
        ring

end Piece

end

end Boltzmann.Molecule.Section14GeneralTree
