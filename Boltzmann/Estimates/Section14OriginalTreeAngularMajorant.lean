module

public import Boltzmann.Estimates.Section14OriginalTreeTopSpeedGaussian
public import Boltzmann.Estimates.Section14OriginalTreeNormalizedAngular
public import Boltzmann.Estimates.Section14AngularGaussianClock
public import Boltzmann.Molecule.Section14OriginalTreeAngularFlux

/-!
# Section 14: actual normalized tree integral Gaussian and whole-clock bound

Insert the measurable good set of the already proved EVERY-input source
Gaussian estimate before using the exact original angular identity. The
actual native flux product is bounded once by the same raw outgoing pair
speeds. Its complete free energy and clocks are read exactly. Ordinary
Gaussian integration then retains the ORIGINAL whole time volume and its
same proved prefactor. No division by flux or weighted-to-unweighted AE
step is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal BigOperators

noncomputable section

private theorem gaussian_product {n d : ℕ} (beta : ℝ) (velocities : Fin n → Velocity d) :
    ENNReal.ofReal (Real.exp (-beta * ∑ index, ‖velocities index‖ ^ 2)) =
      ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖velocities index‖ ^ 2)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

private theorem source_majorant
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    (beta P : ℝ) (nonnegativeP : 0 ≤ P)
    (w : State → ℝ) (hw : Measurable w)
    (G : Definition73RealAtomTimes (B).data.incidence → ℝ≥0∞) (hG : Measurable G)
    (source : ∀ free : M.data.incidence.Atom → PhasePoint d,
      let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free
      ∀ᵐ state ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon top,
        (∏ atom : (B).data.incidence.Atom,
          (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 - (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) * w state ≤
          P * Real.exp (-beta * ∑ index : Fin M.data.incidence.atomCount,
            ‖(top (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index)).2‖ ^ 2)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (w state) * G state.2
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) ≤
      ENNReal.ofReal P * ((∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) *
        Estimates.collisionLocalizationMass beta d ^ M.data.incidence.atomCount) := by
  let speed := fun state : State => ∏ atom : (B).data.incidence.Atom,
    (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 - (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)
  let energy := fun top : Lines => ∑ index : Fin M.data.incidence.atomCount,
    ‖(top (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index)).2‖ ^ 2
  let good : Set (Lines × State) := {point | speed point.2 * w point.2 ≤ P * Real.exp (-beta * energy point.1)}
  have hspeed : Measurable speed := by dsimp only [speed]; fun_prop
  have henergy : Measurable energy := by dsimp only [energy]; fun_prop
  have hgood : MeasurableSet good := measurableSet_le
    ((hspeed.comp measurable_snd).mul (hw.comp measurable_snd))
    (measurable_const.mul ((measurable_const.mul (henergy.comp measurable_fst)).exp))
  let test := fun state : State => ENNReal.ofReal (w state) * G state.2
  have htest : Measurable test := hw.ennreal_ofReal.mul (hG.comp measurable_snd)
  let restricted := fun point : Lines × State => if point ∈ good then test point.2 else 0
  have hrestricted : Measurable restricted := (htest.comp measurable_snd).piecewise hgood measurable_const
  let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
  have insertion : (∫⁻ state, test state
      ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) =
      ∫⁻ free : M.data.incidence.Atom → PhasePoint d,
        let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free
        ∫⁻ state, restricted (top, state)
          ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon top := by
    refine (M.section14_lintegral_originalTree_retained uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon z test htest).trans ?_
    apply lintegral_congr
    intro free
    apply lintegral_congr_ae
    filter_upwards [source free] with state bound
    exact (ite_eq_left bound).symm
  let realized := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
  let raw : (Fin M.data.incidence.atomCount → Parameters) → State := fun parameters =>
    terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations (realized parameters).1.2
  have angular := M.section14_lintegral_originalTree_top_raw_angular uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd he z hrestricted
  have normalized := congrArg (fun value : ℝ≥0∞ => prefactor * value) angular
  change prefactor * _ = prefactor * (ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount * _) at normalized
  rw [← mul_assoc, show prefactor * ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount = 1 from
    M.section14OriginalTree_ofReal_epsilonFactor_cancel uniqueRoot connected hasAtom rhoZero d he, one_mul] at normalized
  have bound (parameters : Fin M.data.incidence.atomCount → Parameters) :
      (realized parameters).2 * restricted ((realized parameters).1.1, raw parameters) ≤
        ENNReal.ofReal P * (G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖(parameters index).2.2‖ ^ 2))) := by
    have clocks := M.section14OriginalTreeAngularRealization_raw_clocks uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon (fun _ => z) parameters
    have energies := M.section14OriginalTreeAngularRealization_free_energy uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
    by_cases member : ((realized parameters).1.1, raw parameters) ∈ good
    · change (realized parameters).2 * (if _ then test (raw parameters) else 0) ≤ _
      rw [ite_eq_left member]
      have nonnegativeSpeed : 0 ≤ speed (raw parameters) := Finset.prod_nonneg fun _ _ => by positivity
      have product : ENNReal.ofReal (speed (raw parameters)) =
          ∏ atom : (B).data.incidence.Atom,
            ENNReal.ofReal (1 + ‖((raw parameters).1 ((presentations atom).topEdgeAtSlot 0)).2 -
              ((raw parameters).1 ((presentations atom).topEdgeAtSlot 1)).2‖) :=
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)
      have flux := (M.section14OriginalTreeAngularRealization_raw_flux_le uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon (fun _ => z) parameters).trans_eq product.symm
      have weight : (realized parameters).2 * ENNReal.ofReal (w (raw parameters)) ≤
          ENNReal.ofReal P * ENNReal.ofReal (Real.exp (-beta * energy (realized parameters).1.1)) := by
        calc
          _ ≤ ENNReal.ofReal (speed (raw parameters)) * ENNReal.ofReal (w (raw parameters)) := mul_le_mul_left flux _
          _ = ENNReal.ofReal (speed (raw parameters) * w (raw parameters)) := (ENNReal.ofReal_mul nonnegativeSpeed).symm
          _ ≤ ENNReal.ofReal (P * Real.exp (-beta * energy (realized parameters).1.1)) := ENNReal.ofReal_le_ofReal member
          _ = _ := ENNReal.ofReal_mul nonnegativeP
      have gaussian : ENNReal.ofReal (Real.exp (-beta * energy (realized parameters).1.1)) =
          ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖(parameters index).2.2‖ ^ 2)) :=
        (congrArg (fun value : ℝ => ENNReal.ofReal (Real.exp (-beta * value))) energies).trans
          (gaussian_product beta (fun index => (parameters index).2.2))
      calc
        _ = ((realized parameters).2 * ENNReal.ofReal (w (raw parameters))) * G (raw parameters).2 := (mul_assoc _ _ _).symm
        _ ≤ (ENNReal.ofReal P * ENNReal.ofReal (Real.exp (-beta * energy (realized parameters).1.1))) * G (raw parameters).2 :=
          mul_le_mul_left weight _
        _ = _ := by rw [gaussian, show (raw parameters).2 = _ from clocks]; ac_rfl
    · change (realized parameters).2 * (if _ then test (raw parameters) else 0) ≤ _
      rw [ite_eq_right member, mul_zero]
      exact zero_le
  calc
    _ = ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        (realized parameters).2 * restricted ((realized parameters).1.1, raw parameters)
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) :=
      (congrArg (fun value : ℝ≥0∞ => prefactor * value) insertion).trans normalized
    _ ≤ ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        ENNReal.ofReal P * (G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖(parameters index).2.2‖ ^ 2)))
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := lintegral_mono bound
    _ = ENNReal.ofReal P * ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
          ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖(parameters index).2.2‖ ^ 2))
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal P * value)
      (section14_lintegral_angular_gaussian_wholeClock schedule d beta hG)

include allDescendants rhoZero in
/-- The actual normalized tree Gaussian integral over the ORIGINAL whole
strict clock domain has the paper's square-root-tau power, at EVERY root.
The prefactor and all source-AE bounds are produced internally. -/
theorem section14_originalTree_normalized_gaussian_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (z : PhasePoint d) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
          (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
          section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2)) *
        (if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then 1 else 0)
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) ≤
      Estimates.collisionLocalizationMass (section14IntermediateBeta L beta previous) d ^ M.data.incidence.atomCount *
        ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
  dsimp only
  let b := section14IntermediateBeta L beta previous
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  let G : Definition73RealAtomTimes (B).data.incidence → ℝ≥0∞ := fun times => if times ∈ D then 1 else 0
  have hD : MeasurableSet D := measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau
  have hG : Measurable G := measurable_const.piecewise hD measurable_const
  let w := fun state : State => Real.exp (-(Boltzmann.layerBeta L beta previous) *
    (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) + b * ‖z.2‖ ^ 2)
  have hw : Measurable w := by dsimp only [w]; fun_prop
  obtain ⟨P, one, source, clock⟩ := M.section14_originalTree_top_speed_gaussian_clock uniqueRoot connected hasAtom allDescendants rhoZero
    positiveLayers betaPositive largeLayers schedule presentations tau timeBudget layer singleLayer he previous
  have main := source_majorant M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations hd he z b P
    (le_trans zero_le_one one) w hw G hG (source z)
  have volume : (∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) =
      definition73RealAtomTimeLebesgueVolume (B).data.incidence D := by
    change (∫⁻ times, D.indicator (fun _ => (1 : ℝ≥0∞)) times ∂definition73RealAtomTimeLebesgueVolume (B).data.incidence) = _
    rw [lintegral_indicator hD, setLIntegral_one]
  refine main.trans ?_
  rw [volume]
  calc
    _ = Estimates.collisionLocalizationMass b d ^ M.data.incidence.atomCount *
        (ENNReal.ofReal P * definition73RealAtomTimeLebesgueVolume (B).data.incidence D) := by ac_rfl
    _ ≤ _ := mul_le_mul_right clock _

end

end Boltzmann.Molecule.LabeledMolecule
