module

public import Boltzmann.Estimates.Section14FirstLayerInputBol
public import Boltzmann.Estimates.Section14OriginalTreeSurfaceFatou
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Order.Filter.ENNReal

/-!
# Proposition 14.4: the no-log zero-radius original tree estimate (14.19)

The uniform positive-radius first-layer estimate passes through the actual
surface Fatou comparison. The Bol norm uses ordinary all-velocity suprema;
its countable lattice sum and each supremum are handled before taking the
lower limit. The positive approximation sequence is constructed internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators Topology
noncomputable section

private theorem bol_liminf {d : ℕ} (beta : ℝ)
    (f : PhasePoint d → ℝ≥0∞) (sequence : ℕ → PhasePoint d → ℝ≥0∞)
    (pointwise : ∀ phase, f phase ≤ Filter.liminf (fun index => sequence index phase) Filter.atTop) :
    bolNorm beta f ≤ Filter.liminf (fun index => bolNorm beta (sequence index)) Filter.atTop := by
  have cellBound (cell : Fin d → ℤ) : bolLocalSup beta f cell ≤
      Filter.liminf (fun index => bolLocalSup beta (sequence index) cell) Filter.atTop := by
    apply iSup_le
    intro phase
    change maxwellianWeight beta phase.1 * f phase.1 ≤ _
    calc
      _ ≤ maxwellianWeight beta phase.1 * Filter.liminf (fun index => sequence index phase.1) Filter.atTop :=
        mul_le_mul_right (pointwise phase.1) _
      _ = Filter.liminf (fun index => maxwellianWeight beta phase.1 * sequence index phase.1) Filter.atTop :=
        (ENNReal.liminf_const_mul_of_ne_top (show maxwellianWeight beta phase.1 ≠ ⊤ from ENNReal.ofReal_ne_top)).symm
      _ ≤ _ := Filter.liminf_le_liminf (Filter.Eventually.of_forall fun index =>
        le_iSup (fun point : {z : PhasePoint d // ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} =>
          bolIntegrand beta (sequence index) point.1) phase)
  calc
    _ ≤ ∑' cell : Fin d → ℤ, Filter.liminf (fun index => bolLocalSup beta (sequence index) cell) Filter.atTop :=
      ENNReal.tsum_le_tsum cellBound
    _ ≤ _ := by
      have fatou := lintegral_liminf_le (u := Filter.atTop) (μ := (Measure.count : Measure (Fin d → ℤ)))
        (fun index : ℕ => measurable_of_countable (fun cell : Fin d → ℤ => bolLocalSup beta (sequence index) cell))
      simpa only [lintegral_count, bolNorm] using fatou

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
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

include allDescendants rhoZero in
/-- The absolute original zero-radius surface integral obeys the full
(14.19) bound in the paper's first-layer time frame. C depends only on
d,T,beta, with neither a logarithmic loss nor an epsilon parameter.
All ordinary velocity suprema, original input factors and whole D remain. -/
theorem section14_originalTree_zero_input_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤) :
    bolNorm (section14IntermediateBeta L beta previous)
      (fun phase : PhasePoint d => ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => freeTransport (-(tau.1 : ℝ)) phase) parameters
        realized.2 * (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈
          definition73RealAssociatedTimeDomain (B).data.layers tau then
          ∏ edge, ENNReal.ofReal |h edge (realized.1.2.1 edge)| else 0)
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) ≤
      ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
        ∏ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) := by
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  have hD : MeasurableSet D := measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau
  let inputs := fun (edge : (B).data.incidence.BottomEnd) (phase : PhasePoint d) => ENNReal.ofReal |h edge phase|
  let Q := fun state : State => if state.2 ∈ D then ∏ edge, inputs edge (state.1 edge.1) else 0
  have hQ : Measurable Q := by
    apply Measurable.ite (hD.preimage measurable_snd)
    · apply Finset.measurable_prod
      intro edge _
      exact (measurable edge).abs.ennreal_ofReal.comp (by fun_prop)
    · exact measurable_const
  have inputBound (state : State) : Q state ≤ ∏ edge, inputs edge (state.1 edge.1) := by
    dsimp only [Q]
    split_ifs
    · exact le_rfl
    · exact zero_le
  have domain (state : State) (nonzero : Q state ≠ 0) : state.2 ∈ D := by
    by_contra outside
    exact nonzero (ite_eq_right outside)
  let epsilon := fun index : ℕ => (1 : ℝ) / (index + 1)
  have positive (index) : 0 < epsilon index := by dsimp only [epsilon]; positivity
  let density := fun index : ℕ => M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom
    schedule presentations (epsilon index) (tau.1 : ℝ) Q
  let zeroDensity := fun phase : PhasePoint d => ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
    let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => freeTransport (-(tau.1 : ℝ)) phase) parameters
    realized.2 * (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D then
      ∏ edge, ENNReal.ofReal |h edge (realized.1.2.1 edge)| else 0)
    ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)
  have pointwise (phase : PhasePoint d) : zeroDensity phase ≤ Filter.liminf (fun index => density index phase) Filter.atTop :=
    M.section14_originalTree_zero_input_le_retained_liminf uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd (freeTransport (-(tau.1 : ℝ)) phase) D hD h measurable spatial
      epsilon positive tendsto_one_div_add_atTop_nhds_zero_nat
  have bounded (index : ℕ) := M.section14_originalTree_firstLayer_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer (positive index) previous inRange
    inputs finite Q hQ inputBound domain
  exact (bol_liminf (section14IntermediateBeta L beta previous) zeroDensity density pointwise).trans
    ((Filter.liminf_le_liminf (Filter.Eventually.of_forall bounded)).trans_eq (Filter.liminf_const _))

end
end Boltzmann.Molecule.LabeledMolecule
