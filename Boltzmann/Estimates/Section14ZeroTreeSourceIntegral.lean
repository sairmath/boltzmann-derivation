module

public import Boltzmann.Molecule.Section14ZeroTreeInputSource
public import Boltzmann.Estimates.Section14ZeroSignedInputBol

/-! # Equation (14.18): actual source identification and every-root integrability -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators Topology
noncomputable section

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

/-- The existing integral (14.18) is exactly the integral of its literal
whole signed source. This only names the already existing integrand. -/
theorem section14ZeroTreeInputIntegral_eq_source (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations tau time h rootPhase =
      ∫ parameters, M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations tau time h rootPhase parameters
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := rfl

/-- Absolute integrability of the actual original source at every root
phase, produced by the already proved (14.19), for later signed Fubini. -/
theorem integrable_section14ZeroTreeInputSource
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (rootPhase : PhasePoint d) :
    Integrable (M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations tau time h rootPhase)
      (Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) := by
  have actual := M.section14_zero_signed_inputProduct_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time
    h measurable spatial finite
  have atRoot := actual.1 (freeTransport (tau.1 : ℝ) rootPhase)
  unfold section14ZeroTreeInputSource
  simpa only [← freeTransport_add, neg_add_cancel, freeTransport_zero] using atRoot

end
end Boltzmann.Molecule.LabeledMolecule
