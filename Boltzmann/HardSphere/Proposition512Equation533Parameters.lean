module

public import Boltzmann.HardSphere.Remark513Equation532Integral
public import Boltzmann.HardSphere.TruncatedCorrelation
public import Boltzmann.Molecule.CumulantFormula

/-!
# Section-4 parameters and densities for Proposition 5.12

Equation (5.33) uses the Section-4 truncated correlation at two consecutive
discrete times and the Section-5 molecule caps at the current positive layer.
This file records those exact parameter conversions.

A zero-based index `i : Fin L` represents paper layer `i + 1`.  Its previous
and current indices in `[0, L]`, the positive layer width, and the
Definition-5.7 cap pair are constructed from one `Definition48Parameters`
value.  The equation-(5.32) density interface is instantiated by a constant-
in-time snapshot of the preceding truncated correlation.  This is deliberate:
equation (5.32) reads the family only at `(ell - 1) * tau`, and no unsupported
continuous-time evolution is asserted.

No density symmetry, integrability, molecule expansion, recurrence identity,
or error estimate is proved here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Layer and cap conversions -/

/-- The current element of `[0, L]` represented by the zero-based positive
layer index `i`. -/
def definition48CurrentLayerOfFin {L : ℕ} (i : Fin L) :
    Definition48LayerIndex L :=
  ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩

/-- The Section-5 cap pair `(Lambda_ell, Gamma)` at paper layer `i + 1`. -/
def Definition48Parameters.definition57ParametersAt
    (parameters : Definition48Parameters) (i : Fin parameters.L) :
    Definition57Parameters where
  Lambda := parameters.Lambda (definition48PositiveLayerOfFin i)
  Gamma := parameters.Gamma

/-- The strictly positive layer width required by the associated-transport
and equation-(5.32) interfaces. -/
def Definition48Parameters.positiveLayerWidth
    (parameters : Definition48Parameters) : PositiveLayerWidth :=
  ⟨parameters.tau, parameters.tau_positive⟩

@[simp]
theorem Definition48Parameters.definition57ParametersAt_Lambda
    (parameters : Definition48Parameters) (i : Fin parameters.L) :
    (parameters.definition57ParametersAt i).Lambda =
      parameters.Lambda (definition48PositiveLayerOfFin i) :=
  rfl

@[simp]
theorem Definition48Parameters.definition57ParametersAt_Gamma
    (parameters : Definition48Parameters) (i : Fin parameters.L) :
    (parameters.definition57ParametersAt i).Gamma = parameters.Gamma :=
  rfl

@[simp]
theorem Definition48Parameters.positiveLayerWidth_value
    (parameters : Definition48Parameters) :
    parameters.positiveLayerWidth.1 = parameters.tau :=
  rfl

@[simp]
theorem definition48CurrentLayerOfFin_value {L : ℕ} (i : Fin L) :
    (definition48CurrentLayerOfFin i).1 = i.1 + 1 :=
  rfl

@[simp]
theorem definition48PreviousLayerOfFin_value {L : ℕ} (i : Fin L) :
    (definition48PreviousLayerOfFin i).1 = i.1 :=
  rfl

/-- The equation-(5.32) input time at paper layer `i + 1` is exactly the
preceding discrete Section-4 time `i * tau`. -/
theorem definition53LayerStart_eq_previousLayerTime
    (parameters : Definition48Parameters) (i : Fin parameters.L) :
    definition53LayerStart (i.1 + 1) parameters.tau =
      parameters.layerTime (definition48PreviousLayerOfFin i) := by
  simp [definition53LayerStart, Definition48Parameters.layerTime]

/-- Advancing the local one-layer clock through one full width reaches the
current discrete time `(i + 1) * tau`. -/
theorem definition53AbsoluteTime_tau_eq_currentLayerTime
    (parameters : Definition48Parameters) (i : Fin parameters.L) :
    definition53AbsoluteTime (i.1 + 1) parameters.tau parameters.tau =
      parameters.layerTime (definition48CurrentLayerOfFin i) := by
  simp [definition53AbsoluteTime, definition53LayerStart,
    Definition48Parameters.layerTime, add_mul]

/-! ## The epsilon prefactor in equation (5.39) -/

/-- The grand-canonical rescaling at `s` roots multiplied by the
`|M|_p`-particle factor obtained after complement integration is exactly the
equation-(5.32) non-root prefactor.  The root-label hypothesis supplies the
identity `|M|_(p minus r) = |M|_p - s`; positivity of `epsilon` excludes the
undefined zero-base integer-power algebra. -/
theorem definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (M : LabeledMolecule) (s : ℕ)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    epsilon ^ (s * (d - 1)) *
        epsilon ^
          (-(((d - 1) * M.data.incidence.particleLineNumber : ℕ) : ℤ)) =
      associatedIntegralEpsilonFactor d M.data epsilon := by
  have s_le_particleLineNumber :
      s ≤ M.data.incidence.particleLineNumber :=
    rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc M s rootLabels
  unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
  rw [nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    M s rootLabels]
  calc
    epsilon ^ (s * (d - 1)) *
          epsilon ^
            (-(((d - 1) * M.data.incidence.particleLineNumber : ℕ) : ℤ)) =
        epsilon ^ ((s * (d - 1) : ℕ) : ℤ) *
          epsilon ^
            (-(((d - 1) * M.data.incidence.particleLineNumber : ℕ) : ℤ)) := by
      rw [zpow_natCast]
    _ = epsilon ^
          (((s * (d - 1) : ℕ) : ℤ) +
            -(((d - 1) * M.data.incidence.particleLineNumber : ℕ) : ℤ)) := by
      rw [zpow_add₀ hepsilon.ne']
    _ = epsilon ^
          (-(((d - 1) *
            (M.data.incidence.particleLineNumber - s) : ℕ) : ℤ)) := by
      congr 1
      push_cast [Nat.cast_sub s_le_particleLineNumber]
      ring

/-! ## Consecutive truncated-correlation snapshots -/

/-- The preceding truncated correlation, embedded into the real density
interface used by equation (5.32).

The time argument is intentionally ignored: this object is a single
discrete-time snapshot, not a claim of continuous-time evolution. -/
def definition533PreviousTruncatedDensity
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L) : Definition57RealDensityEvolution d :=
  fun particleNumber _time z ↦
    definition48TruncatedCorrelation data boundary analytic
      (definition48PreviousLayerOfFin i) particleNumber z

/-- The left-hand side of equation (5.33), written on the literal paper
configuration carrier at the current discrete layer. -/
def definition533TargetTruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L) (s : ℕ) (z : PaperConfiguration d s) : ℝ :=
  definition48TruncatedCorrelation data boundary analytic
    (definition48CurrentLayerOfFin i) s
    (paperConfigurationToConfiguration z)

/-- Equation (5.32) reads the snapshot above as precisely the preceding-layer
truncated correlation on the complete molecule configuration carrier. -/
theorem definition57Equation532Input_previousTruncatedDensity
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1)) :
    definition57Equation532Input
        (definition533PreviousTruncatedDensity data boundary analytic i) M
        parameters.positiveLayerWidth =
      definition48TruncatedCorrelation data boundary analytic
        (definition48PreviousLayerOfFin i)
        M.molecule.data.incidence.lineCount :=
  rfl

@[simp]
theorem definition533TargetTruncatedCorrelation_apply
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L) (s : ℕ) (z : PaperConfiguration d s) :
    definition533TargetTruncatedCorrelation data boundary analytic i s z =
      definition48TruncatedCorrelation data boundary analytic
        (definition48CurrentLayerOfFin i) s
        (paperConfigurationToConfiguration z) :=
  rfl

end

end Boltzmann.HardSphere
