module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Molecule.Labeling
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Associated transport operators from Definition 3.22

This file formalizes equations (3.8) and (3.10), together with the prescribed
flow data used by Definition 3.22(1).  The initial-link factor in equation
(3.9) is intentionally outside the scope of this file.

The construction of the molecule-prescribed governing property from
Definition 3.17 is not yet completed.  Rather than replacing it by an
unrelated dynamics, `MoleculePrescriptionPredicate` is an explicit typed
dependency.  A `CertifiedMoleculePrescribedDynamics` carries a normalized
bijection between the molecule's particle lines and its `Fin |M|_p` phase
coordinates, a modified-dynamics realization, and a proof of that supplied
prescription predicate.

Likewise, `TopologicallyReducesToM` is the typed predicate required by (3.8).
It can be instantiated by the implemented Definition-3.8 certificate when
the molecule starts at layer one. `AssociatedTopologicalReduction.lean`
provides a fixed local-clock candidate for arbitrary positive lowest layer;
proving its carrier-level renumbering equivalence with Definition 3.8 remains
a separate obligation.

For a real-valued input `f`, the unsigned operator is exactly

`S_M ((ellHi - ellLo + 1) * tau) (1_M * f)`,

with the sum over every flow-map preimage inherited from equation (3.4).
Summability is explicit, as it is for the source-facing real-valued modified
flow operator.  The signed operator multiplies this result by the literal
factor `(-1) ^ |M|_O`; no pointwise absolute value is inserted into the
operator denoted by `|(S o 1)_M|` in the paper.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The paper's layer width `tau`, retaining its ambient strict positivity
assumption rather than extending the source-facing operators to `tau = 0`. -/
abbrev PositiveLayerWidth := {tau : ℝ≥0 // 0 < tau}

/-! ## Typed inputs for the prescribed dynamics -/

/-- Data underlying a candidate realization of the dynamics prescribed by a
molecule.  The normalized labeling records the source identity
`N = |M|_p` without identifying internal particle-line identities with `Fin`
coordinates definitionally. -/
structure MoleculePrescribedDynamicsData (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) where
  labels : NormalizedLineLabeling data.incidence
  governingProperty :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon
  realization : ModifiedDynamicsRealization epsilon governingProperty

/-- The missing Definition-3.17 construction is exposed as a predicate on
the complete candidate dynamics data.  A later module can instantiate this
predicate with the exact descendant and partial-reduction rule. -/
abbrev MoleculePrescriptionPredicate (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) :=
  MoleculePrescribedDynamicsData d data epsilon → Prop

/-- A candidate flow together with evidence that it satisfies the supplied
molecule-prescription predicate. -/
structure CertifiedMoleculePrescribedDynamics (d : ℕ)
    (data : MoleculeData) (epsilon : ℝ)
    (IsPrescribed : MoleculePrescriptionPredicate d data epsilon) where
  dynamics : MoleculePrescribedDynamicsData d data epsilon
  prescribed : IsPrescribed dynamics

namespace CertifiedMoleculePrescribedDynamics

/-- The prescribed trajectory `z_M(t)` selected for an initial
configuration. -/
def trajectory {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    RawTrajectory d data.incidence.lineCount :=
  (flow.dynamics.realization.certificate z0).trajectory

/-- Definition 3.22(1)'s prescribed flow map `H_M(t)`. -/
def flowMap {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (t : ℝ≥0) :
    Boltzmann.Configuration d data.incidence.lineCount →
      Boltzmann.Configuration d data.incidence.lineCount :=
  modifiedFlowMap flow.dynamics.realization t

@[simp]
theorem trajectory_zero {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    flow.trajectory z0 0 = z0 :=
  (flow.dynamics.realization.certificate z0).initial

@[simp]
theorem flowMap_apply {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (t : ℝ≥0) (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    flow.flowMap t z0 = flow.trajectory z0 t :=
  rfl

@[simp]
theorem flowMap_zero {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    flow.flowMap 0 z0 = z0 :=
  flow.trajectory_zero z0

end CertifiedMoleculePrescribedDynamics

/-! ## The indicator in equation (3.8) -/

/-- The exact typed dependency “the trajectory topologically reduces to
`M`” occurring in equation (3.8).  The molecule is fixed by the type. -/
abbrev TopologicallyReducesToM (d : ℕ) (data : MoleculeData) :=
  RawTrajectory d data.incidence.lineCount → Prop

/-- The current Definition-3.8 certificate supplies the reduction predicate
for molecules based at layer one.  Its nonemptiness includes the literal
first-layer, dimension, positivity, admissibility, maximal-piece, event, and
layer-window requirements stored by `TopologicalReduction`. -/
def reducesByTopologicalReductionCertificate (d : ℕ)
    (data : MoleculeData) (epsilon : ℝ) (tau : PositiveLayerWidth) :
    TopologicallyReducesToM d data :=
  fun gamma ↦ Nonempty (TopologicalReduction data epsilon gamma tau.1)

/-- Equation (3.8): the real-valued indicator of the assertion that the
prescribed trajectory starting at `z0` topologically reduces to `M`. -/
noncomputable def moleculeReductionIndicator
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) : ℝ := by
  classical
  exact if reducesToM (flow.trajectory z0) then 1 else 0

@[simp]
theorem moleculeReductionIndicator_eq_one_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow reducesToM z0 = 1 ↔
      reducesToM (flow.trajectory z0) := by
  classical
  simp [moleculeReductionIndicator]

@[simp]
theorem moleculeReductionIndicator_eq_zero_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow reducesToM z0 = 0 ↔
      ¬ reducesToM (flow.trajectory z0) := by
  classical
  simp [moleculeReductionIndicator]

/-- Equation (3.8) specialized to the implemented Definition-3.8 witness
type.  This form is appropriate when the molecule's physical layers start at
one, as required by `TopologicalReduction`. -/
@[simp]
theorem moleculeReductionIndicator_eq_one_iff_topologicalReductionCertificate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow
        (reducesByTopologicalReductionCertificate d data epsilon tau) z0 = 1 ↔
      Nonempty (TopologicalReduction data epsilon (flow.trajectory z0) tau.1) := by
  exact moleculeReductionIndicator_eq_one_iff flow
    (reducesByTopologicalReductionCertificate d data epsilon tau) z0

/-- The complementary zero branch of the certificate-based form of (3.8). -/
@[simp]
theorem moleculeReductionIndicator_eq_zero_iff_no_topologicalReductionCertificate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow
        (reducesByTopologicalReductionCertificate d data epsilon tau) z0 = 0 ↔
      ¬ Nonempty (TopologicalReduction data epsilon (flow.trajectory z0) tau.1) := by
  exact moleculeReductionIndicator_eq_zero_iff flow
    (reducesByTopologicalReductionCertificate d data epsilon tau) z0

theorem moleculeReductionIndicator_mem_zero_one
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow reducesToM z0 = 0 ∨
      moleculeReductionIndicator flow reducesToM z0 = 1 := by
  classical
  by_cases h : reducesToM (flow.trajectory z0)
  · exact Or.inr (by simp [moleculeReductionIndicator, h])
  · exact Or.inl (by simp [moleculeReductionIndicator, h])

/-! ## Duration and sign in equation (3.10) -/

/-- The literal number `ellHi - ellLo + 1` of displayed layers in
Definition 3.22(3). -/
def associatedLayerCount (data : MoleculeData) : ℕ :=
  data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1

/-- The exact flow time `(ellHi - ellLo + 1) * tau` in equation (3.10). -/
def associatedTransportTime (data : MoleculeData) (tau : ℝ≥0) : ℝ≥0 :=
  (associatedLayerCount data : ℝ≥0) * tau

theorem associatedLayerCount_pos (data : MoleculeData) :
    0 < associatedLayerCount data := by
  exact Nat.zero_lt_succ _

theorem associatedTransportTime_pos {data : MoleculeData} {tau : ℝ≥0}
    (htau : 0 < tau) :
    0 < associatedTransportTime data tau := by
  exact mul_pos (Nat.cast_pos.mpr (associatedLayerCount_pos data)) htau

/-- The transport time is strictly positive on the exact source domain. -/
theorem associatedTransportTime_pos_of_positiveLayerWidth
    (data : MoleculeData) (tau : PositiveLayerWidth) :
    0 < associatedTransportTime data tau.1 :=
  associatedTransportTime_pos tau.2

/-- When the lowest layer is one, the duration in (3.10) agrees with the
`ellHi * tau` horizon used by the implemented Definition-3.8 certificate. -/
theorem associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
    {data : MoleculeData} {tau : ℝ≥0}
    (hLo : data.layers.bounds.ellLo = 1) :
    associatedTransportTime data tau = reductionHorizon data tau := by
  have hOneLe : 1 ≤ data.layers.bounds.ellHi := by
    simpa [hLo] using data.layers.bounds.nonempty
  simp [associatedTransportTime, associatedLayerCount, reductionHorizon,
    hLo, Nat.sub_add_cancel hOneLe]

/-- The literal sign `(-1) ^ |M|_O` from equation (3.10). -/
def overlapAtomSign (data : MoleculeData) : ℝ :=
  (-1 : ℝ) ^ data.incidence.overlapAtomNumber

theorem overlapAtomSign_eq_one_or_neg_one (data : MoleculeData) :
    overlapAtomSign data = 1 ∨ overlapAtomSign data = -1 := by
  simp only [overlapAtomSign, neg_one_pow_eq_or]

@[simp]
theorem overlapAtomSign_sq (data : MoleculeData) :
    overlapAtomSign data * overlapAtomSign data = 1 := by
  rcases overlapAtomSign_eq_one_or_neg_one data with h | h <;> rw [h] <;> norm_num

/-! ## Multiplication by the indicator and the two associated operators -/

/-- The multiplication operator denoted by `1_M` in the paper's operator
convention. -/
noncomputable def moleculeIndicatorOperator
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ) :
    Boltzmann.Configuration d data.incidence.lineCount → ℝ :=
  fun z0 ↦ moleculeReductionIndicator flow reducesToM z0 * f z0

@[simp]
theorem moleculeIndicatorOperator_apply
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeIndicatorOperator flow reducesToM f z0 =
      moleculeReductionIndicator flow reducesToM z0 * f z0 :=
  rfl

@[simp]
theorem moleculeIndicatorOperator_of_reduces
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount)
    (h : reducesToM (flow.trajectory z0)) :
    moleculeIndicatorOperator flow reducesToM f z0 = f z0 := by
  classical
  simp [moleculeIndicatorOperator, moleculeReductionIndicator, h]

@[simp]
theorem moleculeIndicatorOperator_of_not_reduces
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (z0 : Boltzmann.Configuration d data.incidence.lineCount)
    (h : ¬ reducesToM (flow.trajectory z0)) :
    moleculeIndicatorOperator flow reducesToM f z0 = 0 := by
  classical
  simp [moleculeIndicatorOperator, moleculeReductionIndicator, h]

/-- The exact summability obligation for the preimage series obtained after
multiplication by `1_M`. -/
def AssociatedTransportSummable
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ) : Prop :=
  ModifiedFlowFiberSummable flow.dynamics.realization
    (associatedTransportTime data tau.1)
    (moleculeIndicatorOperator flow reducesToM f)

/-- The operator printed as `|(S o 1)_M|` in equation (3.10).  This is the
unsigned prescribed flow applied after multiplication by `1_M`; the bars do
not introduce a pointwise absolute value here. -/
noncomputable def absoluteAssociatedTransportOperator
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau f) :
    Boltzmann.Configuration d data.incidence.lineCount → ℝ :=
  modifiedFlowOperator flow.dynamics.realization
    (associatedTransportTime data tau.1)
    (moleculeIndicatorOperator flow reducesToM f) summable

/-- The signed operator `(S o 1)_M` in equation (3.10). -/
noncomputable def associatedTransportOperator
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau f) :
    Boltzmann.Configuration d data.incidence.lineCount → ℝ :=
  fun z ↦ overlapAtomSign data *
    absoluteAssociatedTransportOperator flow reducesToM tau f summable z

/-- Pointwise expansion of the unsigned side of equation (3.10) as the exact
sum over all prescribed-flow preimages. -/
theorem absoluteAssociatedTransportOperator_eq_tsum
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau f)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    absoluteAssociatedTransportOperator flow reducesToM tau f summable z =
      ∑' z0 : ModifiedFlowPreimage flow.dynamics.realization
          (associatedTransportTime data tau.1) z,
        moleculeReductionIndicator flow reducesToM z0.1 * f z0.1 :=
  rfl

/-- Equation (3.10) with every factor exposed pointwise. -/
theorem associatedTransportOperator_eq_sign_mul_tsum
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau f)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    associatedTransportOperator flow reducesToM tau f summable z =
      (-1 : ℝ) ^ data.incidence.overlapAtomNumber *
        ∑' z0 : ModifiedFlowPreimage flow.dynamics.realization
            (associatedTransportTime data tau.1) z,
          moleculeReductionIndicator flow reducesToM z0.1 * f z0.1 :=
  rfl

/-- The signed and unsigned operators differ only by the printed overlap-atom
parity factor. -/
theorem associatedTransportOperator_eq_overlapAtomSign_mul
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data) (tau : PositiveLayerWidth)
    (f : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau f)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    associatedTransportOperator flow reducesToM tau f summable z =
      overlapAtomSign data *
        absoluteAssociatedTransportOperator flow reducesToM tau f summable z :=
  rfl

end

end Boltzmann.Molecule
