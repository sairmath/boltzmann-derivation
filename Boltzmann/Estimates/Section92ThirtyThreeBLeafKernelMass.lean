module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSerialLaw
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBFiber
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSpine
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialKernel
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialGeometry
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBGlobal
public import Boltzmann.Molecule.Definition93OpposedCCActualNativeDensityGain
public import Boltzmann.Estimates.OpposedCCNativeLogCoefficient
public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeDensityGain
public import Boltzmann.Estimates.OriginalCrossBottomNativeLogCoefficient
public import Boltzmann.Estimates.OriginalCrossTopNativeLogDensity
public import Boltzmann.Molecule.OriginalNonserialCCPointwiseDensityBound
public import Boltzmann.Molecule.NativeOrderedDensityWindowBound
public import Boltzmann.Estimates.OriginalNonserialCCNativeLogCoefficient
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile

/-!
# Proposition 9.3(2): the mass of a `{33B}` two-sided leaf kernel on its support

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78–82, (9.23), with
the fixed-constant convention on printed page 14.  For a `{33B}` two-sided leaf
(`MixedFixedRootComposition.ThirtyThreeB.TwoSidedLeaf`), the associated epsilon
factor times the leaf kernel integral of a unit test supported in the velocity
caps, the original time domain and the (9.23) clock and velocity gaps is at most
`epsilon ^ upsilon d * |log epsilon| ^ K`, with one explicit real exponent `K`
depending only on the dimension and the cutoff exponent.

This module only wires together results that are already on main; no density is
re-proved and no premise is added:

* the serial leaf kernel integrates every measurable test to the case density
  (`Geometry.lintegral_leafKernel`), which at an ordered boundary pair is the
  case `nativeBoundaryDensity` at the charted fixed tuple
  (`Geometry.leafIntegral_eq` at the MeasurableEquiv chart);
* the three serial pointwise native density bounds (Case 1 opposed, Case 2
  cross-bottom, reflected Case 2 cross-top) with their logarithmic coefficient
  absorptions;
* in Case 3 the leaf kernel is the nonserial kernel restricted to the separated
  set; its explicit four-branch density is bounded branchwise by the existing
  pointwise density bound (valid for every inverse, in particular the canonical
  `nonserialInverse`) and the existing native clock-window integration, with the
  two-sphere logarithmic absorption;
* the uniform exponent is the maximum of the three printed case exponents, as in
  `OriginalComponentAllSerialCasesSignedOutput`.

The gain exponent is the paper's `RawIncidence.upsilon d = 3 ^ (-d - 1)`: the
printed Case 3 bounds on main are stated at that exponent and the (9.23)
separated set of the leaf uses it, so the serial cases are instantiated at the
same exponent through `OriginalNonserialCCNativeWeight.paper_upsilon_range`.
The only smallness hypotheses are the explicit epsilon threshold (fixed from the
dimension, the layer width and the canonical reference normal, before the cutoff
exponent and the test) and the leaf's own `TwoSidedLeaf.Small`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

/-- The higher atom of a `{33B}` two-sided leaf: the atom carrying the fixed
top end. -/
def TwoSidedLeaf.higherAtom {L : MoleculeData} {lwf : L.WellFormed} :
    TwoSidedLeaf L lwf → L.incidence.Atom
  | .serial (.bothSerial F _ _ _ _ _ _ _ _ _ _ _ _ _) => F
  | .serial (.topSerial F _ _ _ _ _ _ _ _ _ _ _ _ _) => F
  | .serial (.bottomSerial F _ _ _ _ _ _ _ _ _ _ _ _ _) => F
  | .nonserial g => g.F

/-- The lower atom of a `{33B}` two-sided leaf: the atom carrying the fixed
bottom end. -/
def TwoSidedLeaf.lowerAtom {L : MoleculeData} {lwf : L.WellFormed} :
    TwoSidedLeaf L lwf → L.incidence.Atom
  | .serial (.bothSerial _ G _ _ _ _ _ _ _ _ _ _ _ _) => G
  | .serial (.topSerial _ G _ _ _ _ _ _ _ _ _ _ _ _) => G
  | .serial (.bottomSerial _ G _ _ _ _ _ _ _ _ _ _ _ _) => G
  | .nonserial g => g.G

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

namespace Boltzmann.Estimates.Section92ThirtyThreeBLeafKernelMass

open MeasureTheory HardSphere
open Boltzmann.Molecule
open Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
open Boltzmann.Molecule.ActualNativeFreeSpine
open Boltzmann.Molecule.NativeJointBoundaryReordering
open scoped ENNReal

noncomputable section

/-- The uniform real logarithmic exponent of the leaf-kernel mass bound: the
maximum of the three printed case exponents (Case 1, Case 2 and Case 3). -/
def leafKernelMassLogExponent (d : ℕ) (Cstar : ℝ) : ℝ :=
  max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
    (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1))

/-- The uniform epsilon threshold of the leaf-kernel mass bound: fixed from the
dimension, the layer width and the canonical reference normal, before the cutoff
exponent and the test.  The three logarithmic constants are the printed ones of
the opposed, cross and nonserial coefficient absorptions at the canonical
reference normal; the pointwise scale is the existing dimension-only scale of
the Case 3 pointwise density bound. -/
def leafKernelMassEpsilonThreshold (d : ℕ) (hd : 2 ≤ d) (tau : PositiveLayerWidth) : ℝ :=
  let omega0 : HardSphere.CollisionNormal d :=
    Classical.choice (collisionNormal_nonempty (show 0 < d by omega))
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) (Metric.closedBall 0 1)
  let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let opposedK : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
  let crossK : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
  let nonserialK : ℝ := 128 * S.toReal * S.toReal * (tau.1 : ℝ) ^ 2
  let pointwiseScale :=
    Classical.choose
      (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le d hd)
  min (1 / 64) (min pointwiseScale (Real.exp (-(max 1 (max opposedK (max crossK nonserialK))))))

/-- The threshold is positive. -/
theorem leafKernelMassEpsilonThreshold_pos (d : ℕ) (hd : 2 ≤ d) (tau : PositiveLayerWidth) :
    0 < leafKernelMassEpsilonThreshold d hd tau := by
  have positive : 0 < Classical.choose
      (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le
        d hd) :=
    (Classical.choose_spec
      (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le
        d hd)).1
  unfold leafKernelMassEpsilonThreshold
  exact lt_min (by norm_num) (lt_min positive (Real.exp_pos _))

/-- At an exponentially small epsilon the absolute logarithm is at least one. -/
private theorem one_le_abs_log_of_exp_le {epsilon : ℝ} (he : 0 < epsilon) {K : ℝ}
    (h : epsilon ≤ Real.exp (-(max 1 K))) : 1 ≤ |Real.log epsilon| := by
  have hle : Real.log epsilon ≤ -(max 1 K) := (Real.log_le_iff_le_exp he).mpr h
  have h1 : (1 : ℝ) ≤ -Real.log epsilon := by
    have hmax := le_max_left 1 K
    linarith
  exact h1.trans (neg_le_abs _)

/-- Promote one case exponent to the uniform exponent. -/
private theorem epsilon_pow_mul_log_pow_le_uniform {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (hlog1 : 1 ≤ |Real.log epsilon|) (Cstar e : ℝ)
    (he' : e ≤ leafKernelMassLogExponent d Cstar) :
    ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ e) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hlog1 he') (Real.rpow_nonneg he.le _))

/-- **Case 1 (opposed serial).**  The normalized native density bound at the
printed exponent, promoted to the uniform exponent. -/
private theorem opposed_nativeBoundaryDensity_mass_le
    {d : ℕ} {L : MoleculeData} {lwf : L.WellFormed}
    (F G : L.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hd : 2 ≤ d) (tau : PositiveLayerWidth) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    (heOne : epsilon ≤ 1)
    (hlog : epsilon ≤ Real.exp (-(max 1 (((2 : ℝ) ^ (d - 1) *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)).toReal) ^ 2 * (tau.1 : ℝ) ^ 2))))
    (hlog1 : 1 ≤ |Real.log epsilon|)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (bound : ∀ state, P state ≤ 1)
    (support : ∀ state, P state ≠ 0 →
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
      OpposedCCNativeBoundaryProfile.nativeBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 P fixed ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) := by
  have canonicalRange : 0 < RawIncidence.upsilon d ∧
      RawIncidence.upsilon d < 1 / (6 * (d : ℝ)) :=
    OriginalNonserialCCNativeWeight.paper_upsilon_range (by omega)
  have actual := OpposedCCActualNativeDensityGain.normalized_nativeBoundaryDensity_le_power
    L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty (canonicalSchedule lwf) hd he heOne (RawIncidence.upsilon d)
    canonicalRange tau (|Real.log epsilon| ^ Cstar) 1 P bound support omega0 fixed
  have coefficient := OpposedCCNativeLogCoefficient.native_ball_coefficient_le_log
    omega0 tau he hlog Cstar (RawIncidence.upsilon d)
  refine le_trans ?_ (le_trans coefficient
    (epsilon_pow_mul_log_pow_le_uniform he hlog1 Cstar _ (le_max_left _ _)))
  simpa only [mul_one] using actual

/-- **Case 2 (cross-bottom serial).**  The normalized native density bound at
the printed exponent, promoted to the uniform exponent. -/
private theorem crossBottom_nativeBoundaryDensity_mass_le
    {d : ℕ} {L : MoleculeData} {lwf : L.WellFormed}
    (F G : L.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hd : 2 ≤ d) (tau : PositiveLayerWidth) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    (h64 : epsilon ≤ 1 / 64)
    (hlog : epsilon ≤ Real.exp (-(max 1 ((2 : ℝ) ^ (d - 1) *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)).toReal *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
          Set.univ).toReal * 4 * (tau.1 : ℝ) ^ 2))))
    (hlog1 : 1 ≤ |Real.log epsilon|)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (bound : ∀ state, P state ≤ 1)
    (support : ∀ state, P state ≠ 0 →
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
      OriginalCrossBottomNativeBoundaryProfile.nativeBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 P fixed ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) := by
  have canonicalRange : 0 < RawIncidence.upsilon d ∧
      RawIncidence.upsilon d < 1 / (6 * (d : ℝ)) :=
    OriginalNonserialCCNativeWeight.paper_upsilon_range (by omega)
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d L lwf F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty
    epsilon
  rw [normalization, ENNReal.ofReal_inv_of_pos (pow_pos he (d - 1))]
  have actual := OriginalCrossBottomNativeDensityGain.normalized_nativeBoundaryDensity_le_power
    L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty (canonicalSchedule lwf) hd he h64 (RawIncidence.upsilon d)
    canonicalRange tau (|Real.log epsilon| ^ Cstar) 1 P bound support omega0 fixed
  have coefficient :=
    OriginalCrossBottomNativeLogCoefficient.native_ball_sphere_coefficient_le_log
      omega0 tau he hlog Cstar (RawIncidence.upsilon d)
  refine le_trans ?_ (le_trans coefficient
    (epsilon_pow_mul_log_pow_le_uniform he hlog1 Cstar _
      (le_max_of_le_right (le_max_left _ _))))
  simpa only [mul_one] using actual

/-- **Reflected Case 2 (cross-top serial).**  The normalized native density
bound at the printed exponent, promoted to the uniform exponent. -/
private theorem crossTop_nativeBoundaryDensity_mass_le
    {d : ℕ} {L : MoleculeData} {lwf : L.WellFormed}
    (F G : L.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C)
    (hd : 2 ≤ d) (tau : PositiveLayerWidth) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) (Metric.closedBall 0 1)
      let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
      epsilon ≤ min (1 / 64) (Real.exp (-(max 1 K))))
    (hlog1 : 1 ≤ |Real.log epsilon|)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (bound : ∀ state, P state ≤ 1)
    (support : ∀ state, P state ≠ 0 →
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
      OriginalCrossTopActualDensityGain.nativeBoundaryDensity L lwf F G different exhaustive
        presentations
        (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty hCF hCG)
        bond bondForm uniqueBond
        (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
        fixed_shape noEmpty (canonicalSchedule lwf) epsilon omega0 P fixed ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) := by
  have canonicalRange : 0 < RawIncidence.upsilon d ∧
      RawIncidence.upsilon d < 1 / (6 * (d : ℝ)) :=
    OriginalNonserialCCNativeWeight.paper_upsilon_range (by omega)
  have sameFirst := (swappedWitness_spec lwf F G different exhaustive presentations bond
    bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG).1 F different
  have exchanged := (swappedWitness_spec lwf F G different exhaustive presentations bond
    bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG).2
  have actual := OriginalCrossTopNativeLogDensity.normalized_nativeBoundaryDensity_le_log
    L lwf F G different exhaustive presentations
    (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty hCF hCG)
    bond bondForm uniqueBond
    (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
      uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
    fixed_shape noEmpty (canonicalSchedule lwf) firstBond secondBond sameFirst exchanged
    hd he omega0 tau hsmall (RawIncidence.upsilon d) canonicalRange Cstar P bound support fixed
  exact actual.trans (epsilon_pow_mul_log_pow_le_uniform he hlog1 Cstar _
    (le_max_of_le_right (le_max_left _ _)))

/-- **Case 3 (nonserial).**  The epsilon factor times the explicit four-branch
density of the separated indicator test, bounded branchwise by the existing
pointwise density bound at the canonical inverse and the native clock-window
integration, with the two-sphere logarithmic absorption. -/
private theorem nonserial_density_mass_le
    {d : ℕ} {L : MoleculeData} {lwf : L.WellFormed}
    (g : NonserialGeometry L lwf)
    (hd : 2 ≤ d) (tau : PositiveLayerWidth) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hpointwise : epsilon ≤ Classical.choose
      (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le
        d hd))
    (omega0 : HardSphere.CollisionNormal d)
    (hlog : epsilon ≤ Real.exp (-(max 1 (128 *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
          Set.univ).toReal *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
          Set.univ).toReal * (tau.1 : ℝ) ^ 2))))
    (hlog1 : 1 ≤ |Real.log epsilon|)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (bound : ∀ state, P state ≤ 1)
    (support : ∀ state, P state ≠ 0 →
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 g.F - state.2 g.G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (pair : PhasePoint d × PhasePoint d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
      g.density d epsilon omega0 ((g.Separated d epsilon).indicator P) pair ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) := by
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d L lwf g.F g.G g.different g.exhaustive g.presentations g.bond g.bondForm g.uniqueBond
    g.fixed_shape g.noEmpty epsilon
  rw [normalization, ENNReal.ofReal_inv_of_pos (pow_pos he (d - 1))]
  set c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have cNonzero : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos he (d - 1))).ne'
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  set S : ℝ≥0∞ :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  set K' : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
    ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  have boundQ : ∀ state, (g.Separated d epsilon).indicator P state ≤ 1 :=
    fun state => (Set.indicator_le_self _ _ _).trans (bound state)
  have supportQ : ∀ state, (g.Separated d epsilon).indicator P state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 g.F - state.2 g.G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖) := by
    intro state nonzero
    have mem : state ∈ g.Separated d epsilon := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have pnonzero : P state ≠ 0 := fun zero =>
      nonzero ((Set.indicator_of_mem mem P).trans zero)
    obtain ⟨caps, time, _, _⟩ := support state pnonzero
    obtain ⟨sepClock, sepVelocities⟩ := mem
    exact ⟨time, caps, sepClock, sepVelocities⟩
  have pointwiseSpec := (Classical.choose_spec
    (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le
      d hd)).2.2 epsilon he hpointwise L lwf g.F g.G g.different g.exhaustive g.presentations
      g.bond g.bondForm g.uniqueBond g.firstBond g.secondBond g.fixed_shape g.noEmpty
      (canonicalSchedule lwf) (|Real.log epsilon| ^ Cstar) tau
      ((g.Separated d epsilon).indicator P) boundQ supportQ omega0
  have sphereMass (ref : CollisionNormal d) :
      (volume : Measure (Submodule.span ℝ {(ref : Velocity d)})ᗮ).toSphere Set.univ = S := by
    have transported :=
      (NativePerpendicularSphereProfile.measurePreserving_perpendicularSphereReflection omega0
        ref).measure_preimage_equiv Set.univ
    simpa only [Set.preimage_univ] using transported.symm
  have oneBranch (choice : Bool × Bool) :
      c * orderedBoundaryDensity (refFAt omega0 choice) (refGAt omega0 choice)
          (nonserialDensity epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice)
            (nonserialInverse epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
            (fun joints => (g.branch omega0 choice).indicator
              ((g.Separated d epsilon).indicator P) (g.decode d joints))) pair ≤
        2 * K' := by
    have pointBound := pointwiseSpec choice
      (nonserialInverse epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
      (nonserialImage epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
    have integrated :=
      NativeOrderedDensityWindowBound.scaled_orderedBoundaryDensity_le_clock_window
        (refFAt omega0 choice) (refGAt omega0 choice) tau (L.layers.atomLayer g.F).1
        (L.layers.atomLayer g.G).1 c
        (2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) *
          ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4)
        cFinite
        (nonserialDensity epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice)
          (nonserialInverse epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
          (fun joints => (g.branch omega0 choice).indicator
            ((g.Separated d epsilon).indicator P) (g.decode d joints)))
        pointBound pair
    rw [sphereMass (refFAt omega0 choice), sphereMass (refGAt omega0 choice)] at integrated
    have coefficientIdentity :
        (2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) *
            ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 : ℝ≥0∞) * S * S *
          ENNReal.ofReal (tau.1 : ℝ) ^ 2 = 2 * K' := by
      show (2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) *
            ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 : ℝ≥0∞) * S * S *
          ENNReal.ofReal (tau.1 : ℝ) ^ 2 =
        2 * (ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
          ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2)
      simp only [pow_two]
      ac_rfl
    exact integrated.trans_eq coefficientIdentity
  have densityEq : g.density d epsilon omega0 ((g.Separated d epsilon).indicator P) pair =
      ((g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P)
          (false, false) pair +
        g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P)
          (false, true) pair) +
       (g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P)
          (true, false) pair +
        g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P)
          (true, true) pair)) := rfl
  have factor (choice : Bool × Bool) :
      c⁻¹ * (g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P) choice
          pair) =
        c * orderedBoundaryDensity (refFAt omega0 choice) (refGAt omega0 choice)
          (nonserialDensity epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice)
            (nonserialInverse epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
            (fun joints => (g.branch omega0 choice).indicator
              ((g.Separated d epsilon).indicator P) (g.decode d joints))) pair := by
    have branchEq : g.branchDensity d epsilon omega0 ((g.Separated d epsilon).indicator P)
          choice pair =
        c * c * orderedBoundaryDensity (refFAt omega0 choice) (refGAt omega0 choice)
          (nonserialDensity epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice)
            (nonserialInverse epsilon omega0 (refFAt omega0 choice) (refGAt omega0 choice))
            (fun joints => (g.branch omega0 choice).indicator
              ((g.Separated d epsilon).indicator P) (g.decode d joints))) pair := rfl
    rw [branchEq, mul_assoc c c _, ENNReal.inv_mul_cancel_left cNonzero cFinite]
  rw [densityEq, mul_add, mul_add, mul_add, factor (false, false), factor (false, true),
    factor (true, false), factor (true, true)]
  refine (add_le_add (add_le_add (oneBranch (false, false)) (oneBranch (false, true)))
    (add_le_add (oneBranch (true, false)) (oneBranch (true, true)))).trans ?_
  have eight : (2 * K' + 2 * K') + (2 * K' + 2 * K') = 8 * K' := by
    simp only [← add_mul]
    norm_num
  rw [eight]
  have scalar := OriginalNonserialCCNativeLogCoefficient.native_two_sphere_coefficient_le_log
    omega0 omega0 tau he hlog Cstar (RawIncidence.upsilon d)
  have converted : 8 * K' ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ (4 * Cstar + 1)) := by
    show 8 * (ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ (4 * Cstar + 1))
    simpa only [pow_two, mul_assoc] using scalar
  exact converted.trans (epsilon_pow_mul_log_pow_le_uniform he hlog1 Cstar _
    (le_max_of_le_right (le_max_right _ _)))

/-- **Proposition 9.3(2), the mass of a `{33B}` two-sided leaf kernel on its
support.**  The associated epsilon factor times the leaf kernel integral of a
measurable unit test supported in the velocity caps, the original time domain
and the (9.23) clock and velocity gaps of the leaf's two atoms is at most
`epsilon ^ upsilon d * |log epsilon| ^ K`, with the uniform explicit exponent
`leafKernelMassLogExponent` (the maximum of the three printed case exponents).
The epsilon threshold is explicit from the dimension, the layer width and the
canonical reference normal, before the cutoff exponent and the test; in Case 3
the leaf's own `TwoSidedLeaf.Small` (the dimension-only nonserial threshold) is
also assumed. -/
theorem twoSidedLeaf_kernel_mass_le
    {d : ℕ} {L : MoleculeData} {lwf : L.WellFormed}
    (leaf : TwoSidedLeaf L lwf)
    (hd : 2 ≤ d) (tau : PositiveLayerWidth) (Cstar : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ leafKernelMassEpsilonThreshold d hd tau)
    (smallleaf : leaf.Small d epsilon)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (measurableP : Measurable P)
    (bound : ∀ state, P state ≤ 1)
    (support : ∀ state, P state ≠ 0 →
      (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 leaf.higherAtom - state.2 leaf.lowerAtom| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (pair : PhasePoint d × PhasePoint d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, P state ∂leaf.kernel d epsilon pair ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cstar) := by
  have hd0 : 0 < d := by omega
  set omega0 : CollisionNormal d := Classical.choice (collisionNormal_nonempty hd0) with homega0
  have h64 : epsilon ≤ 1 / 64 := hsmall.trans (min_le_left _ _)
  have hpointwise : epsilon ≤ Classical.choose
      (OriginalNonserialCCPointwiseDensityBound.exists_positive_scale_pointwise_density_le
        d hd) :=
    hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hexp : epsilon ≤ Real.exp (-(max 1 (max
      (((2 : ℝ) ^ (d - 1) *
        ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)).toReal) ^ 2 * (tau.1 : ℝ) ^ 2)
      (max
        ((2 : ℝ) ^ (d - 1) *
          ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
            (Metric.closedBall 0 1)).toReal *
          ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
            Set.univ).toReal * 4 * (tau.1 : ℝ) ^ 2)
        (128 *
          ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
            Set.univ).toReal *
          ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
            Set.univ).toReal * (tau.1 : ℝ) ^ 2))))) :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hopposedLog : epsilon ≤ Real.exp (-(max 1 (((2 : ℝ) ^ (d - 1) *
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
        (Metric.closedBall 0 1)).toReal) ^ 2 * (tau.1 : ℝ) ^ 2))) :=
    hexp.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl (le_max_left _ _))))
  have hcrossLog : epsilon ≤ Real.exp (-(max 1 ((2 : ℝ) ^ (d - 1) *
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
        (Metric.closedBall 0 1)).toReal *
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
        Set.univ).toReal * 4 * (tau.1 : ℝ) ^ 2))) :=
    hexp.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl
      ((le_max_left _ _).trans (le_max_right _ _)))))
  have hnonserialLog : epsilon ≤ Real.exp (-(max 1 (128 *
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
        Set.univ).toReal *
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere
        Set.univ).toReal * (tau.1 : ℝ) ^ 2))) :=
    hexp.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl
      ((le_max_right _ _).trans (le_max_right _ _)))))
  have hlog1 : 1 ≤ |Real.log epsilon| := one_le_abs_log_of_exp_le he hexp
  cases leaf with
  | serial g =>
    rw [show (TwoSidedLeaf.serial g).kernel d epsilon = g.leafKernel d epsilon from rfl,
      Geometry.lintegral_leafKernel g hd0 epsilon measurableP pair, ← homega0]
    have bridge : g.density d epsilon omega0 P pair =
        g.leafIntegral d epsilon omega0 ((g.chart d).symm pair) P := by
      rw [Geometry.leafIntegral_eq, MeasurableEquiv.apply_symm_apply]
    rw [bridge]
    cases g with
    | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
        secondBond fixed_shape noEmpty _hCF _hCG =>
      exact opposed_nativeBoundaryDensity_mass_le F G different exhaustive presentations bond
        bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hd tau Cstar he omega0
        (h64.trans (by norm_num)) hopposedLog hlog1 P bound support _
    | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
        secondBond fixed_shape noEmpty _hCF _hCG =>
      exact crossBottom_nativeBoundaryDensity_mass_le F G different exhaustive presentations
        bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hd tau Cstar he omega0
        h64 hcrossLog hlog1 P bound support _
    | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
        secondBond fixed_shape noEmpty hCF hCG =>
      exact crossTop_nativeBoundaryDensity_mass_le F G different exhaustive presentations bond
        bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG hd tau Cstar he
        omega0 (le_min h64 hcrossLog) hlog1 P bound support _
  | nonserial g =>
    rw [show (TwoSidedLeaf.nonserial g).kernel d epsilon =
        (g.kernel d epsilon).restrict (g.measurableSet_separated d epsilon) from rfl,
      ProbabilityTheory.Kernel.lintegral_restrict,
      ← lintegral_indicator (g.measurableSet_separated d epsilon),
      g.lintegral_kernel hd he smallleaf (collisionNormal_nonempty hd0)
        (measurableP.indicator (g.measurableSet_separated d epsilon)) pair,
      ← homega0]
    exact nonserial_density_mass_le g hd tau Cstar he hpointwise omega0 hnonserialLog hlog1
      P bound support pair

end

end Boltzmann.Estimates.Section92ThirtyThreeBLeafKernelMass
