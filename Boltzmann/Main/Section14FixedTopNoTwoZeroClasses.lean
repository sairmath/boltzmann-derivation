module

public import Boltzmann.Main.Proposition61ClassRateHeads
public import Boltzmann.Molecule.Section14FixedTopNoTwoZero
public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyed
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyedError

/-!
# NoTwo dichotomy for the covered sub-leading class masses of P6.1

Locked source: arXiv:2408.07818v3, Proposition 10.4(2) (printed pages 96--97)
and the sub-leading class sums (14.3)--(14.4), (14.28)--(14.30) on printed
pages 169--171.

The covered sub-leading piece sums `coveredSubleadingClassMass` over ALL
supported positive-atom classes of `Definition511T ⟨Lambda_ell, Gamma⟩ ell`,
including classes that no trajectory realizes. This module splits every such
class at every root phase:

* if its representative violates NoTwo, its own-root mass is zero at every
  root phase (`Section14FixedTopNoTwoZero`), so its Bol norm is zero and the
  rate head `CoveredSubleadingClassRate` holds for it with the good count
  `g = rho`;
* otherwise it satisfies NoTwo and is an exact `T` representative of the
  layer's `T` parameters, so the NoTwo-keyed Choice 2 chain
  (`Section14ChoiceTwoNoTwoKeyed` and its Estimates continuations) applies.

The class mass is also restated on the exact-`T` root data used by that chain;
both root certificates are proofs, so the identity is definitional.

The same split holds for the corrected `T^err` class masses
`coveredErrorClassMass`: an error representative violating NoTwo has zero mass
at every root phase, and otherwise NoTwo passes to its `T` source through the
same O-deletion, as the NoTwo-keyed error operations
(`Section14ChoiceTwoNoTwoKeyedError`) require.
No rate is proved for a NoTwo class here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-- Every covered `T` class representative lies in its layer `ell ≥ 1`. -/
theorem coveredSubleadingClass_lowest (parameters : Definition57Parameters) (ell : ℕ)
    (cls : Definition511T parameters ell) :
    1 ≤ (Quotient.out cls).1.data.layers.bounds.ellLo := by
  rw [(Quotient.out cls).2.1.2.1.1]
  exact (Quotient.out cls).2.1.1

/-- The supported representative of a covered `T` class at a physical layer is
an exact `T` representative of that layer's `T` parameters. -/
theorem coveredSubleadingClass_exactT (p : Proposition325Parameters) (ell : ℕ)
    (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0) :
    MoleculeData.ExactIsTRepresentative (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩)
      (Quotient.out cls).1 :=
  (definition57ExactIsFRepresentative_one_iff_exactIsTRepresentative_canonical
    ⟨p.Lambda ell, p.Gamma⟩ ell (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩)
    ⟨rfl, rfl, rfl⟩ (Quotient.out cls).1 supported.2).mp (Quotient.out cls).2

/-- The covered class mass on the exact-`T` root data of the Choice 2 chain:
the root certificates are proofs, so the two kernels coincide definitionally. -/
theorem coveredSubleadingClassMass_eq_exactT {d : ℕ} {p : MoleculeData.Definition320TParameters}
    (parameters : Definition57Parameters) (ell : ℕ) (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (member : MoleculeData.ExactIsTRepresentative p (Quotient.out cls).1)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g phase =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (Quotient.out cls).1.data epsilon) *
        ∫⁻ state, ENNReal.ofReal |(Quotient.out cls).1.data.section14InputQ tau g state|
          ∂section14TopFixedKernel (Quotient.out cls).1 member.2.2.2.1
            (section14_exact_T_connected member) hasAtom d epsilon
            (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase) :=
  rfl

/-- A covered sub-leading `T` class whose representative violates NoTwo has
zero own-root mass at every root phase. -/
theorem coveredSubleadingClassMass_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    (parameters : Definition57Parameters) (ell : ℕ) (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out cls).1.data.incidence.NoTwoOvSegments) (phase : PhasePoint d) :
    coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g phase = 0 := by
  let root := (actualFNativePaperGeometry parameters ell).rooted (Quotient.out cls) supported hasAtom
  have zero := Section14FixedTopNoTwoZero.section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo
    (Quotient.out cls).1 root.uniqueRoot root.connected hasAtom hd he
    (coveredSubleadingClass_lowest parameters ell cls) tau g failure
    (Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d (Quotient.out cls).1.data epsilon) *
      ∫⁻ state, ENNReal.ofReal |(Quotient.out cls).1.data.section14InputQ tau g state|
        ∂section14TopFixedKernel (Quotient.out cls).1 root.uniqueRoot root.connected hasAtom d epsilon
          (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase) = 0
  rw [zero, mul_zero]

/-- The Bol norm of a NoTwo-violating covered class mass vanishes, for every
weight. -/
theorem coveredSubleadingClassMass_bolNorm_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    (parameters : Definition57Parameters) (ell : ℕ) (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out cls).1.data.incidence.NoTwoOvSegments) (beta : ℝ) :
    Kinetic.bolNorm beta
      (coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g) = 0 := by
  have zero : coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g =
      fun _ => 0 :=
    funext (coveredSubleadingClassMass_eq_zero_of_not_noTwo hd parameters ell cls supported hasAtom
      he tau g failure)
  rw [zero]
  simp [Kinetic.bolNorm, Kinetic.bolLocalSup, Kinetic.bolIntegrand]

/-- **The NoTwo-violating branch of `CoveredSubleadingClassRate`.** A covered
class with `rho > 0` whose representative violates NoTwo satisfies the rate
head's conclusion for every weight, constant, log power and width, with the
integer good count `g = rho`. -/
theorem coveredSubleadingClass_rate_of_not_noTwo {d : ℕ} (hd : 2 ≤ d) (Gamma : ℕ)
    (positiveGamma : 1 ≤ Gamma) (parameters : Definition57Parameters) (ell : ℕ)
    (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out cls).1.data.incidence.NoTwoOvSegments)
    (positiveRho : 0 < coveredMoleculeRho (Quotient.out cls).1) (beta C K width : ℝ) :
    ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho (Quotient.out cls).1 ≤ 10 * Gamma * good ∧
      Kinetic.bolNorm beta
          (coveredSubleadingClassMass parameters ell cls supported hasAtom epsilon tau g) ≤
        ENNReal.ofReal (coveredClassRate d C K epsilon width
          (Quotient.out cls).1.data.incidence.atomCount (coveredMoleculeRho (Quotient.out cls).1)
          good) := by
  refine ⟨coveredMoleculeRho (Quotient.out cls).1, positiveRho, ?_, ?_⟩
  · have tenGamma : 1 ≤ 10 * Gamma := by omega
    calc coveredMoleculeRho (Quotient.out cls).1
        = 1 * coveredMoleculeRho (Quotient.out cls).1 := (one_mul _).symm
      _ ≤ 10 * Gamma * coveredMoleculeRho (Quotient.out cls).1 :=
        Nat.mul_le_mul_right _ tenGamma
  · rw [coveredSubleadingClassMass_bolNorm_eq_zero_of_not_noTwo hd parameters ell cls supported
      hasAtom he tau g failure beta]
    exact zero_le

/-- **Zero-or-keyed dichotomy for the covered sub-leading `T` classes.** At a
physical layer, every supported positive-atom class either has zero own-root
mass at every root phase, or its representative satisfies NoTwo and is an
exact `T` representative of the layer's `T` parameters, so that the
NoTwo-keyed Choice 2 chain applies to it. -/
theorem coveredSubleadingClass_zero_or_keyed {d : ℕ} (hd : 2 ≤ d) (p : Proposition325Parameters)
    (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    (∀ phase : PhasePoint d, coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported
      hasAtom p.epsilon tau g phase = 0) ∨
      ((Quotient.out cls).1.data.incidence.NoTwoOvSegments ∧
        MoleculeData.ExactIsTRepresentative
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) (Quotient.out cls).1) := by
  by_cases noTwo : (Quotient.out cls).1.data.incidence.NoTwoOvSegments
  · exact Or.inr ⟨noTwo, coveredSubleadingClass_exactT p ell positive bounded cls supported⟩
  · exact Or.inl (coveredSubleadingClassMass_eq_zero_of_not_noTwo hd ⟨p.Lambda ell, p.Gamma⟩ ell
      cls supported hasAtom p.epsilon_positive tau g noTwo)

/-! ## The corrected `T^err` classes -/

/-- Every corrected `T^err` class representative lies in its source's layer
`ell ≥ 1`: the O-deletion keeps the layer bounds. -/
theorem coveredErrorClass_lowest {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) :
    1 ≤ (Quotient.out errorClass).1.data.layers.bounds.ellLo := by
  let generation : ExactDefinition320TErrorGeneration earlier (Quotient.out errorClass).1 :=
    Classical.choice (Quotient.out errorClass).2
  rw [congrArg LayerBounds.ellLo generation.created.creation.bounds_eq, generation.source_isExactT.1]
  exact earlier.ell_positive

/-- A corrected `T^err` class whose representative violates NoTwo has zero
own-root mass at every root phase. -/
theorem coveredErrorClassMass_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    {earlier : MoleculeData.Definition320TParameters} (errorClass : ExactDefinition320TError earlier)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out errorClass).1.data.incidence.NoTwoOvSegments) (phase : PhasePoint d) :
    coveredErrorClassMass errorClass epsilon tau g phase = 0 := by
  let M := (Quotient.out errorClass).1
  let generation : ExactDefinition320TErrorGeneration earlier M :=
    Classical.choice (Quotient.out errorClass).2
  have zero := Section14FixedTopNoTwoZero.section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo
    M generation.section14_unique_root generation.section14_connected generation.section14_data.1 hd he
    (coveredErrorClass_lowest errorClass) tau g failure
    (Kinetic.freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase)
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
      ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
        ∂section14TopFixedKernel M generation.section14_unique_root generation.section14_connected
          generation.section14_data.1 d epsilon
          (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase) = 0
  rw [zero, mul_zero]

/-- The Bol norm of a NoTwo-violating corrected `T^err` class mass vanishes. -/
theorem coveredErrorClassMass_bolNorm_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    {earlier : MoleculeData.Definition320TParameters} (errorClass : ExactDefinition320TError earlier)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out errorClass).1.data.incidence.NoTwoOvSegments) (beta : ℝ) :
    Kinetic.bolNorm beta (coveredErrorClassMass errorClass epsilon tau g) = 0 := by
  have zero : coveredErrorClassMass errorClass epsilon tau g = fun _ => 0 :=
    funext (coveredErrorClassMass_eq_zero_of_not_noTwo hd errorClass he tau g failure)
  rw [zero]
  simp [Kinetic.bolNorm, Kinetic.bolLocalSup, Kinetic.bolIntegrand]

/-- **The NoTwo-violating branch of `CoveredErrorClassRate`.** A corrected
`T^err` class whose representative violates NoTwo satisfies the rate head's
conclusion for every weight, constant, log power and width, with the integer
good count `g = rho + 1`. -/
theorem coveredErrorClass_rate_of_not_noTwo {d : ℕ} (hd : 2 ≤ d) (Gamma : ℕ)
    (positiveGamma : 1 ≤ Gamma) {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ (Quotient.out errorClass).1.data.incidence.NoTwoOvSegments)
    (beta C K width : ℝ) :
    ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho (Quotient.out errorClass).1 ≤ 10 * Gamma * good + 1 ∧
      Kinetic.bolNorm beta (coveredErrorClassMass errorClass epsilon tau g) ≤
        ENNReal.ofReal (coveredClassRate d C K epsilon width
          ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
          (coveredMoleculeRho (Quotient.out errorClass).1) good) := by
  refine ⟨coveredMoleculeRho (Quotient.out errorClass).1 + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · have tenGamma : 1 ≤ 10 * Gamma := by omega
    calc coveredMoleculeRho (Quotient.out errorClass).1
        ≤ 1 * (coveredMoleculeRho (Quotient.out errorClass).1 + 1) := by omega
      _ ≤ 10 * Gamma * (coveredMoleculeRho (Quotient.out errorClass).1 + 1) :=
        Nat.mul_le_mul_right _ tenGamma
      _ ≤ 10 * Gamma * (coveredMoleculeRho (Quotient.out errorClass).1 + 1) + 1 := Nat.le_succ _
  · rw [coveredErrorClassMass_bolNorm_eq_zero_of_not_noTwo hd errorClass he tau g failure beta]
    exact zero_le

/-- **Zero-or-keyed dichotomy for the corrected `T^err` classes.** Every
class either has zero own-root mass at every root phase, or its error
representative satisfies NoTwo and so does its `T` source (through the same
O-deletion); the latter is the input of the NoTwo-keyed error operations. -/
theorem coveredErrorClass_zero_or_keyed {d : ℕ} (hd : 2 ≤ d)
    {earlier : MoleculeData.Definition320TParameters} (errorClass : ExactDefinition320TError earlier)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    (∀ phase : PhasePoint d, coveredErrorClassMass errorClass epsilon tau g phase = 0) ∨
      ((Quotient.out errorClass).1.data.incidence.NoTwoOvSegments ∧
        (Classical.choice (Quotient.out errorClass).2 :
          ExactDefinition320TErrorGeneration earlier (Quotient.out errorClass).1).source.data.incidence.NoTwoOvSegments) := by
  by_cases noTwo : (Quotient.out errorClass).1.data.incidence.NoTwoOvSegments
  · exact Or.inr ⟨noTwo,
      (Classical.choice (Quotient.out errorClass).2 :
        ExactDefinition320TErrorGeneration earlier (Quotient.out errorClass).1).created.creation.noTwoOvSegments
        noTwo⟩
  · exact Or.inl (coveredErrorClassMass_eq_zero_of_not_noTwo hd errorClass he tau g noTwo)

end

end Boltzmann.Main
