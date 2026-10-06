module

public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
public import Boltzmann.Molecule.Section14CanonicalInputTransport
public import Boltzmann.Molecule.Section14RootBoundaryConvention
public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The full one-root F sum with the literal Section 14 native kernel

This definition retains the original class, the complete nonroot orbit,
its factorial, the overlap sign, and the original strict-domain input.
The actual F component-root clause constructs the root geometry below.
It contains no equality of operators or integral values, and makes no
comparison with the retired exact-root-fiber package.

Measurability and AE identification with the actual Chapter 5 operator are
separate producer obligations. Defining this step does not prove them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ActualFNativePaperStep

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open RetainedFixedTopDisintegration
open scoped BigOperators

noncomputable section

/-- Only the actual rooted geometry needed to construct the paper kernel.
The terminal atom is retained as an original finite identity. -/
structure NativePaperRootData (M : LabeledMolecule) where
  uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M
  connected : ∀ line : M.data.incidence.Line,
    definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      definition57ExactComponentOfLine M line
  current : M.data.incidence.Atom
  noParent : ∀ parent : M.data.incidence.Atom,
    ¬ M.data.incidence.Parent parent current

/-- The structural witnesses needed on the actual F family.
No old Definition 3.20 compatibility is a field of this interface. -/
structure ActualFNativePaperGeometry (parameters : Definition57Parameters) (ell : ℕ) where
  rooted : ∀ M : Definition57ExactF parameters ell 1,
    M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0 →
    Nonempty M.1.data.incidence.Atom → NativePaperRootData M.1

/-- Actual F's component-root clause produces the rooted geometry directly.
The last atom of the existing acyclic schedule has no parent. No legacy
representative compatibility or kernel equality is assumed. -/
def actualFNativePaperGeometry (parameters : Definition57Parameters) (ell : ℕ) :
    ActualFNativePaperGeometry parameters ell where
  rooted M _ hasAtom := by
    have uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
    have connected (line : M.1.data.incidence.Line) :
        definition57ExactComponentOfLine M.1 (M.1.section14RootLine uniqueRoot) =
          definition57ExactComponentOfLine M.1 line := by
      obtain ⟨other, otherRoot, read⟩ :=
        M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
      have same := uniqueRoot.1.unique otherRoot (M.1.section14RootLine_isRoot uniqueRoot)
      simpa only [same] using read
    have count_positive : 0 < M.1.data.incidence.atomCount := by
      rcases hasAtom with ⟨atom⟩
      exact (Nat.zero_le atom.val.val).trans_lt atom.val.isLt
    let schedule := M.1.wellFormed.parentAcyclic.definition73AtomLinearization
    let last : Fin M.1.data.incidence.atomCount :=
      ⟨M.1.data.incidence.atomCount - 1, by omega⟩
    refine ⟨uniqueRoot, connected, schedule.atomAt last, ?_⟩
    intro parent relation
    have earlier := schedule.indexOf_lt_of_parent relation
    rw [schedule.indexOf_atomAt] at earlier
    have parent_bound := (schedule.indexOf parent).isLt
    change M.1.data.incidence.atomCount - 1 < (schedule.indexOf parent).val at earlier
    omega

/-- One actual representative's native row, with the original unsupported
zero branch and the atom-free free-transport branch kept explicit. -/
def actualFNativePaperRow {parameters : Definition57Parameters} {ell d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty M.1.data.incidence.Atom then
      let root := geometry.rooted M supported hasAtom
      let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
      let noParent : ∀ parent : boundary.data.incidence.Atom,
          ¬ boundary.data.incidence.Parent parent root.current :=
        fun parent relation => root.noParent parent
          ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
            parent root.current).mp relation)
      (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon *
        ∫ state, boundary.data.section14InputQ tau g state
          ∂retainedFixedTopKernel
            (boundary.section14CanonicalLastSchedule root.current noParent)
            boundary.wellFormed.linePathWellFormed boundary.section14CanonicalPresentations
            epsilon (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.val : ℝ))) phase)
    else g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)
  else 0

/-- The original complete one-root class/orbit sum. A representative is
normalized exactly as in Remark 5.13; no orbit row is made constant. -/
def actualFNativePaperStep {d : ℕ} (parameters : Definition57Parameters) (ell : ℕ)
    (geometry : ActualFNativePaperGeometry parameters ell) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  ∑' cls : Definition511T parameters ell,
    let M := definition57ExactFRemark513NormalizedRepresentative
      parameters ell 1 (Quotient.out cls)
    (∑ permutation : NonrootLinePermutation M.1,
      actualFNativePaperRow geometry
        (definition57ExactFRelabelByNonrootPermutation parameters ell 1 M permutation)
        epsilon tau g phase) /
      ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

/-- The actual kernel integral is measurable even at inputs where its
Bochner integral is undefined. The latter has the standard zero value. -/
theorem actualFNativePaperRow_measurable {parameters : Definition57Parameters} {ell d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    Measurable (actualFNativePaperRow geometry M epsilon tau g) := by
  unfold actualFNativePaperRow
  split_ifs with supported hasAtom
  · let root := geometry.rooted M supported hasAtom
    let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
    let noParent : ∀ parent : boundary.data.incidence.Atom,
        ¬ boundary.data.incidence.Parent parent root.current :=
      fun parent relation => root.noParent parent
        ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
          parent root.current).mp relation)
    have measurableIntegral :=
      ((boundary.data.section14InputQ_measurable tau g hg).stronglyMeasurable.integral_kernel
        (κ := retainedFixedTopKernel
          (boundary.section14CanonicalLastSchedule root.current noParent)
          boundary.wellFormed.linePathWellFormed boundary.section14CanonicalPresentations
          epsilon)).measurable
    exact measurable_const.mul
      (measurableIntegral.comp (Measurable.of_eval fun _ =>
        Kinetic.measurable_freeTransport _))
  · exact hg.comp (Kinetic.measurable_freeTransport _)
  · exact measurable_const

/-- The complete original class/orbit sum preserves measurability. -/
theorem actualFNativePaperStep_measurable {d : ℕ}
    (parameters : Definition57Parameters) (ell : ℕ)
    (geometry : ActualFNativePaperGeometry parameters ell) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    Measurable (actualFNativePaperStep parameters ell geometry epsilon tau g) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  unfold actualFNativePaperStep
  simp_rw [tsum_fintype]
  apply Finset.measurable_sum
  intro cls _
  exact (Finset.measurable_sum _ (fun permutation _ =>
    actualFNativePaperRow_measurable geometry _ epsilon tau g hg)).div_const _

/-- Rooted geometry for each positive layer, fixed independently of f0 or q. -/
structure NativeRecursionGeometry (parameters : Proposition325Parameters) where
  layer : ∀ ell, 1 ≤ ell → ell ≤ parameters.L →
    ActualFNativePaperGeometry ⟨parameters.Lambda ell, parameters.Gamma⟩ ell

/-- The actual structural producer is independent of f0, q and epsilon. -/
def actualNativeRecursionGeometry (parameters : Proposition325Parameters) :
    NativeRecursionGeometry parameters where
  layer ell _ _ := actualFNativePaperGeometry ⟨parameters.Lambda ell, parameters.Gamma⟩ ell

/-- The pointwise native recursion is fixed by its actual kernel formula.
After the used layers it is held constant; no estimate uses that extension. -/
def nativeLayerFactors {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (f0 : OneParticleProbabilityDensity d) :
    ℕ → PhasePoint d → ℝ
  | 0 => fun phase => (f0 phase).toReal
  | n + 1 => if bounded : n + 1 ≤ parameters.L then
      actualFNativePaperStep ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (geometry.layer (n + 1) (by omega) bounded) parameters.epsilon parameters.tau
        (nativeLayerFactors parameters geometry f0 n)
    else nativeLayerFactors parameters geometry f0 n

theorem nativeLayerFactors_zero {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (f0 : OneParticleProbabilityDensity d) :
    nativeLayerFactors parameters geometry f0 0 = fun phase => (f0 phase).toReal := rfl

theorem nativeLayerFactors_succ {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (f0 : OneParticleProbabilityDensity d)
    (n : ℕ) (bounded : n + 1 ≤ parameters.L) :
    nativeLayerFactors parameters geometry f0 (n + 1) =
      actualFNativePaperStep ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (geometry.layer (n + 1) (by omega) bounded) parameters.epsilon parameters.tau
        (nativeLayerFactors parameters geometry f0 n) := by
  rw [nativeLayerFactors, dite_eq_left bounded]

end
end Boltzmann.Estimates.Section14ActualFNativePaperStep
