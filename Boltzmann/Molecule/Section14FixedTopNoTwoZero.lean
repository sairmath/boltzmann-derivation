module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoMeasure
public import Boltzmann.Molecule.Section14RetainedPhaseShift
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain
public import Boltzmann.Molecule.Section14RootBoundaryInput
public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# A NoTwo violation has zero retained fixed-top Section 14 mass at every root

Locked source: arXiv:2408.07818v3, Proposition 10.4(2) (printed pages
96--97), the single-layer input (14.1)--(14.2) and the sub-leading class
sums (14.3)--(14.4) on printed page 169. This is the fixed-top analogue of
the P6.2 zero-or-qualified dichotomy
(`Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo`).

For an original molecule violating NoTwo, the actual regular joint measure of
its Section 14 root boundary vanishes on the whole literal time domain (7.5)
(`definition73ScheduledRegularJointMeasure_restrict_eq_zero_of_not_noTwoOvSegments`).
Its exact retained-top disintegration makes the fiber masses of that domain
vanish for almost every fixed top tuple. The root boundary has exactly one
fixed top edge, and the actual retained kernel is covariant under one common
phase translation (`section14_retainedFixedTopKernel_phaseShift`), which
preserves the time domain. So the fiber mass is the same at EVERY tuple and is
therefore zero at every tuple: no almost-everywhere statement is restricted to
a singular fiber. The literal (14.1) input is zero off that domain, so its
absolute integral against the Section 14 composition kernel `K_B` is zero at
every root phase, for every signed density, layer width and positive radius.

No realizing trajectory, no time injectivity and no regularity premise is
used; the original molecule, kernel, input and time domain are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopNoTwoZero

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

section Boundary

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- The root convention changes only end decorations, so the original
segment incidence and a NoTwo violation persist on the root boundary. -/
theorem boundary_not_noTwo (failure : ¬ M.data.incidence.NoTwoOvSegments) :
    ¬ (B).data.incidence.NoTwoOvSegments := by
  intro noTwo
  apply failure
  intro a b distinct first second firstA firstB secondA secondB
  have boundaryMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
      (member : atom ∈ M.data.incidence.segmentAtoms edge) :
      atom ∈ (B).data.incidence.segmentAtoms edge := by
    obtain ⟨port, atAtom, same⟩ := (M.data.incidence.mem_segmentAtoms edge atom).mp member
    exact ((B).data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
  exact noTwo a b distinct first second (boundaryMember first a firstA)
    (boundaryMember first b firstB) (boundaryMember second a secondA) (boundaryMember second b secondB)

/-- The root boundary has at most one literal fixed top edge. -/
theorem fixedTopEdge_subsingleton :
    Subsingleton (FixedTopEdge (B).data.incidence) := by
  refine ⟨fun first second => ?_⟩
  have root (edge : FixedTopEdge (B).data.incidence) :
      edge.1.1 = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 :=
    (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge.1.1).mp
      (((B).data.incidence.mem_fixedEndEdges edge.1.1).mp edge.2)
  exact Subtype.ext (Subtype.ext ((root first).trans (root second).symm))

/-- Any two fixed-top tuples of the root boundary differ by one common
phase translation. -/
theorem fixedTop_eq_shift {d : ℕ} (first second : FixedTopPhase d (B).data.incidence) :
    ∃ offset : PhasePoint d, second = fun edge => (· + offset) (first edge) := by
  haveI := fixedTopEdge_subsingleton M uniqueRoot connected hasAtom
  by_cases nonempty : Nonempty (FixedTopEdge (B).data.incidence)
  · obtain ⟨anchor⟩ := nonempty
    refine ⟨second anchor - first anchor, ?_⟩
    funext edge
    obtain rfl : edge = anchor := Subsingleton.elim _ _
    simp
  · refine ⟨0, ?_⟩
    funext edge
    exact (nonempty ⟨edge⟩).elim

private theorem volume_univ_ne_zero {d : ℕ} :
    (volume : Measure (FixedTopPhase d (B).data.incidence)) Set.univ ≠ 0 := by
  rw [volume_pi, Measure.pi_univ]
  apply Finset.prod_ne_zero_iff.mpr
  intro edge _
  exact (Measure.measure_univ_pos.mpr (NeZero.ne _)).ne'

/-- **NoTwo zero mass of the retained fixed-top source.** If the original
molecule violates Proposition 10.4(2), the actual retained fixed-top kernel
of its Section 14 root boundary gives zero mass to the literal whole time
domain (7.5), at EVERY fixed top tuple, for every schedule and presentation
family. The whole regular joint measure vanishes on that domain, its
retained-top disintegration makes the fiber masses vanish almost everywhere,
and the common phase translation of the root boundary's single fixed top
edge makes the fiber mass independent of the tuple. -/
theorem retained_domain_mass_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (lowest : 1 ≤ M.data.layers.bounds.ellLo) (tau : PositiveLayerWidth)
    (failure : ¬ M.data.incidence.NoTwoOvSegments)
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed : FixedTopPhase d (B).data.incidence) :
    retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon fixed
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain (B).data.layers tau) = 0 := by
  let K := retainedFixedTopKernel (d := d) schedule (B).wellFormed.linePathWellFormed
    presentations epsilon
  let E : Set (Definition73AllEdgeRealAssociatedVariables d (B).data.incidence) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain (B).data.layers tau
  have measurableE : MeasurableSet E :=
    (measurableSet_definition73RealAssociatedTimeDomain _ tau).preimage measurable_snd
  have jointZero :
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) E = 0 := by
    have restrictZero :=
      (B).wellFormed.definition73ScheduledRegularJointMeasure_restrict_eq_zero_of_not_noTwoOvSegments
        hd lowest (MoleculeDataIso.canonicalNormalizedLineLabeling (B).data) presentations tau he
        (definition73RealAssociatedTimeDomain (B).data.layers tau) subset_rfl schedule
        (measurableSet_definition73RealAssociatedTimeDomain _ tau)
        (boundary_not_noTwo M uniqueRoot connected hasAtom failure)
    have applied := congrArg (fun μ : Measure (Definition73AllEdgeRealAssociatedVariables d
      (B).data.incidence) => μ Set.univ) restrictZero
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.coe_zero, Pi.zero_apply] using applied
  have integralZero : ∫⁻ z, K z E ∂(volume : Measure (FixedTopPhase d (B).data.incidence)) = 0 := by
    have identity := lintegral_joint_eq_retainedFixedTop schedule (B).wellFormed.linePathWellFormed
      presentations (by omega : 0 < d) he
      (measurable_one.indicator measurableE :
        Measurable (E.indicator (1 : Definition73AllEdgeRealAssociatedVariables d
          (B).data.incidence → ℝ≥0∞)))
    rw [lintegral_indicator_one measurableE, jointZero] at identity
    simp_rw [lintegral_indicator_one measurableE] at identity
    exact identity.symm
  have constant : ∀ z z' : FixedTopPhase d (B).data.incidence, K z' E = K z E := by
    intro z z'
    obtain ⟨offset, rfl⟩ := fixedTop_eq_shift M uniqueRoot connected hasAtom z z'
    rw [← section14_retainedFixedTopKernel_phaseShift schedule _ presentations epsilon offset z,
      Measure.map_apply
        (Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv.measurable measurableE]
    rfl
  have collapse : ∫⁻ z, K z E ∂(volume : Measure (FixedTopPhase d (B).data.incidence)) =
      K fixed E * (volume : Measure (FixedTopPhase d (B).data.incidence)) Set.univ := by
    rw [show (fun z => K z E) = fun _ => K fixed E from funext fun z => constant fixed z,
      lintegral_const]
  rw [collapse] at integralZero
  exact (mul_eq_zero.mp integralZero).resolve_right
    (volume_univ_ne_zero M uniqueRoot connected hasAtom)

/-- **Every root phase: a NoTwo violation has zero retained Section 14
input mass.** For every fixed top tuple of the root boundary (in particular
every root phase), every signed input density g and every layer width, the
literal (14.1) input integrated in absolute value against the composition
kernel `K_B` is zero when the original molecule violates NoTwo. -/
theorem section14TopFixedKernel_inputQ_lintegral_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ M.data.incidence.NoTwoOvSegments)
    (fixed : FixedTopPhase d (B).data.incidence) :
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon fixed = 0 := by
  let wf := (B).wellFormed
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  let presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair wf.linePathWellFormed
      ((B).data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom)
  rw [section14TopFixedKernel_eq M uniqueRoot connected hasAtom d he schedule presentations]
  let E : Set (Definition73AllEdgeRealAssociatedVariables d (B).data.incidence) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain (B).data.layers tau
  have measurableE : MeasurableSet E :=
    (measurableSet_definition73RealAssociatedTimeDomain _ tau).preimage measurable_snd
  have zero := retained_domain_mass_eq_zero_of_not_noTwo M uniqueRoot connected hasAtom hd he
    lowest tau failure schedule presentations fixed
  have supported : (fun state : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence =>
      ENNReal.ofReal |M.data.section14InputQ tau g state|) =
      E.indicator (fun state => ENNReal.ofReal |M.data.section14InputQ tau g state|) := by
    funext state
    by_cases inside : state ∈ E
    · rw [Set.indicator_of_mem inside]
    · rw [Set.indicator_of_notMem inside]
      have outside : state.2 ∉ definition73RealAssociatedTimeDomain M.data.layers tau :=
        fun member => inside
          ((M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau state.2).mpr member)
      have value : M.data.section14InputQ tau g state = 0 := by
        unfold MoleculeData.section14InputQ
        exact ite_eq_right outside
      rw [value, abs_zero, ENNReal.ofReal_zero]
  rw [supported, lintegral_indicator measurableE, Measure.restrict_eq_zero.mpr zero,
    lintegral_zero_measure]

/-- The same zero at the constant root tuple used by the Section 14 class
sums (14.3)--(14.4): every root phase, no exceptional set. -/
theorem section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (failure : ¬ M.data.incidence.NoTwoOvSegments) (root : PhasePoint d) :
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon (fun _ => root) = 0 :=
  section14TopFixedKernel_inputQ_lintegral_eq_zero_of_not_noTwo M uniqueRoot connected hasAtom
    hd he lowest tau g failure (fun _ => root)

/-- Zero-or-NoTwo dichotomy at every root phase: either the original
molecule satisfies NoTwo, or its retained (14.1) input mass vanishes. -/
theorem section14TopFixedKernel_inputQ_zero_or_noTwo {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    (∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon (fun _ => root)) = 0 ∨
      M.data.incidence.NoTwoOvSegments := by
  by_cases noTwo : M.data.incidence.NoTwoOvSegments
  · exact Or.inr noTwo
  · exact Or.inl (section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo M uniqueRoot
      connected hasAtom hd he lowest tau g noTwo root)

end Boundary

/-- Exact T form at every root phase: membership supplies the unique root,
complete connectedness and the positive lowest layer `ell`. -/
theorem exactT_section14TopFixedKernel_inputQ_lintegral_eq_zero_of_not_noTwo
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (failure : ¬ M.data.incidence.NoTwoOvSegments) (root : PhasePoint d) :
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M member.2.2.2.1 (section14_exact_T_connected member) hasAtom d
        epsilon (fun _ => root) = 0 :=
  section14TopFixedKernel_root_inputQ_lintegral_eq_zero_of_not_noTwo M member.2.2.2.1
    (section14_exact_T_connected member) hasAtom hd he (member.1 ▸ p.ell_positive) tau g failure root

end
end Boltzmann.Molecule.Section14FixedTopNoTwoZero
