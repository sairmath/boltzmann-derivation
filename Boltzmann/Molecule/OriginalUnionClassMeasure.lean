module

public import Boltzmann.Molecule.Definition814OriginalVectorMeasure

/-!
# One original vector chain per union-affected maximal class


The two selections are subsets of the SAME original atom carrier. Their
union-affected class carrier is a subtype of the original maximal edge
classes, with membership affected by the first OR the second selection.
It is not a sum of affected carriers: a class affected by both receives
one original high-to-low bond chain and one native phase-space root.
The first-only and second-only portions are obtained by excluding the
other affected predicate on this same carrier; neither creates new roots.

Positive original bond count is derived from either affected witness.
Each measure is constructed through the existing ordered residual-Dirac
chain, before its one-root normalization is proved. Finite-product
normalization then follows from the actual per-class measure equalities,
not from a common support or a probability assumption on native volume.
The empty union is included by the same finite Pi-volume statement.

This is the original union-class chain measure only. Its remaining
union-class/untouched-star coordinate chart, actual nested-cut source
comparison, radial factors and Proposition 8.18 are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalUnionClassMeasure

open Classical MeasureTheory
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

/-- Original maximal classes affected by either original selection,
counted once even when both predicates hold. -/
abbrev UnionClass (hpath : M.LinePathWellFormed) (first second : Finset M.Atom) :=
  {edgeClass : M.MaximalOvSegment //
    OriginalClassAffected hpath first edgeClass ∨ OriginalClassAffected hpath second edgeClass}

variable (hpath : M.LinePathWellFormed) (first second : Finset M.Atom)

/-- The first selection's affected class keeps its literal original class. -/
def firstClass (edgeClass : AffectedOriginalClass hpath first) :
    UnionClass hpath first second :=
  ⟨edgeClass.val, Or.inl edgeClass.property⟩

/-- The second selection uses the SAME union carrier, not a second copy. -/
def secondClass (edgeClass : AffectedOriginalClass hpath second) :
    UnionClass hpath first second :=
  ⟨edgeClass.val, Or.inr edgeClass.property⟩

theorem firstClass_injective : Function.Injective (firstClass hpath first second) := by
  intro left right same
  apply Subtype.ext
  exact congrArg (fun entry : UnionClass hpath first second => entry.val) same

theorem secondClass_injective : Function.Injective (secondClass hpath first second) := by
  intro left right same
  apply Subtype.ext
  exact congrArg (fun entry : UnionClass hpath first second => entry.val) same

/-- Overlap is exactly equality of the original maximal edge classes.
Thus shared classes cannot acquire two independent root variables. -/
theorem firstClass_eq_secondClass_iff
    (left : AffectedOriginalClass hpath first) (right : AffectedOriginalClass hpath second) :
    firstClass hpath first second left = secondClass hpath first second right ↔
      left.val = right.val := by
  constructor
  · intro same
    exact congrArg (fun entry : UnionClass hpath first second => entry.val) same
  · intro same
    apply Subtype.ext
    exact same

/-- Each class in the literal union has a nonempty original bond chain;
neither a nonempty-union premise nor a chosen affected-side label is needed. -/
theorem bondCount_positive (hacyclic : M.ParentAcyclic)
    (edgeClass : UnionClass hpath first second) :
    0 < (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length := by
  rcases edgeClass.property with affected | affected
  · exact affectedOriginalBondCount_positive hpath hacyclic first ⟨edgeClass.val, affected⟩
  · exact affectedOriginalBondCount_positive hpath hacyclic second ⟨edgeClass.val, affected⟩

/-- The original high-to-low order, with its proved successor length. -/
def chainOrder (hacyclic : M.ParentAcyclic) (edgeClass : UnionClass hpath first second) :
    Fin ((bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 + 1) ≃
      OriginalBond (canonicalOriginalSegment hpath edgeClass.val) :=
  chainBondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) _ (by
    have positive := bondCount_positive hpath first second hacyclic edgeClass
    omega)

/-- Genuine ordered residual-Dirac measure on the unchanged original bonds.
The diagonal value below is proved, not used to define this measure. -/
def chainMeasure (hacyclic : M.ParentAcyclic) (d : ℕ)
    (edgeClass : UnionClass hpath first second) :
    Measure (OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d) :=
  definition814ChainMeasureOnCarrier (chainOrder hpath first second hacyclic edgeClass)

/-- Exact one-root native-volume normalization for every union class. -/
theorem chainMeasure_eq_root_map (hacyclic : M.ParentAcyclic) (d : ℕ)
    (edgeClass : UnionClass hpath first second) :
    chainMeasure hpath first second hacyclic d edgeClass =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root) :=
  definition814ChainMeasureOnCarrier_eq_diagonal
    (chainOrder hpath first second hacyclic edgeClass)

/-- A true original bond coordinate recovers the root from its constant
phases, so this diagonal reader is a measurable embedding. -/
theorem measurableEmbedding_constantPhases (hacyclic : M.ParentAcyclic) (d : ℕ)
    (edgeClass : UnionClass hpath first second) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (chainOrder hpath first second hacyclic edgeClass 0)

/-- Sigma finiteness follows from the proved normalized measure and
embedding. Native root volume is not asserted to be a probability. -/
instance chainMeasure_sigmaFinite (hacyclic : M.ParentAcyclic) (d : ℕ)
    (edgeClass : UnionClass hpath first second) :
    SigmaFinite (chainMeasure hpath first second hacyclic d edgeClass) := by
  rw [chainMeasure_eq_root_map]
  exact (measurableEmbedding_constantPhases hpath first second hacyclic d edgeClass).sigmaFinite_map

/-- Every phase coordinate still names an original bond in its own
original maximal class. -/
abbrev UnionBondPhases (d : ℕ) :=
  ∀ edgeClass : UnionClass hpath first second,
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d

/-- Finite product of the independently constructed original chains. -/
def chainProduct (hacyclic : M.ParentAcyclic) (d : ℕ) :
    Measure (UnionBondPhases hpath first second d) := by
  classical
  exact Measure.pi (chainMeasure hpath first second hacyclic d)

/-- One native root for each member of the duplicate-free union. The
statement also covers the empty union, without inserting an extra phase. -/
theorem chainProduct_eq_root_map (hacyclic : M.ParentAcyclic) (d : ℕ) :
    chainProduct hpath first second hacyclic d =
      (volume : Measure (UnionClass hpath first second → PhasePoint d)).map
        (fun (roots : UnionClass hpath first second → PhasePoint d)
          (edgeClass : UnionClass hpath first second)
          (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) =>
          roots edgeClass) := by
  classical
  letI : ∀ edgeClass : UnionClass hpath first second,
      SigmaFinite ((volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root)) :=
    fun edgeClass =>
      (measurableEmbedding_constantPhases hpath first second hacyclic d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : UnionClass hpath first second =>
        (volume : Measure (PhasePoint d)).map
          (fun root : PhasePoint d =>
            fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root)) := by
      unfold chainProduct
      congr 1
      funext edgeClass
      exact chainMeasure_eq_root_map hpath first second hacyclic d edgeClass
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : UnionClass hpath first second => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : UnionClass hpath first second) (root : PhasePoint d)
        (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) => root)
      (fun _ => (measurable_pi_iff.mpr (fun _ => measurable_id)).aemeasurable)).symm

/-- Actual finite-chain integration equals integration over those same
independent original roots, including infinite lower-integral values. -/
theorem lintegral_chainProduct (hacyclic : M.ParentAcyclic) (d : ℕ)
    (Q : UnionBondPhases hpath first second d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂chainProduct hpath first second hacyclic d) =
      ∫⁻ roots : UnionClass hpath first second → PhasePoint d,
        Q (fun edgeClass _ => roots edgeClass) := by
  rw [chainProduct_eq_root_map]
  exact lintegral_map hQ
    (measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass)

/-- All union classes satisfy their original bond-copy equations on ONE
full-measure set, derived from the proved product measure rather than
retained as a source-support assumption. -/
theorem ae_chainProduct_diagonal (hacyclic : M.ParentAcyclic) (d : ℕ) :
    ∀ᵐ phases ∂chainProduct hpath first second hacyclic d,
      ∀ edgeClass left right, phases edgeClass left = phases edgeClass right := by
  classical
  have measurableDiagonal : MeasurableSet
      {phases : UnionBondPhases hpath first second d |
        ∀ edgeClass left right, phases edgeClass left = phases edgeClass right} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun left =>
      MeasurableSet.iInter fun right => measurableSet_eq_fun
        ((measurable_pi_apply left).comp (measurable_pi_apply edgeClass))
        ((measurable_pi_apply right).comp (measurable_pi_apply edgeClass))
  rw [chainProduct_eq_root_map]
  apply (ae_map_iff
    (measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass).aemeasurable
    measurableDiagonal).2
  exact Filter.Eventually.of_forall fun _ _ _ _ => rfl

end

end Boltzmann.Molecule.OriginalUnionClassMeasure
