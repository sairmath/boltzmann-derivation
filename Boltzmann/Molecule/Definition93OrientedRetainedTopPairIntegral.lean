module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopComplement

/-!
# Literal ordered-top pair integral for the original retained-top source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the original top-coordinate step toward (9.26).

For EVERY supplied tuple of original fixed TOP phases, the existing
retained-top kernel is integrated over the literal ordered F top pair.
The original complement chart preserves native volume with coefficient
one; the full original backward raw kernel and SAME joint test remain.
The no-empty hypothesis is explicit because an isolated empty line would
contribute an additional original complementary top coordinate.

This does not condition the original fixed F bottom, unroll the two
contact kernels, or claim the mixed-fixed cutting/source identity. No
positivity, atom-kind, normalization, integrability or source-law premise
is added. All original raw coordinates and signed atom times remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedRetainedTopPairIntegral

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The exact original retained-fixed-TOP integral, with only its actual
complementary native volume changed to the literal ordered F top pair.
This equality holds at every fixed tuple, not just almost everywhere. -/
theorem lintegral_retainedFixedTopKernel_eq_topPair
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot other : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    ∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed =
      ∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
          presentations epsilon
          ((topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF))
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  let hp := wellFormed.linePathWellFormed
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  letI := isSFiniteKernel_backwardRegularStateKernel
    (d := d) schedule hp presentations epsilon
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule hp presentations epsilon
        ((topSplit hp).symm (fixed, chart.symm topF))
      ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
  rw [lintegral_retainedFixedTopKernel schedule hp presentations epsilon fixed hQ]
  have hraw : Measurable (fun top : Definition73LinePhaseConfiguration d data.incidence =>
      ∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon top) :=
    hQ.lintegral_kernel
  have hinner : Measurable (fun other : ComplementTopPhase d hp =>
      ∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon
        ((topSplit hp).symm (fixed, other))) :=
    hraw.comp ((topSplit hp).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have preserving := measurePreserving_complementTopPairChart data wellFormed F G different
    exhaustive presentations slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  exact ((preserving.symm chart).lintegral_comp hinner).symm

end

end Boltzmann.Molecule.OrientedRetainedTopPairIntegral
