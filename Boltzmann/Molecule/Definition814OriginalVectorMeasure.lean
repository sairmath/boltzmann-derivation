module

public import Boltzmann.Molecule.Definition814OriginalVectorChart
public import Boltzmann.Molecule.Definition814OriginalBondChainMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Simultaneous original vector-chain support and actual port phases

For every actual mixed maximal class, the genuine original high-to-low
bond order transports the independently recursively constructed residual
Dirac chain. Its positive bond count is derived from mixed source atom
selection. The finite product of these original chain measures is then
combined with native volume on untouched original nonfixed edges. Original
fixed inputs are held fixed through the exact original edge chart.

The resulting measure is explicitly VECTOR-ONLY: it is not the complete
original molecule's contact/flux/time/Q measure. Under this measure the
original classwise bond-diagonal condition is proved almost everywhere,
not supplied as an assumption. Consequently the actual general-cut port
reader agrees almost everywhere with every original port phase. This does
not prove the complete Proposition 8.14 operator or the literal lowest-C
printed bottom-edge prescription.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalVectorMeasure

open Classical MeasureTheory AffectedSegmentPorts GeneralCutLinePath
open GeneralCutAnchors GeneralCutPhaseReader OriginalVectorChart
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom) (d : ℕ)

/-- Exact successor-length coordinates on each actual original bond
carrier. No separate nonempty-bond premise is assumed. -/
def affectedOriginalChainOrder (edgeClass : AffectedOriginalClass hpath selection) :
    Fin ((bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 + 1) ≃
      OriginalBond (canonicalOriginalSegment hpath edgeClass.val) :=
  chainBondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) _ (by
    have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
    omega)

/-- The literal residual-Dirac chain measure, transported to the SAME
original bonds through their actual source order. It is not defined as
the diagonal measure that the following theorem will prove it to be. -/
def affectedOriginalVectorChainMeasure (edgeClass : AffectedOriginalClass hpath selection) :
    Measure (OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d) :=
  definition814ChainMeasureOnCarrier
    (affectedOriginalChainOrder hpath hacyclic selection edgeClass)

/-- Exact one-original-root volume normalization for each original class. -/
theorem affectedOriginalVectorChainMeasure_eq_diagonal
    (edgeClass : AffectedOriginalClass hpath selection) :
    affectedOriginalVectorChainMeasure hpath hacyclic selection d edgeClass =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root) :=
  definition814ChainMeasureOnCarrier_eq_diagonal
    (affectedOriginalChainOrder hpath hacyclic selection edgeClass)

include hacyclic in
/-- The diagonal map is a genuine measurable embedding: its inverse on
the image reads an actual original anchor bond, whose existence was proved. -/
theorem measurableEmbedding_affectedOriginalConstantPhases
    (edgeClass : AffectedOriginalClass hpath selection) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro first second same
  exact congrFun same (affectedAnchorBond hpath hacyclic selection edgeClass)

/-- Sigma finiteness follows from the exact normalized chain value and
the proved injective original-coordinate diagonal, not a probability claim. -/
instance affectedOriginalVectorChainMeasureSigmaFinite
    (edgeClass : AffectedOriginalClass hpath selection) :
    SigmaFinite (affectedOriginalVectorChainMeasure hpath hacyclic selection d edgeClass) := by
  rw [affectedOriginalVectorChainMeasure_eq_diagonal]
  exact (measurableEmbedding_affectedOriginalConstantPhases
    hpath hacyclic selection d edgeClass).sigmaFinite_map

private theorem measurableSet_bondDiagonal
    (edgeClass : AffectedOriginalClass hpath selection) :
    MeasurableSet {phases : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d |
      ∀ first second, phases first = phases second} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun first => MeasurableSet.iInter fun second =>
    measurableSet_eq_fun (measurable_pi_apply first) (measurable_pi_apply second)

/-- Actual original residual-chain measure supplies the bond-diagonal
condition almost everywhere, rather than postulating that condition. -/
theorem ae_affectedOriginalVectorChain_diagonal
    (edgeClass : AffectedOriginalClass hpath selection) :
    ∀ᵐ phases ∂affectedOriginalVectorChainMeasure hpath hacyclic selection d edgeClass,
      ∀ first second, phases first = phases second := by
  rw [affectedOriginalVectorChainMeasure_eq_diagonal]
  apply (ae_map_iff
    (measurable_pi_iff.mpr (fun _ => measurable_id)).aemeasurable
    (measurableSet_bondDiagonal hpath selection d edgeClass)).2
  exact Filter.Eventually.of_forall fun _ _ _ => rfl

/-- Genuine finite product of the original per-class residual chains.
The empty affected-class carrier is included without adding a root phase. -/
def affectedOriginalVectorChainProduct : Measure (OriginalAffectedBondPhases hpath selection d) := by
  classical
  exact Measure.pi (affectedOriginalVectorChainMeasure hpath hacyclic selection d)

/-- Each original class retains exactly one independently integrated
original phase-space root, with unit normalization in every class. -/
theorem affectedOriginalVectorChainProduct_eq_root_map :
    affectedOriginalVectorChainProduct hpath hacyclic selection d =
      (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d)).map
        (fun (roots : AffectedOriginalClass hpath selection → PhasePoint d)
          (edgeClass : AffectedOriginalClass hpath selection)
          (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) =>
          roots edgeClass) := by
  classical
  letI : ∀ edgeClass : AffectedOriginalClass hpath selection,
      SigmaFinite ((volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root)) :=
    fun edgeClass => (measurableEmbedding_affectedOriginalConstantPhases
      hpath hacyclic selection d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : AffectedOriginalClass hpath selection =>
        (volume : Measure (PhasePoint d)).map
          (fun root : PhasePoint d =>
            fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root)) := by
      unfold affectedOriginalVectorChainProduct
      congr 1
      funext edgeClass
      exact affectedOriginalVectorChainMeasure_eq_diagonal
        hpath hacyclic selection d edgeClass
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : AffectedOriginalClass hpath selection => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : AffectedOriginalClass hpath selection) (root : PhasePoint d)
        (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) => root)
      (fun _ => (measurable_pi_iff.mpr (fun _ => measurable_id)).aemeasurable)).symm

/-- All original affected classes lie on their respective bond diagonals
simultaneously almost everywhere under the ACTUAL product chain measure. -/
theorem ae_affectedOriginalVectorChainProduct_diagonal :
    ∀ᵐ phases ∂affectedOriginalVectorChainProduct hpath hacyclic selection d,
      ∀ edgeClass first second, phases edgeClass first = phases edgeClass second := by
  classical
  apply ae_all_iff.mpr
  intro edgeClass
  exact (Measure.quasiMeasurePreserving_eval
    (affectedOriginalVectorChainMeasure hpath hacyclic selection d) edgeClass).ae
      (ae_affectedOriginalVectorChain_diagonal hpath hacyclic selection d edgeClass)

/-- The source integration variables consist of unchanged native-volume
nonfixed phases and the independently constructed original chain product. -/
def originalVectorBlockMeasure : Measure (OriginalVectorPhaseBlocks hpath selection d) := by
  classical
  exact (volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)).prod
    (affectedOriginalVectorChainProduct hpath hacyclic selection d)

/-- Restore literal original all-edge phases with fixed inputs as
parameters. This is a VECTOR-ONLY measure, not the full contact operator. -/
def originalVectorOnlyMeasure (fixed : Definition73FixedPhaseConfiguration d M) :
    Measure (Definition73AllEdgePhaseConfiguration d M) :=
  (originalVectorBlockMeasure hpath hacyclic selection d).map
    (originalVectorAllEdgeReader hpath selection d fixed)

/-- The original simultaneous diagonal is a measurable subset of the
actual all-edge phase space. It concerns original bonds only. -/
theorem measurableSet_originalAffectedBondDiagonal :
    MeasurableSet {source : Definition73AllEdgePhaseConfiguration d M |
      OriginalAffectedBondDiagonal hpath selection d source} := by
  unfold OriginalAffectedBondDiagonal
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun first =>
    MeasurableSet.iInter fun second =>
      measurableSet_eq_fun (measurable_pi_apply first.val.val) (measurable_pi_apply second.val.val)

/-- Exact original coordinate readers turn the product-chain diagonal
into the diagonal condition needed by the actual cut phase-reader proof. -/
theorem ae_originalVectorBlock_diagonal (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      OriginalAffectedBondDiagonal hpath selection d
        (originalVectorAllEdgeReader hpath selection d fixed block) := by
  have simultaneous : ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      ∀ edgeClass first second, block.2 edgeClass first = block.2 edgeClass second :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_affectedOriginalVectorChainProduct_diagonal hpath hacyclic selection d)
  filter_upwards [simultaneous] with block same
  intro edgeClass first second
  rw [originalVectorAllEdgeReader_bond, originalVectorAllEdgeReader_bond]
  exact same edgeClass first second

/-- The former conditional diagonal premise is now a proved AE property
of an explicitly constructed measure on the SAME original all-edge carrier. -/
theorem ae_originalVectorOnly_diagonal (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ source ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      OriginalAffectedBondDiagonal hpath selection d source := by
  unfold originalVectorOnlyMeasure
  exact (ae_map_iff
    (measurable_originalVectorAllEdgeReader hpath selection d fixed).aemeasurable
    (measurableSet_originalAffectedBondDiagonal hpath selection d)).2
      (ae_originalVectorBlock_diagonal hpath hacyclic selection d fixed)

/-- Every ORIGINAL fixed parameter stays fixed almost everywhere under
the vector-only measure, not merely after the cut. -/
theorem ae_originalVectorOnly_fixed (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ source ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ edge : Definition73FixedEdge M, source edge.val = fixed edge := by
  have measurableFixed : MeasurableSet {source : Definition73AllEdgePhaseConfiguration d M |
      ∀ edge : Definition73FixedEdge M, source edge.val = fixed edge} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge =>
      measurableSet_eq_fun (measurable_pi_apply edge.val) measurable_const
  unfold originalVectorOnlyMeasure
  apply (ae_map_iff
    (measurable_originalVectorAllEdgeReader hpath selection d fixed).aemeasurable measurableFixed).2
  exact Filter.Eventually.of_forall fun block edge =>
    originalVectorAllEdgeReader_fixed hpath selection d fixed block edge

/-- Actual whole-cut port-phase equality almost everywhere under the
original product vector-chain measure: no diagonal assumption remains. -/
theorem generalCutPhaseReader_port_ae (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ source ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      ∀ port : M.Port, generalCutPhaseReader hpath hacyclic selection d source
        ((generalCutIncidence hpath hacyclic selection).portEdge port) =
          source (M.portEdge port) := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with source diagonal
  exact generalCutPhaseReader_port hpath hacyclic selection d source diagonal

/-- The entire original port-phase function is retained on one common
full-measure set, including all affected classes and all inherited ends. -/
theorem generalCutPhaseReader_port_function_ae (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ source ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed,
      (fun port : M.Port => generalCutPhaseReader hpath hacyclic selection d source
        ((generalCutIncidence hpath hacyclic selection).portEdge port)) =
      fun port : M.Port => source (M.portEdge port) := by
  filter_upwards [ae_originalVectorOnly_diagonal hpath hacyclic selection d fixed] with source diagonal
  exact generalCutPhaseReader_port_function hpath hacyclic selection d source diagonal

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalVectorMeasure
