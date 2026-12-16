module

public import Boltzmann.Molecule.Definition814OriginalBondPinnedDisintegration
public import Boltzmann.Molecule.Definition814OriginalVectorMeasure

/-!
# Simultaneous original vector-chain disintegration at the actual anchors

Every affected maximal original class uses its actual `affectedAnchorBond`,
including the incoming bond in the singleton-lowest case. Its conditional
fiber is the independently recursive two-sided pinned residual chain.
The finite product of these genuine fibers is measurably parameterized by
one original phase root per actual affected class. Its exact normalization
proves a root-volume disintegration of the existing original vector-chain
product, not merely agreement of diagonal supports.

The joint lower-integral identities retain the actual anchor readers, all
original bonds, untouched original stars (including inherited free and
empty ends), and the unchanged supplied original fixed phases. The same
arbitrary measurable joint test occurs on both sides. An empty affected
family has its ordinary empty product and no fictitious phase root.

This remains a VECTOR-ONLY identity. No null set is transferred to a new
singular measure, and no full contact/radial/cut operator, global endpoint
gluing, or lowest-C printed external-bottom prescription is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalAnchoredVectorDisintegration

open Classical MeasureTheory AffectedSegmentPorts GeneralCutAnchors
open OriginalVectorChart OriginalVectorMeasure OriginalBondPinnedDisintegration
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom) (d : ℕ)

/-- Exactly one phase root per actual affected original class. -/
abbrev OriginalAffectedAnchorRoots := AffectedOriginalClass hpath selection → PhasePoint d

include hacyclic in
/-- The source mixed-selection theorem supplies the true positive bond
length required by the independently constructed pinned chain. -/
theorem affectedAnchorChain_length (edgeClass : AffectedOriginalClass hpath selection) :
    (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length =
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 + 1 := by
  have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
  omega

/-- Actual anchor-pinned residual fiber on the SAME original bond subtype;
the normal and singleton-lowest anchor cases are supplied by source data. -/
def affectedAnchorPinnedFiber (edgeClass : AffectedOriginalClass hpath selection)
    (root : PhasePoint d) :
    Measure (OriginalBond (canonicalOriginalSegment hpath edgeClass.val) → PhasePoint d) :=
  pinnedOriginalBondCopyFiber (canonicalOriginalSegment hpath edgeClass.val) d
    ((bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1)
    (affectedAnchorChain_length hpath hacyclic selection edgeClass)
    (affectedAnchorBond hpath hacyclic selection edgeClass) root

/-- Exact fiber normalization follows from the genuine two-sided residual
recursions and their literal original-coordinate reader. -/
theorem affectedAnchorPinnedFiber_eq_dirac
    (edgeClass : AffectedOriginalClass hpath selection) (root : PhasePoint d) :
    affectedAnchorPinnedFiber hpath hacyclic selection d edgeClass root =
      Measure.dirac (fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => root) :=
  pinnedOriginalBondCopyFiber_eq_dirac _ _ _ _ _ _

/-- Each actual class fiber is measurably parameterized by its root. -/
theorem measurable_affectedAnchorPinnedFiber
    (edgeClass : AffectedOriginalClass hpath selection) :
    Measurable (affectedAnchorPinnedFiber hpath hacyclic selection d edgeClass) :=
  measurable_pinnedOriginalBondCopyFiber _ _ _ _ _

/-- The existing original high-to-low chain has the same actual-anchor
disintegration, without changing its original ordered bond carrier. -/
theorem affectedOriginalVectorChainMeasure_eq_anchor_bind
    (edgeClass : AffectedOriginalClass hpath selection) :
    affectedOriginalVectorChainMeasure hpath hacyclic selection d edgeClass =
      (volume : Measure (PhasePoint d)).bind
        (affectedAnchorPinnedFiber hpath hacyclic selection d edgeClass) := by
  exact originalChain_eq_bind_pinnedOriginalBondCopyFiber _ _ _ _ _

private theorem finitePiDirac {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (point : ∀ i, X i) :
    Measure.pi (fun i => Measure.dirac (point i)) = Measure.dirac point := by
  classical
  apply Measure.pi_eq
  intro sets _
  by_cases allMember : ∀ i, point i ∈ sets i
  · have member : point ∈ Set.pi Set.univ sets := fun i _ => allMember i
    rw [Measure.dirac_apply_of_mem member]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Measure.dirac_apply_of_mem (allMember i)
  · have notMember : point ∉ Set.pi Set.univ sets := by
      intro member
      exact allMember (fun i => member i (Set.mem_univ i))
    obtain ⟨i, absent⟩ := not_forall.mp allMember
    rw [Measure.dirac_apply, Set.indicator_of_notMem notMember]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply, Set.indicator_of_notMem absent]

/-- Independently constructed product of the actual class-pinned fibers.
There is no additional carrier of abstract or renamed segment labels. -/
def affectedAnchoredVectorFiber (roots : OriginalAffectedAnchorRoots hpath selection d) :
    Measure (OriginalAffectedBondPhases hpath selection d) := by
  classical
  exact Measure.pi (fun edgeClass =>
    affectedAnchorPinnedFiber hpath hacyclic selection d edgeClass (roots edgeClass))

/-- The finite product has its exact common-root-by-class Dirac value,
including the empty index family, by genuine product normalization. -/
theorem affectedAnchoredVectorFiber_eq_dirac
    (roots : OriginalAffectedAnchorRoots hpath selection d) :
    affectedAnchoredVectorFiber hpath hacyclic selection d roots =
      Measure.dirac (fun edgeClass _ => roots edgeClass) := by
  unfold affectedAnchoredVectorFiber
  have factors : (fun edgeClass =>
      affectedAnchorPinnedFiber hpath hacyclic selection d edgeClass (roots edgeClass)) =
      (fun edgeClass => Measure.dirac
        (fun _ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val) => roots edgeClass)) := by
    funext edgeClass
    exact affectedAnchorPinnedFiber_eq_dirac hpath hacyclic selection d edgeClass _
  rw [factors]
  exact finitePiDirac _

/-- Measurability is proved for the ACTUAL product fiber family, before
it is bound against ordinary original root volume. -/
theorem measurable_affectedAnchoredVectorFiber :
    Measurable (affectedAnchoredVectorFiber hpath hacyclic selection d) := by
  have identity : affectedAnchoredVectorFiber hpath hacyclic selection d =
      fun roots : OriginalAffectedAnchorRoots hpath selection d =>
        Measure.dirac (fun edgeClass _ => roots edgeClass) :=
    funext (affectedAnchoredVectorFiber_eq_dirac hpath hacyclic selection d)
  rw [identity]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass)

/-- Read the actual chosen ORIGINAL bond in every original class. -/
def actualOriginalAnchorRoots (phases : OriginalAffectedBondPhases hpath selection d) :
    OriginalAffectedAnchorRoots hpath selection d :=
  fun edgeClass => phases edgeClass (affectedAnchorBond hpath hacyclic selection edgeClass)

theorem measurable_actualOriginalAnchorRoots :
    Measurable (actualOriginalAnchorRoots hpath hacyclic selection d) :=
  measurable_pi_iff.mpr fun edgeClass =>
    (measurable_pi_apply (affectedAnchorBond hpath hacyclic selection edgeClass)).comp
      (measurable_pi_apply edgeClass)

/-- Reading actual anchors from constant class fibers returns the SAME
supplied root tuple, with no class permutation or renamed input. -/
theorem actualOriginalAnchorRoots_constant
    (roots : OriginalAffectedAnchorRoots hpath selection d) :
    actualOriginalAnchorRoots hpath hacyclic selection d (fun edgeClass _ => roots edgeClass) =
      roots := rfl

/-- Exact simultaneous measure disintegration of the EXISTING original
vector-chain product: one native phase-volume root per affected class. -/
theorem affectedOriginalVectorChainProduct_eq_anchor_bind :
    affectedOriginalVectorChainProduct hpath hacyclic selection d =
      (volume : Measure (OriginalAffectedAnchorRoots hpath selection d)).bind
        (affectedAnchoredVectorFiber hpath hacyclic selection d) := by
  rw [affectedOriginalVectorChainProduct_eq_root_map]
  have identity : affectedAnchoredVectorFiber hpath hacyclic selection d =
      fun roots : OriginalAffectedAnchorRoots hpath selection d =>
        Measure.dirac (fun edgeClass _ => roots edgeClass) :=
    funext (affectedAnchoredVectorFiber_eq_dirac hpath hacyclic selection d)
  rw [identity]
  exact (Measure.bind_dirac_eq_map _
    (measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass)).symm

/-- Actual original anchors have exactly the original product-volume law,
not an unspecified measure supported on the same diagonal. -/
theorem affectedOriginalVectorChainProduct_map_actualAnchors :
    (affectedOriginalVectorChainProduct hpath hacyclic selection d).map
      (actualOriginalAnchorRoots hpath hacyclic selection d) =
        (volume : Measure (OriginalAffectedAnchorRoots hpath selection d)) := by
  rw [affectedOriginalVectorChainProduct_eq_root_map,
    Measure.map_map (measurable_actualOriginalAnchorRoots hpath hacyclic selection d)
      (measurable_pi_iff.mpr fun edgeClass =>
        measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass)]
  exact Measure.map_id

/-- The SAME joint test keeps the true anchor tuple and all original bond
coordinates. No conditional expectation or fiber premise is assumed. -/
theorem lintegral_affectedOriginalVectorChainProduct_anchor_disintegration
    (Q : OriginalAffectedAnchorRoots hpath selection d →
      OriginalAffectedBondPhases hpath selection d → ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q)) :
    (∫⁻ phases, Q (actualOriginalAnchorRoots hpath hacyclic selection d phases) phases
      ∂affectedOriginalVectorChainProduct hpath hacyclic selection d) =
        ∫⁻ roots : OriginalAffectedAnchorRoots hpath selection d,
          ∫⁻ phases, Q roots phases
            ∂affectedAnchoredVectorFiber hpath hacyclic selection d roots := by
  have diagonalMeasurable : Measurable
      (fun (roots : OriginalAffectedAnchorRoots hpath selection d)
        (edgeClass : AffectedOriginalClass hpath selection)
        (_ : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) => roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass =>
      measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass
  have testMeasurable : Measurable (fun phases =>
      Q (actualOriginalAnchorRoots hpath hacyclic selection d phases) phases) :=
    hQ.comp (f := fun phases => (actualOriginalAnchorRoots hpath hacyclic selection d phases, phases))
      ((measurable_actualOriginalAnchorRoots hpath hacyclic selection d).prodMk measurable_id)
  rw [affectedOriginalVectorChainProduct_eq_root_map,
    lintegral_map testMeasurable diagonalMeasurable]
  apply lintegral_congr
  intro roots
  rw [affectedAnchoredVectorFiber_eq_dirac, lintegral_dirac]
  rw [actualOriginalAnchorRoots_constant]

/-- If no original class is affected, the original root volume is the
unit empty-product Dirac, rather than an added phase-space integration. -/
theorem affectedAnchorRootVolume_of_empty [IsEmpty (AffectedOriginalClass hpath selection)]
    (roots : OriginalAffectedAnchorRoots hpath selection d) :
    (volume : Measure (OriginalAffectedAnchorRoots hpath selection d)) = Measure.dirac roots :=
  Measure.volume_pi_eq_dirac roots

/-- The simultaneous disintegration retains untouched ORIGINAL star
variables under their original volume, with the SAME joint test. -/
theorem lintegral_originalVectorBlockMeasure_anchor_disintegration
    (Q : OriginalAffectedAnchorRoots hpath selection d →
      OriginalVectorPhaseBlocks hpath selection d → ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q)) :
    (∫⁻ block, Q (actualOriginalAnchorRoots hpath hacyclic selection d block.2) block
      ∂originalVectorBlockMeasure hpath hacyclic selection d) =
        ∫⁻ untouched : OriginalUntouchedStar hpath selection → PhasePoint d,
          ∫⁻ roots : OriginalAffectedAnchorRoots hpath selection d,
            ∫⁻ phases, Q roots (untouched, phases)
              ∂affectedAnchoredVectorFiber hpath hacyclic selection d roots := by
  letI : SigmaFinite (affectedOriginalVectorChainProduct hpath hacyclic selection d) := by
    unfold affectedOriginalVectorChainProduct
    infer_instance
  have testMeasurable : Measurable (fun block : OriginalVectorPhaseBlocks hpath selection d =>
      Q (actualOriginalAnchorRoots hpath hacyclic selection d block.2) block) :=
    hQ.comp (f := fun block : OriginalVectorPhaseBlocks hpath selection d =>
      (actualOriginalAnchorRoots hpath hacyclic selection d block.2, block))
      (((measurable_actualOriginalAnchorRoots hpath hacyclic selection d).comp
        measurable_snd).prodMk measurable_id)
  rw [originalVectorBlockMeasure]
  rw [lintegral_prod _ testMeasurable.aemeasurable]
  apply lintegral_congr
  intro untouched
  exact lintegral_affectedOriginalVectorChainProduct_anchor_disintegration
    hpath hacyclic selection d (fun roots phases => Q roots (untouched, phases))
    (hQ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

/-- Read each canonical anchor at its literal raw ORIGINAL edge identity. -/
def originalAllEdgeAnchorRoots (source : Definition73AllEdgePhaseConfiguration d M) :
    OriginalAffectedAnchorRoots hpath selection d :=
  fun edgeClass => source (affectedAnchorBond hpath hacyclic selection edgeClass).val.val

theorem measurable_originalAllEdgeAnchorRoots :
    Measurable (originalAllEdgeAnchorRoots hpath hacyclic selection d) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The exact original edge chart has exactly these actual anchor readers. -/
theorem originalAllEdgeAnchorRoots_reader
    (fixed : Definition73FixedPhaseConfiguration d M)
    (block : OriginalVectorPhaseBlocks hpath selection d) :
    originalAllEdgeAnchorRoots hpath hacyclic selection d
      (originalVectorAllEdgeReader hpath selection d fixed block) =
        actualOriginalAnchorRoots hpath hacyclic selection d block.2 := by
  funext edgeClass
  exact originalVectorAllEdgeReader_bond hpath selection d fixed block edgeClass _

/-- Source-facing vector-only disintegration with original fixed inputs
unchanged and all untouched original star coordinates retained. The joint
test is evaluated on the SAME original all-edge reader on both sides. -/
theorem lintegral_originalVectorOnlyMeasure_anchor_disintegration
    (fixed : Definition73FixedPhaseConfiguration d M)
    (Q : OriginalAffectedAnchorRoots hpath selection d →
      Definition73AllEdgePhaseConfiguration d M → ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q)) :
    (∫⁻ source, Q (originalAllEdgeAnchorRoots hpath hacyclic selection d source) source
      ∂originalVectorOnlyMeasure hpath hacyclic selection d fixed) =
        ∫⁻ untouched : OriginalUntouchedStar hpath selection → PhasePoint d,
          ∫⁻ roots : OriginalAffectedAnchorRoots hpath selection d,
            ∫⁻ phases, Q roots
              (originalVectorAllEdgeReader hpath selection d fixed (untouched, phases))
              ∂affectedAnchoredVectorFiber hpath hacyclic selection d roots := by
  have testMeasurable : Measurable (fun source =>
      Q (originalAllEdgeAnchorRoots hpath hacyclic selection d source) source) :=
    hQ.comp (f := fun source => (originalAllEdgeAnchorRoots hpath hacyclic selection d source, source))
      ((measurable_originalAllEdgeAnchorRoots hpath hacyclic selection d).prodMk measurable_id)
  rw [originalVectorOnlyMeasure,
    lintegral_map testMeasurable
      (measurable_originalVectorAllEdgeReader hpath selection d fixed)]
  simp_rw [originalAllEdgeAnchorRoots_reader]
  exact lintegral_originalVectorBlockMeasure_anchor_disintegration hpath hacyclic selection d
    (fun roots block => Q roots (originalVectorAllEdgeReader hpath selection d fixed block))
    (hQ.comp (measurable_fst.prodMk
      ((measurable_originalVectorAllEdgeReader hpath selection d fixed).comp measurable_snd)))

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalAnchoredVectorDisintegration
