module

public import Boltzmann.HardSphere.Definition514FullAssociatedCoordinates
public import Boltzmann.HardSphere.Definition514AssociatedBottomCoordinates
public import Boltzmann.HardSphere.Definition514ComponentRawIncidenceReaders

/-!
# Literal bottom-density products over all actual Definition-5.14 parts

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Definition 5.14,
and Definition 7.3 with equation (7.8) and Proposition 7.5, printed pages
26, 49 and 64--67. The original exact-F bounds supply positive lowest
layers for the original molecule and every actual component restriction.
The bottom-end initial layer and its actual start time are read through
the literal inverse restriction map, including for empty particle lines.

The complete bottom-end family equivalence then partitions every original
absolute one-particle factor exactly once under the SAME full associated
coordinate chart. Source fullness is explicit and component fullness is
derived. All real atom clocks and every empty end or empty component remain
in the carriers; these bottom factors impose no clock condition.

The printed MINUS spatial shift and the proof-compatible PLUS spatial shift
are treated in separate theorems and are never identified. This packet
does not factor the initial-link contribution, insert a strict-domain
indicator, identify a physical prescription indicator, or prove the full
equation-(7.8) input or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

attribute [local instance 100] Fintype.ofFinite

/-- The exact original single-layer bounds and the actual restriction's
bounds reader give positive lowest layers without an additional premise. -/
theorem definition514AssociatedLowestLayersPositive :
    1 ≤ M.1.data.layers.bounds.ellLo ∧
      ∀ part : Option (Definition514SingleRoot M Hprev),
        1 ≤ (definition514ComponentPart M Hprev part).data.layers.bounds.ellLo := by
  have original : 1 ≤ M.1.data.layers.bounds.ellLo := by
    rw [M.2.1.2.1.1]
    exact M.2.1.1
  refine ⟨original, ?_⟩
  intro part
  rw [← (definition514ActualComponentRestriction M Hprev part).bounds_eq]
  exact original

/-- The initial layer of each actual local bottom end is the initial
layer of its literal original bottom end, including empty ends. -/
theorem definition514ComponentBottomEndSource_startLayer
    (part : Option (Definition514SingleRoot M Hprev))
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    (M.1.data.layers.startLayerOfBottomEnd
      (definition514ComponentBottomEndSource M Hprev part endEdge)).1 =
      ((definition514ComponentPart M Hprev part).data.layers.startLayerOfBottomEnd
        endEdge).1 := by
  unfold LayerData.startLayerOfBottomEnd
  rw [definition514ComponentBottomEndSource_edge]
  change (M.1.data.layers.startLayer
    (M.1.data.incidence.lineOfEdge
      (definition514ComponentEdgeFamilyEquiv M Hprev ⟨part, endEdge.1⟩))).1 = _
  rw [definition514ComponentEdgeFamilyEquiv_lineOfEdge,
    definition514ComponentLinesEquiv_startLayer]

/-- The exact `(ell_1 - 1) * tau` bottom start time is inherited from the
original molecule; both positivity witnesses are derived from exact-F. -/
theorem definition514ComponentBottomEndSource_startTime
    (tau : PositiveLayerWidth)
    (part : Option (Definition514SingleRoot M Hprev))
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    definition73BottomEndStartTime
        (definition514AssociatedLowestLayersPositive M Hprev).1 tau
        (definition514ComponentBottomEndSource M Hprev part endEdge) =
      definition73BottomEndStartTime
        ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau endEdge := by
  unfold definition73BottomEndStartTime
  rw [definition514ComponentBottomEndSource_startLayer]

private theorem fullAssociated_bottomPhase
    (hfull : M.1.data.IsFull) {d : ℕ}
    (input : Definition73RealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)).1
        endEdge.1 =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
        (definition514ComponentBottomEndSource M Hprev part endEdge).1 := by
  have bottom := definition514AssociatedStateMeasurableEquiv_bottom M Hprev d
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input) part
  rw [← definition514FullAssociatedMeasurableEquiv_allEdge M Hprev hfull d input part]
    at bottom
  exact congrFun bottom endEdge

private theorem fullAssociated_bottomDensityProduct
    (hfull : M.1.data.IsFull) {d : ℕ} (tau : PositiveLayerWidth)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence)
    (density : ℝ≥0 → PhasePoint d → ℝ) :
    (∏ endEdge : M.1.data.incidence.BottomEnd,
      density (definition73BottomEndStartTime
        (definition514AssociatedLowestLayersPositive M Hprev).1 tau endEdge)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
          endEdge.1)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd,
          density (definition73BottomEndStartTime
            ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau endEdge)
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              (definition514ComponentPart_isFull M Hprev hfull part)
              (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)).1
              endEdge.1) := by
  let factor : M.1.data.incidence.BottomEnd → ℝ := fun endEdge =>
    density (definition73BottomEndStartTime
      (definition514AssociatedLowestLayersPositive M Hprev).1 tau endEdge)
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
        endEdge.1)
  have partition := (definition514ComponentBottomEndFamilyEquiv M Hprev).prod_comp factor
  rw [Fintype.prod_sigma] at partition
  calc
    _ = ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd,
          factor (definition514ComponentBottomEndFamilyEquiv M Hprev ⟨part, endEdge⟩) :=
      partition.symm
    _ = _ := by
      apply Fintype.prod_congr
      intro part
      apply Fintype.prod_congr
      intro endEdge
      dsimp only [factor]
      rw [definition514ComponentBottomEndFamilyEquiv_apply,
        definition514ComponentBottomEndSource_startTime,
        ← fullAssociated_bottomPhase M Hprev hfull input part endEdge]

/-- The ALL-bottom `|f^A|` product with the literal printed MINUS shift
splits over the actual full components under the original full chart.
No link factor or strict-domain indicator is included in this identity. -/
theorem definition514FullAssociatedBottomDensity_minus_prod
    (hfull : M.1.data.IsFull) {d : ℕ} (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
    (∏ endEdge : M.1.data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime
        (definition514AssociatedLowestLayersPositive M Hprev).1 tau endEdge)
        (associatedInputQMLiteralEquation78Phase
          (definition514AssociatedLowestLayersPositive M Hprev).1 tau
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
          endEdge)|) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd,
          |fA (definition73BottomEndStartTime
            ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau endEdge)
            (associatedInputQMLiteralEquation78Phase
              ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau
              (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (definition514ComponentPart_isFull M Hprev hfull part)
                (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)).1
              endEdge)| := by
  exact fullAssociated_bottomDensityProduct M Hprev hfull tau input
    (fun time phase => |fA time (phase.1 - (time : ℝ) • phase.2, phase.2)|)

/-- Separately, the ALL-bottom magnitude product with the proof-compatible
PLUS shift splits under the SAME chart. This does not equate the two signs. -/
theorem definition514FullAssociatedBottomDensity_plus_prod
    (hfull : M.1.data.IsFull) {d : ℕ} (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
    (∏ endEdge : M.1.data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime
        (definition514AssociatedLowestLayersPositive M Hprev).1 tau endEdge)
        (associatedInputQMProofCompatiblePlusPhase
          (definition514AssociatedLowestLayersPositive M Hprev).1 tau
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
          endEdge)|) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd,
          |fA (definition73BottomEndStartTime
            ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau endEdge)
            (associatedInputQMProofCompatiblePlusPhase
              ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau
              (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (definition514ComponentPart_isFull M Hprev hfull part)
                (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)).1
              endEdge)| := by
  exact fullAssociated_bottomDensityProduct M Hprev hfull tau input
    (fun time phase => |fA time (phase.1 + (time : ℝ) • phase.2, phase.2)|)

end

end Boltzmann.HardSphere
