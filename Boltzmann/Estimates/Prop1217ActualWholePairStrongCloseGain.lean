module

public import Boltzmann.Estimates.Prop1217ActualPairRestrictionMarkedBridge
public import Boltzmann.Estimates.Prop1217ActualWholePairSpectators
public import Boltzmann.Estimates.Prop1217ActualEmptyBoxMass
public import Boltzmann.Estimates.RegularMarkedFortyFourStrongCloseDispatch
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual whole {44}, empty spectators, and the SAME signed Q

The actual canonical pair and its exact restored-end marking are produced
from the original physical geometry. Every pair section of the SAME signed
observable is estimated by the existing regular-marked-{44} strong-close
dispatch, applied to its absolute value. The canonical native source is
restored by the established schedule/presentation choice-independence law.

Every other complete component is a literal original empty edge. Its own
original phase box and its full inverse epsilon normalization produce a
finite product-box majorant. This majorant produces joint integrability;
signed Fubini and the exact original component chart are used only after
that step. No section L1, norm-integral bound, joint L1 or successful gain
bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualWholePairStrongCloseGain

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open ActualNativeFreeSpine ActualPairEmptySameQ ActualEmptyBoxMass
open ActualPairRestrictionMarkedBridge ComponentRestrictionConstruction
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The unchanged full coefficient supplied by the original pair backend. -/
def pairGainCoefficient (d : ℕ) (epsilon L : ℝ) (tau : PositiveLayerWidth)
    (Cstar upsilon B : ℝ) : ℝ :=
  (2 * B * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
    (euclideanBallVolumeConstant d).toReal ^ 5) *
    L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon

/-- All literal original empty boxes keep their own centers and epsilon mass. -/
def spectatorBoxMass (data : MoleculeData) (d : ℕ) (epsilon L Cstar : ℝ)
    (centers : data.incidence.Edge → Position d) (bond : data.incidence.Edge) : ℝ≥0∞ :=
  ∏ c : {c : data.incidence.MoleculeComponent //
      c ≠ data.incidence.moleculeComponentOfEdge bond},
    ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      (volume : Measure (Position d))
        (Metric.closedBall (centers (Quotient.out c.1)) (L ^ Cstar)) *
      (volume : Measure (Velocity d))
        (Metric.closedBall (0 : Velocity d) (L ^ Cstar))

private theorem sigmaFinite_normalizedActualSource
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    SigmaFinite (normalizedActualSource data wf d epsilon) := by
  letI : SigmaFinite (actualSource data wf d epsilon) :=
    (canonicalSchedule wf).sigmaFinite_definition73ScheduledRegularJointMeasure
      wf.linePathWellFormed (canonicalFamily wf) epsilon
  change SigmaFinite (ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d data.incidence epsilon) • actualSource data wf d epsilon)
  rw [← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

private theorem exists_anchored_family
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F)
    (lastOwner : data.incidence.portAtom last = G) :
    ∃ presentations : data.incidence.Definition73AtomBranchPresentationFamily,
      (if data.incidence.portSide first = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0) = data.incidence.portEdge first ∧
      (if data.incidence.portSide last = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1) = data.incidence.portEdge last := by
  obtain ⟨firstPresentation, firstAnchor⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    data.incidence wf.linePathWellFormed wf.atomsHaveTwoBottomPorts
    F first (data.incidence.portSide first) firstOwner rfl 0
  obtain ⟨lastPresentation, lastAnchor⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    data.incidence wf.linePathWellFormed wf.atomsHaveTwoBottomPorts
    G last (data.incidence.portSide last) lastOwner rfl 1
  let presentations : data.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update (canonicalFamily wf) F firstPresentation) G lastPresentation
  have atFirst : presentations F = firstPresentation := by
    dsimp only [presentations]
    rw [Function.update_of_ne different, Function.update_self]
  have atLast : presentations G = lastPresentation := by
    exact Function.update_self G lastPresentation
      (Function.update (canonicalFamily wf) F firstPresentation)
  refine ⟨presentations, ?_, ?_⟩
  · rw [atFirst]
    by_cases onBottom : data.incidence.portSide first = .bottom
    · rw [ite_eq_left onBottom] at firstAnchor ⊢
      exact congrArg data.incidence.portEdge firstAnchor
    · rw [ite_eq_right onBottom] at firstAnchor ⊢
      exact congrArg data.incidence.portEdge firstAnchor
  · rw [atLast]
    by_cases onBottom : data.incidence.portSide last = .bottom
    · rw [ite_eq_left onBottom] at lastAnchor ⊢
      exact congrArg data.incidence.portEdge lastAnchor
    · rw [ite_eq_right onBottom] at lastAnchor ⊢
      exact congrArg data.incidence.portEdge lastAnchor

private theorem oriented_pair_integrable_norm_bound
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F)
    (lastOwner : data.incidence.portAtom last = G)
    (firstFree : data.incidence.edgeForm (data.incidence.portEdge first) = .nonemptyEnd .free)
    (lastFree : data.incidence.edgeForm (data.incidence.portEdge last) = .nonemptyEnd .free)
    (markedRegular : (data.incidence.withFixedEndMarks
      {data.incidence.portEdge first, data.incidence.portEdge last}).IsRegular)
    (markedShape : (data.incidence.withFixedEndMarks
      {data.incidence.portEdge first, data.incidence.portEdge last}).PieceIsThirtyThreeA
        Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (direction : data.incidence.ParentVia bond F G)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (centers : data.incidence.Edge → Position d)
    (Cstar upsilon B : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (close : ∀ state, Q state ≠ 0 →
      ‖(state.1 (data.incidence.portEdge last)).1 - (state.1 (data.incidence.portEdge first)).1‖ ≤
        epsilon ^ (1 - upsilon) ∧
      ‖(state.1 (data.incidence.portEdge last)).2 - (state.1 (data.incidence.portEdge first)).2‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (normalizedActualSource data wf d epsilon) ∧
      (∫ state, ‖Q state‖ ∂normalizedActualSource data wf d epsilon) ≤
        pairGainCoefficient d epsilon L tau Cstar upsilon B := by
  have exhaustive (atom : data.incidence.Atom) : atom = F ∨ atom = G := by
    have member : atom ∈ ({F, G} : Finset data.incidence.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  obtain ⟨presentations, firstAnchor, lastAnchor⟩ :=
    exists_anchored_family data wf F G different first last firstOwner lastOwner
  obtain ⟨parentSlot, firstBond, _⟩ :=
    data.incidence.existsUnique_definition73ParentBottomSlot_of_parentVia
      wf.linePathWellFormed presentations direction
  obtain ⟨childSlot, lastBond, _⟩ :=
    data.incidence.existsUnique_definition73ChildTopSlot_of_parentVia
      wf.linePathWellFormed presentations direction
  have firstSlotFree : data.incidence.edgeForm
      (if data.incidence.portSide first = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0) = .nonemptyEnd .free := by
    rw [firstAnchor]
    exact firstFree
  have lastSlotFree : data.incidence.edgeForm
      (if data.incidence.portSide last = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1) = .nonemptyEnd .free := by
    rw [lastAnchor]
    exact lastFree
  have markedSlotRegular : (data.incidence.withFixedEndMarks
      {(if data.incidence.portSide first = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if data.incidence.portSide last = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).IsRegular := by
    rw [firstAnchor, lastAnchor]
    exact markedRegular
  have markedSlotShape : (data.incidence.withFixedEndMarks
      {(if data.incidence.portSide first = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if data.incidence.portSide last = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).PieceIsThirtyThreeA Finset.univ Finset.univ := by
    rw [firstAnchor, lastAnchor]
    exact markedShape
  have normBound (state) : |‖Q state‖| ≤ B := by
    simpa only [Real.norm_eq_abs, abs_abs] using bound state
  have normSupport (state) (nonzero : ‖Q state‖ ≠ 0) :=
    support state (norm_ne_zero_iff.mp nonzero)
  have normClose (state) (nonzero : ‖Q state‖ ≠ 0) :
      let firstEdge := if data.incidence.portSide first = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0
      let lastEdge := if data.incidence.portSide last = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1
      ‖(state.1 lastEdge).1 - (state.1 firstEdge).1‖ ≤ epsilon ^ (1 - upsilon) ∧
        ‖(state.1 lastEdge).2 - (state.1 firstEdge).2‖ ≤ epsilon ^ (1 - upsilon) := by
    dsimp only
    rw [firstAnchor, lastAnchor]
    exact close state (norm_ne_zero_iff.mp nonzero)
  have result := RegularMarkedFortyFourStrongCloseDispatch.integrable_and_abs_original_jointIntegral_le_upsilon
    hd data wf shape F G different exhaustive seven presentations
    (data.incidence.portSide first) (data.incidence.portSide last) parentSlot childSlot
    bond bondForm uniqueBond firstBond lastBond firstSlotFree lastSlotFree markedSlotRegular markedSlotShape
    (canonicalSchedule wf) he heOne hL tau centers Cstar upsilon B hupsilon
    (fun state => ‖Q state‖) hQ.norm normBound normSupport normClose
  have sourceChoice : (canonicalSchedule wf).definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon = actualSource data wf d epsilon :=
    (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon
  rw [sourceChoice] at result
  have rawIntegrable : Integrable Q (actualSource data wf d epsilon) :=
    (integrable_norm_iff hQ.aestronglyMeasurable).mp result.1
  have factorPositive : 0 < definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    zpow_pos he _
  refine ⟨rawIntegrable.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  change (∫ state, ‖Q state‖ ∂(ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d data.incidence epsilon) • actualSource data wf d epsilon)) ≤ _
  rw [integral_smul_measure, ENNReal.toReal_ofReal factorPositive.le, smul_eq_mul]
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ state, ‖Q state‖ ∂actualSource data wf d epsilon :=
    mul_nonneg factorPositive.le (integral_nonneg (fun _ => norm_nonneg _))
  simpa only [pairGainCoefficient, abs_of_nonneg nonnegative] using result.2

private theorem pair_integrable_norm_bound
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : data.incidence.edgeForm (data.incidence.portEdge first) = .nonemptyEnd .free)
    (lastFree : data.incidence.edgeForm (data.incidence.portEdge last) = .nonemptyEnd .free)
    (markedRegular : (data.incidence.withFixedEndMarks
      {data.incidence.portEdge first, data.incidence.portEdge last}).IsRegular)
    (markedShape : (data.incidence.withFixedEndMarks
      {data.incidence.portEdge first, data.incidence.portEdge last}).PieceIsThirtyThreeA Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge = .bond → edge = bond)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (centers : data.incidence.Edge → Position d)
    (Cstar upsilon B : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (close : ∀ state, Q state ≠ 0 →
      ‖(state.1 (data.incidence.portEdge last)).1 - (state.1 (data.incidence.portEdge first)).1‖ ≤
        epsilon ^ (1 - upsilon) ∧
      ‖(state.1 (data.incidence.portEdge last)).2 - (state.1 (data.incidence.portEdge first)).2‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (normalizedActualSource data wf d epsilon) ∧
      (∫ state, ‖Q state‖ ∂normalizedActualSource data wf d epsilon) ≤
        pairGainCoefficient d epsilon L tau Cstar upsilon B := by
  have exhaustive (atom : data.incidence.Atom) : atom = F ∨ atom = G := by
    have member : atom ∈ ({F, G} : Finset data.incidence.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  let certified : data.incidence.BondEdge := ⟨bond, bondForm⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have endpointDifferent := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have direction : data.incidence.ParentVia bond F G ∨ data.incidence.ParentVia bond G F := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact False.elim (endpointDifferent (parent.trans child.symm))
      · exact Or.inl (by simpa only [parent, child] using endpoints)
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact Or.inr (by simpa only [parent, child] using endpoints)
      · exact False.elim (endpointDifferent (parent.trans child.symm))
  rcases direction with forward | backward
  · exact oriented_pair_integrable_norm_bound hd data wf shape F G different wholePair seven
      first last firstOwner lastOwner firstFree lastFree markedRegular markedShape bond bondForm uniqueBond
      forward he heOne hL tau centers Cstar upsilon B hupsilon Q hQ bound support close
  · have reversedPair : ({G, F} : Finset data.incidence.Atom) = Finset.univ := by
      rw [Finset.pair_comm]
      exact wholePair
    have reversedRegular : (data.incidence.withFixedEndMarks
        {data.incidence.portEdge last, data.incidence.portEdge first}).IsRegular := by
      rw [Finset.pair_comm]
      exact markedRegular
    have reversedShape : (data.incidence.withFixedEndMarks
        {data.incidence.portEdge last, data.incidence.portEdge first}).PieceIsThirtyThreeA
          Finset.univ Finset.univ := by
      rw [Finset.pair_comm]
      exact markedShape
    have reversedClose (state) (nonzero : Q state ≠ 0) :
        ‖(state.1 (data.incidence.portEdge first)).1 - (state.1 (data.incidence.portEdge last)).1‖ ≤
          epsilon ^ (1 - upsilon) ∧
        ‖(state.1 (data.incidence.portEdge first)).2 - (state.1 (data.incidence.portEdge last)).2‖ ≤
          epsilon ^ (1 - upsilon) := by
      rw [norm_sub_rev (state.1 (data.incidence.portEdge first)).1
          (state.1 (data.incidence.portEdge last)).1,
        norm_sub_rev (state.1 (data.incidence.portEdge first)).2
          (state.1 (data.incidence.portEdge last)).2]
      exact close state nonzero
    exact oriented_pair_integrable_norm_bound hd data wf shape G F different.symm reversedPair seven
      last first lastOwner firstOwner lastFree firstFree reversedRegular reversedShape bond bondForm uniqueBond
      backward he heOne hL tau centers Cstar upsilon B hupsilon Q hQ bound support reversedClose

section ActualChart

variable (data : MoleculeData) (wf : data.WellFormed)
  (pairComponent : data.incidence.MoleculeComponent) (d : ℕ)

private abbrev componentState (c : data.incidence.MoleculeComponent) :=
  Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf {c}).incidence

private abbrev spectators := {c : data.incidence.MoleculeComponent // c ≠ pairComponent}

private abbrev spectatorStates := ∀ c : spectators data pairComponent, componentState data wf d c.1

private def pairRestChart :
    (∀ c : data.incidence.MoleculeComponent, componentState data wf d c) ≃ᵐ
      spectatorStates data wf pairComponent d × componentState data wf d pairComponent := by
  letI : Unique {c : data.incidence.MoleculeComponent // c = pairComponent} :=
    { default := ⟨pairComponent, rfl⟩
      uniq := fun c => Subtype.ext c.2 }
  exact ((MeasurableEquiv.piEquivPiSubtypeProd (componentState data wf d)
      (fun c => c = pairComponent)).trans
    ((MeasurableEquiv.piUnique (fun c : {c : data.incidence.MoleculeComponent //
        c = pairComponent} => componentState data wf d c.1)).prodCongr
      (MeasurableEquiv.refl (spectatorStates data wf pairComponent d)))).trans
    (MeasurableEquiv.prodComm)

private theorem pairRestChart_symm_pair
    (state : spectatorStates data wf pairComponent d × componentState data wf d pairComponent) :
    (pairRestChart data wf pairComponent d).symm state pairComponent = state.2 := by
  have read := congrArg Prod.snd ((pairRestChart data wf pairComponent d).apply_symm_apply state)
  exact read

private theorem pairRestChart_symm_spectator
    (state : spectatorStates data wf pairComponent d × componentState data wf d pairComponent)
    (c : spectators data pairComponent) :
    (pairRestChart data wf pairComponent d).symm state c.1 = state.1 c := by
  have read := congrArg (fun output => output.1 c)
    ((pairRestChart data wf pairComponent d).apply_symm_apply state)
  exact read

private theorem measurePreserving_pairRestChart
    (epsilon : ℝ) :
    MeasurePreserving (pairRestChart data wf pairComponent d)
      (Measure.pi (normalizedComponentSource data wf d epsilon))
      ((Measure.pi (fun c : spectators data pairComponent =>
          normalizedComponentSource data wf d epsilon c.1)).prod
        (normalizedComponentSource data wf d epsilon pairComponent)) := by
  letI : ∀ c : data.incidence.MoleculeComponent,
      SigmaFinite (normalizedComponentSource data wf d epsilon c) := fun c =>
    sigmaFinite_normalizedActualSource (componentRestrictionData data wf {c})
      (canonicalRestrictionWellFormed wf {c}) d epsilon
  letI : Unique {c : data.incidence.MoleculeComponent // c = pairComponent} :=
    { default := ⟨pairComponent, rfl⟩
      uniq := fun c => Subtype.ext c.2 }
  have first := measurePreserving_piEquivPiSubtypeProd
    (normalizedComponentSource data wf d epsilon) (fun c => c = pairComponent)
  have second := (measurePreserving_piUnique
    (fun c : {c : data.incidence.MoleculeComponent // c = pairComponent} =>
      normalizedComponentSource data wf d epsilon c.1)).prod
    (MeasurePreserving.id (Measure.pi
      (fun c : spectators data pairComponent => normalizedComponentSource data wf d epsilon c.1)))
  have third := Measure.measurePreserving_swap
    (μ := normalizedComponentSource data wf d epsilon pairComponent)
    (ν := Measure.pi
      (fun c : spectators data pairComponent => normalizedComponentSource data wf d epsilon c.1))
  have first' : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (componentState data wf d)
        (fun c => c = pairComponent))
      (Measure.pi (normalizedComponentSource data wf d epsilon))
      ((Measure.pi (fun c : {c : data.incidence.MoleculeComponent // c = pairComponent} =>
        normalizedComponentSource data wf d epsilon c.1)).prod
        (Measure.pi (fun c : spectators data pairComponent =>
          normalizedComponentSource data wf d epsilon c.1))) := by
    convert first using 1
    congr 2 <;> exact Subsingleton.elim _ _
  exact third.comp (second.comp first')

private theorem componentStateChart_inverse_read
    (states : ∀ c : data.incidence.MoleculeComponent, componentState data wf d c)
    (c : data.incidence.MoleculeComponent) :
    (canonicalComponentRestrictionRealization wf {c}).pullbackAllEdgeRealAssociatedState
      ((componentStateChart data wf d).symm states) = states c :=
  (componentStateChart_apply data wf d ((componentStateChart data wf d).symm states) c).symm.trans
    (congrFun ((componentStateChart data wf d).apply_symm_apply states) c)

end ActualChart

private theorem decoder_portEdge
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components) (p : target.incidence.Port) :
    (r.edgeEquiv.symm (target.incidence.portEdge p)).1 =
      source.incidence.portEdge (r.portEquiv.symm p).1 := by
  have same : (r.portEquiv.symm p).edge = r.edgeEquiv.symm (target.incidence.portEdge p) := by
    apply r.edgeEquiv.injective
    rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val same).symm

/-- Original physical support produces raw-source L1 and the SAME signed-Q
gain, with every actual empty spectator's normalized original box mass. -/
theorem q1217_actual_whole_pair_integrable_and_abs_jointIntegral_le
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (firstRegular : (data.incidence.pairPiece F G).RegularAfterFixing first)
    (lastRegular : (data.incidence.pairPiece F G).RegularAfterFixing last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (centers : data.incidence.Edge → Position d)
    (Cstar upsilon B : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (close : ∀ state, Q state ≠ 0 →
      ‖(state.1 (data.incidence.portEdge last)).1 - (state.1 (data.incidence.portEdge first)).1‖ ≤
        epsilon ^ (1 - upsilon) ∧
      ‖(state.1 (data.incidence.portEdge last)).2 - (state.1 (data.incidence.portEdge first)).2‖ ≤
        epsilon ^ (1 - upsilon)) :
    Integrable Q (actualSource data wf d epsilon) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂actualSource data wf d epsilon| ≤
        pairGainCoefficient d epsilon L tau Cstar upsilon B *
          (spectatorBoxMass data d epsilon L Cstar centers bond).toReal := by
  let component := data.incidence.moleculeComponentOfEdge bond
  let pair := componentRestrictionData data wf {component}
  let pairWF := canonicalRestrictionWellFormed wf {component}
  let r := canonicalComponentRestrictionRealization wf {component}
  obtain ⟨nativeF, nativeG, nativeFirst, nativeLast, nativeBond,
      _firstAtomDecoder, _lastAtomDecoder, firstPortDecoder, lastPortDecoder, _bondDecoder,
      nativeDifferent, nativePair, nativeFirstOwner, nativeLastOwner,
      nativeFirstFree, nativeLastFree, nativeShape, seven,
      markedRegular, markedShape, nativeBondForm, nativeUnique⟩ :=
    q1217_actual_pair_restriction_marked_bridge data wf shape F G different wholePair
      first last firstOwner lastOwner firstFree lastFree firstRegular lastRegular after bond bondForm
  have full : data.IsFull := ActualFortyFourFixedCarriers.full_of_whole_shape data.incidence
    wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape
  let X := componentState data wf d
  let E := spectators data component
  let Z := spectatorStates data wf component d
  let mu (c : data.incidence.MoleculeComponent) := normalizedComponentSource data wf d epsilon c
  let outerMeasure := Measure.pi (fun c : E => mu c.1)
  let pairMeasure := mu component
  let split := pairRestChart data wf component d
  let chart := (componentStateChart data wf d).trans split
  let test : Z × X component → ℝ := fun state => Q (chart.symm state)
  have hTest : Measurable test := hQ.comp chart.symm.measurable
  letI : ∀ c : data.incidence.MoleculeComponent, SigmaFinite (mu c) := fun c =>
    sigmaFinite_normalizedActualSource (componentRestrictionData data wf {c})
      (canonicalRestrictionWellFormed wf {c}) d epsilon
  letI : ∀ c : E, SigmaFinite (mu c.1) := fun c => inferInstance
  letI : SigmaFinite pairMeasure := inferInstance
  letI : SigmaFinite outerMeasure := inferInstance
  have preserving : MeasurePreserving chart (normalizedActualSource data wf d epsilon)
      (outerMeasure.prod pairMeasure) :=
    (measurePreserving_pairRestChart data wf component d epsilon).comp
      (measurePreserving_componentStateChart data wf full d epsilon he)
  have pairRead (state : Z × X component) :
      r.pullbackAllEdgeRealAssociatedState (chart.symm state) = state.2 :=
    (componentStateChart_inverse_read data wf d (split.symm state) component).trans
      (pairRestChart_symm_pair data wf component d state)
  have spectatorRead (state : Z × X component) (c : E) :
      (canonicalComponentRestrictionRealization wf {c.1}).pullbackAllEdgeRealAssociatedState
        (chart.symm state) = state.1 c :=
    (componentStateChart_inverse_read data wf d (split.symm state) c.1).trans
      (pairRestChart_symm_spectator data wf component d state c)
  have firstEdgeDecoder : (r.edgeEquiv.symm (pair.incidence.portEdge nativeFirst)).1 =
      data.incidence.portEdge first :=
    (decoder_portEdge r nativeFirst).trans (congrArg data.incidence.portEdge firstPortDecoder)
  have lastEdgeDecoder : (r.edgeEquiv.symm (pair.incidence.portEdge nativeLast)).1 =
      data.incidence.portEdge last :=
    (decoder_portEdge r nativeLast).trans (congrArg data.incidence.portEdge lastPortDecoder)
  let pairCenters : pair.incidence.Edge → Position d := fun edge => centers (r.edgeEquiv.symm edge).1
  let K := pairGainCoefficient d epsilon L tau Cstar upsilon B
  have sectionEstimate (z : Z) :
      Integrable (fun state : X component => test (z, state)) pairMeasure ∧
        (∫ state : X component, ‖test (z, state)‖ ∂pairMeasure) ≤ K := by
    have hSection : Measurable (fun state : X component => test (z, state)) :=
      hTest.comp (measurable_prodMk_left (x := z))
    have sectionBound (state : X component) : |test (z, state)| ≤ B :=
      bound (chart.symm (z, state))
    have phaseRead (state : X component) (edge : pair.incidence.Edge) :
        (state.1 edge) = (chart.symm (z, state)).1 (r.edgeEquiv.symm edge).1 := by
      have read := congrArg (fun localState => localState.1 edge) (pairRead (z, state))
      exact read.symm
    have sectionSupport (state : X component) (nonzero : test (z, state) ≠ 0) :
        (∀ edge : pair.incidence.Edge,
          ‖(state.1 edge).1 - pairCenters edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain pair.layers tau := by
      have physical := support (chart.symm (z, state)) nonzero
      constructor
      · intro edge
        rw [phaseRead state edge]
        exact physical.1 (r.edgeEquiv.symm edge).1
      · have domain := r.pullbackRealAtomTimes_mem_realAssociatedTimeDomain
          tau (chart.symm (z, state)).2 physical.2
        have clocks := congrArg Prod.snd (pairRead (z, state))
        exact clocks ▸ domain
    have sectionClose (state : X component) (nonzero : test (z, state) ≠ 0) :
        ‖(state.1 (pair.incidence.portEdge nativeLast)).1 -
          (state.1 (pair.incidence.portEdge nativeFirst)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
        ‖(state.1 (pair.incidence.portEdge nativeLast)).2 -
          (state.1 (pair.incidence.portEdge nativeFirst)).2‖ ≤ epsilon ^ (1 - upsilon) := by
      rw [phaseRead state (pair.incidence.portEdge nativeLast),
        phaseRead state (pair.incidence.portEdge nativeFirst), firstEdgeDecoder, lastEdgeDecoder]
      exact close (chart.symm (z, state)) nonzero
    exact pair_integrable_norm_bound hd pair pairWF nativeShape nativeF nativeG nativeDifferent
      nativePair seven nativeFirst nativeLast nativeFirstOwner nativeLastOwner
      nativeFirstFree nativeLastFree markedRegular markedShape nativeBond nativeBondForm nativeUnique
      he heOne hL tau pairCenters Cstar upsilon B hupsilon
      (fun state : X component => test (z, state)) hSection sectionBound sectionSupport sectionClose
  choose _originalEdge emptyEdge _originalOwner _originalEmpty _emptyDecoder emptyOnly emptyForm _zero _emptyFull
    using (fun c : E => q1217_actual_whole_pair_spectators_empty data wf shape bond bondForm c.1 c.2)
  have representativeDecoder (c : E) :
      ((canonicalComponentRestrictionRealization wf {c.1}).edgeEquiv.symm (emptyEdge c)).1 =
        Quotient.out c.1 := by
    let restriction := canonicalComponentRestrictionRealization wf {c.1}
    let original : ComponentRestrictionEdge data {c.1} := ⟨Quotient.out c.1, by
      rw [data.mem_edgesInMoleculeComponents_iff]
      change data.incidence.moleculeComponentOfEdge (Quotient.out c.1) ∈ {c.1}
      exact Finset.mem_singleton.mpr (Quotient.out_eq c.1)⟩
    have same := emptyOnly c (restriction.edgeEquiv original)
    have read := congrArg (fun edge => (restriction.edgeEquiv.symm edge).1) same
    exact read.symm.trans (congrArg Subtype.val (restriction.edgeEquiv.symm_apply_apply original))
  let boxes (c : E) : Set (X c.1) := phaseBoxStateSet (componentRestrictionData data wf {c.1}) d
    (emptyEdge c) (centers (Quotient.out c.1)) (L ^ Cstar) (L ^ Cstar)
  let outerBox : Set Z := Set.pi Set.univ boxes
  have boxesMeasurable (c : E) : MeasurableSet (boxes c) :=
    measurableSet_phaseBoxStateSet (componentRestrictionData data wf {c.1}) d
      (emptyEdge c) (centers (Quotient.out c.1)) (L ^ Cstar) (L ^ Cstar)
  have outerBoxMeasurable : MeasurableSet outerBox := MeasurableSet.univ_pi boxesMeasurable
  have boxMass (c : E) : mu c.1 (boxes c) =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        (volume : Measure (Position d)) (Metric.closedBall (centers (Quotient.out c.1)) (L ^ Cstar)) *
        (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) (L ^ Cstar)) :=
    normalized_actualSource_phase_box_mass (componentRestrictionData data wf {c.1})
      (canonicalRestrictionWellFormed wf {c.1}) (emptyEdge c) (emptyOnly c) (emptyForm c)
      d epsilon (centers (Quotient.out c.1)) (L ^ Cstar) (L ^ Cstar)
  have boxFinite (c : E) : mu c.1 (boxes c) ≠ ∞ :=
    normalized_actualSource_phase_box_mass_ne_top (componentRestrictionData data wf {c.1})
      (canonicalRestrictionWellFormed wf {c.1}) (emptyEdge c) (emptyOnly c) (emptyForm c)
      d epsilon (centers (Quotient.out c.1)) (L ^ Cstar) (L ^ Cstar)
  have outerMass : outerMeasure outerBox = spectatorBoxMass data d epsilon L Cstar centers bond := by
    change Measure.pi (fun c : E => mu c.1) (Set.pi Set.univ boxes) = _
    rw [Measure.pi_pi]
    unfold spectatorBoxMass
    apply Finset.prod_congr rfl
    intro c _
    exact boxMass c
  have outerFinite : outerMeasure outerBox ≠ ∞ := by
    change Measure.pi (fun c : E => mu c.1) (Set.pi Set.univ boxes) ≠ ∞
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun c _ => boxFinite c)
  have sectionZero (z : Z) (outside : z ∉ outerBox) (state : X component) : test (z, state) = 0 := by
    by_contra nonzero
    have physical := (support (chart.symm (z, state)) nonzero).1
    apply outside
    apply Set.mem_pi.mpr
    intro c _
    have read := congrArg (fun localState => localState.1 (emptyEdge c))
      (spectatorRead (z, state) c)
    have phaseRead : (z c).1 (emptyEdge c) =
        (chart.symm (z, state)).1 (Quotient.out c.1) := by
      have sourceRead : (chart.symm (z, state)).1
          ((canonicalComponentRestrictionRealization wf {c.1}).edgeEquiv.symm (emptyEdge c)).1 =
            (z c).1 (emptyEdge c) := read
      rw [representativeDecoder c] at sourceRead
      exact sourceRead.symm
    change (z c).1 (emptyEdge c) ∈
      Metric.closedBall (centers (Quotient.out c.1)) (L ^ Cstar) ×ˢ
        Metric.closedBall (0 : Velocity d) (L ^ Cstar)
    rw [phaseRead]
    exact ⟨Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm] using (physical (Quotient.out c.1)).1),
      Metric.mem_closedBall.mpr (by
        simpa only [dist_eq_norm, sub_zero] using (physical (Quotient.out c.1)).2)⟩
  let majorant : Z → ℝ := outerBox.indicator (fun _ => K)
  have majorantIntegrable : Integrable majorant outerMeasure :=
    (integrableOn_const (C := K) outerFinite).integrable_indicator outerBoxMeasurable
  let outerNorm : Z → ℝ := fun z => ∫ state : X component, ‖test (z, state)‖ ∂pairMeasure
  have outerNormMeasurable : StronglyMeasurable outerNorm :=
    hTest.stronglyMeasurable.norm.integral_prod_right'
  have outerNormNonnegative (z : Z) : 0 ≤ outerNorm z :=
    integral_nonneg (fun _ => norm_nonneg _)
  have outerNormBound (z : Z) : outerNorm z ≤ majorant z := by
    by_cases inside : z ∈ outerBox
    · change outerNorm z ≤ outerBox.indicator (fun _ => K) z
      rw [Set.indicator_of_mem inside]
      exact (sectionEstimate z).2
    · have zero : outerNorm z = 0 := by
        change (∫ state : X component, ‖test (z, state)‖ ∂pairMeasure) = 0
        simp only [sectionZero z inside, norm_zero]
        exact MeasureTheory.integral_zero _ _
      change outerNorm z ≤ outerBox.indicator (fun _ => K) z
      simp only [zero, Set.indicator_of_notMem inside, le_refl]
  have outerNormIntegrable : Integrable outerNorm outerMeasure :=
    majorantIntegrable.mono' outerNormMeasurable.aestronglyMeasurable
      (ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (outerNormNonnegative z)]
        exact outerNormBound z))
  have jointIntegrable : Integrable test (outerMeasure.prod pairMeasure) :=
    (integrable_prod_iff hTest.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun z => (sectionEstimate z).1), outerNormIntegrable⟩
  have normalizedIntegrable : Integrable Q (normalizedActualSource data wf d epsilon) := by
    have pullback := (preserving.integrable_comp_emb chart.measurableEmbedding
      (g := test)).mpr jointIntegrable
    simpa only [test, Function.comp_def, MeasurableEquiv.symm_apply_apply] using pullback
  have sameSignedIntegral : (∫ state, Q state ∂normalizedActualSource data wf d epsilon) =
      ∫ state, test state ∂outerMeasure.prod pairMeasure := by
    have transported := preserving.integral_comp' test
    simpa only [test, MeasurableEquiv.symm_apply_apply] using transported
  have signedFubini : (∫ state, test state ∂outerMeasure.prod pairMeasure) =
      ∫ z, ∫ state : X component, test (z, state) ∂pairMeasure ∂outerMeasure :=
    integral_prod test jointIntegrable
  have signedBound : |∫ state, test state ∂outerMeasure.prod pairMeasure| ≤
      K * (spectatorBoxMass data d epsilon L Cstar centers bond).toReal := by
    rw [signedFubini]
    calc
      _ ≤ ∫ z, majorant z ∂outerMeasure := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le majorantIntegrable
        exact ae_of_all _ (fun z => (norm_integral_le_integral_norm
          (fun state : X component => test (z, state))).trans (outerNormBound z))
      _ = K * (spectatorBoxMass data d epsilon L Cstar centers bond).toReal := by
        change (∫ z, outerBox.indicator (fun _ => K) z ∂outerMeasure) = _
        rw [integral_indicator_const K outerBoxMeasurable, Measure.real_def, outerMass, smul_eq_mul, mul_comm]
  have normalizedBound : |∫ state, Q state ∂normalizedActualSource data wf d epsilon| ≤
      pairGainCoefficient d epsilon L tau Cstar upsilon B *
        (spectatorBoxMass data d epsilon L Cstar centers bond).toReal := by
    rw [sameSignedIntegral]
    exact signedBound
  have factorPositive : 0 < definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    zpow_pos he _
  have factorNonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr factorPositive)
  refine ⟨(integrable_smul_measure factorNonzero ENNReal.ofReal_ne_top).mp normalizedIntegrable, ?_⟩
  change |∫ state, Q state ∂(ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) • actualSource data wf d epsilon)| ≤ _
    at normalizedBound
  rw [integral_smul_measure, ENNReal.toReal_ofReal factorPositive.le, smul_eq_mul] at normalizedBound
  exact normalizedBound

end

end Boltzmann.Estimates.ActualWholePairStrongCloseGain
