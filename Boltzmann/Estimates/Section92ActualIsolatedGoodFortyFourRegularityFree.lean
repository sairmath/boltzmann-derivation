module

public import Boltzmann.Estimates.Prop1217ActualWholePairStrongCloseGain
public import Boltzmann.Estimates.Prop1217ActualPairRestrictionBridgeRegularityFree
public import Boltzmann.Estimates.RegularityFreeFortyFourStrongCloseDispatch
public import Boltzmann.Estimates.Section92ActualIsolatedGoodEventMass

/-!
# The good `{44}` event mass for every weak-good `{44}` (no regularity)

Locked arXiv:2408.07818v3: Definition 9.4(3d) (printed p. 83), Proposition
9.3(3), (9.24)--(9.25) (printed pp. 78--79/83), Definition 8.2 (printed p. 68)
and the per-molecule bound (9.78) (printed p. 89).

`Section92ActualIsolatedGoodEventMass.isolated_good_fortyFour_kernel_event_mass_le`
needs the regularity after fixing of both selected free ends
(`RegularAfterFixing`), which is NOT a clause of Definition 9.4(3d): at an
O-atom a selected free end may be serial with the bond. This module removes
both regularity premises; the conclusion has exactly the same shape:
`ofReal(epsilon factor) * kappa(goodFortyFourEvent) <= ofReal(epsilon^upsilon * |log epsilon|^K)`
with the same `K = goodFortyFourLogExponent` and the same threshold
`goodFortyFourThreshold`, both fixed before `epsilon`.

* `pair_integrable_norm_bound`: on the literal native pair (seven edges, one
  bond), the SAME `|Q|` gains `epsilon^upsilon` with the full coefficient
  `pairGainCoefficient`, through the regularity-free dispatcher
  `RegularityFreeFortyFourStrongCloseDispatch` and the local reading
  `localThirtyThreeA_of_isThirtyThreeAAfterFixing` of the raw afterfix
  condition, for either orientation of the bond.
* `whole_pair_integrable_and_abs_jointIntegral_le`: the original whole `{44}`
  with its empty spectator components, through the regularity-free bridge
  `ActualPairRestrictionBridgeRegularityFree` (exactly the Fubini/spectator
  argument of `ActualWholePairStrongCloseGain`).
* `isolated_good_fortyFour_kernel_event_mass_le_spectators` and
  `isolated_good_fortyFour_kernel_event_mass_le`: the event masses.

## Nonclaims

The structural shape premises (the whole `{44}` pair, its two free ports, the
raw `{33A}` afterfix reading, the bond, a single component) are hypotheses on
the piece, as in `Section92ActualIsolatedGoodEventMass`; they are not derived
from `IsGoodFortyFour` here. No whole (9.78) rate or Proposition 9.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualIsolatedGoodFortyFourRegularityFree

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open ActualNativeFreeSpine ActualPairEmptySameQ ActualEmptyBoxMass
open ComponentRestrictionConstruction
open RawIncidence.Definition73AtomBranchPresentation
open Section92ActualIsolatedGoodEventMass ActualWholePairStrongCloseGain
open MixedFixedRootComposition (isolatedKernel)
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-! ## The literal native pair -/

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

/-- Presentations anchored at the two selected PORTS: slot 0 at `F` on the
side of `first`, slot 1 at `G` on the side of `last`. -/
private theorem exists_anchored_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F)
    (lastOwner : data.incidence.portAtom last = G) :
    ∃ presentations : data.incidence.Definition73AtomBranchPresentationFamily,
      (if data.incidence.portSide first = .bottom then (presentations F).bottomPortAtSlot 0
        else (presentations F).topPortAtSlot 0) = first ∧
      (if data.incidence.portSide last = .bottom then (presentations G).bottomPortAtSlot 1
        else (presentations G).topPortAtSlot 1) = last := by
  obtain ⟨firstPresentation, firstAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      data.incidence wf.linePathWellFormed wf.atomsHaveTwoBottomPorts
      F first (data.incidence.portSide first) firstOwner rfl 0
  obtain ⟨lastPresentation, lastAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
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
    exact firstAnchor
  · rw [atLast]
    exact lastAnchor

private theorem slotEdge_of_slotPort {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side) (slot : Fin 2)
    (port : M.Port)
    (anchor : (if side = .bottom then presentation.bottomPortAtSlot slot
      else presentation.topPortAtSlot slot) = port) :
    (if side = .bottom then presentation.bottomEdgeAtSlot slot
      else presentation.topEdgeAtSlot slot) = M.portEdge port := by
  by_cases onBottom : side = .bottom
  · rw [ite_eq_left onBottom] at anchor ⊢
    exact congrArg M.portEdge anchor
  · rw [ite_eq_right onBottom] at anchor ⊢
    exact congrArg M.portEdge anchor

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
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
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
  obtain ⟨presentations, firstPortAnchor, lastPortAnchor⟩ :=
    exists_anchored_ports data wf F G different first last firstOwner lastOwner
  have firstAnchor := slotEdge_of_slotPort (presentations F) (data.incidence.portSide first) 0
    first firstPortAnchor
  have lastAnchor := slotEdge_of_slotPort (presentations G) (data.incidence.portSide last) 1
    last lastPortAnchor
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
  have local33A :=
    RegularityFreeFortyFourStrongCloseDispatch.localThirtyThreeA_of_isThirtyThreeAAfterFixing
      F G presentations (data.incidence.portSide first) (data.incidence.portSide last)
      parentSlot childSlot bond firstBond lastBond first last firstPortAnchor lastPortAnchor after
  have normBound (state) : |‖Q state‖| ≤ B := by
    simpa only [Real.norm_eq_abs, abs_abs] using bound state
  have normSupport (state) (nonzero : ‖Q state‖ ≠ 0) :=
    support state (norm_ne_zero_iff.mp nonzero)
  have normClose (state) (nonzero : ‖Q state‖ ≠ 0) :
      let firstEdge := if data.incidence.portSide first = .bottom then
          (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0
      let lastEdge := if data.incidence.portSide last = .bottom then
          (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1
      ‖(state.1 lastEdge).1 - (state.1 firstEdge).1‖ ≤ epsilon ^ (1 - upsilon) ∧
        ‖(state.1 lastEdge).2 - (state.1 firstEdge).2‖ ≤ epsilon ^ (1 - upsilon) := by
    dsimp only
    rw [firstAnchor, lastAnchor]
    exact close state (norm_ne_zero_iff.mp nonzero)
  have result :=
    RegularityFreeFortyFourStrongCloseDispatch.integrable_and_abs_original_jointIntegral_le_upsilon
      hd data wf shape F G different exhaustive seven presentations
      (data.incidence.portSide first) (data.incidence.portSide last) parentSlot childSlot
      bond bondForm uniqueBond firstBond lastBond firstSlotFree lastSlotFree local33A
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
    (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
      actualSource data wf d epsilon)) ≤ _
  rw [integral_smul_measure, ENNReal.toReal_ofReal factorPositive.le, smul_eq_mul]
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ state, ‖Q state‖ ∂actualSource data wf d epsilon :=
    mul_nonneg factorPositive.le (integral_nonneg (fun _ => norm_nonneg _))
  simpa only [pairGainCoefficient, abs_of_nonneg nonnegative] using result.2

/-- **The native pair gain, without regularity.** On a two-atom whole `{44}`
with seven edges and a unique bond, the raw afterfix reading of either
orientation gives the SAME strong-close gain of `|Q|` as the regular case. -/
theorem pair_integrable_norm_bound
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : data.incidence.edgeForm (data.incidence.portEdge first) = .nonemptyEnd .free)
    (lastFree : data.incidence.edgeForm (data.incidence.portEdge last) = .nonemptyEnd .free)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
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
      first last firstOwner lastOwner firstFree lastFree after bond bondForm uniqueBond
      forward he heOne hL tau centers Cstar upsilon B hupsilon Q hQ bound support close
  · have reversedPair : ({G, F} : Finset data.incidence.Atom) = Finset.univ := by
      rw [Finset.pair_comm]
      exact wholePair
    have reversedClose (state) (nonzero : Q state ≠ 0) :
        ‖(state.1 (data.incidence.portEdge first)).1 -
            (state.1 (data.incidence.portEdge last)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
        ‖(state.1 (data.incidence.portEdge first)).2 -
            (state.1 (data.incidence.portEdge last)).2‖ ≤ epsilon ^ (1 - upsilon) := by
      rw [norm_sub_rev (state.1 (data.incidence.portEdge first)).1
          (state.1 (data.incidence.portEdge last)).1,
        norm_sub_rev (state.1 (data.incidence.portEdge first)).2
          (state.1 (data.incidence.portEdge last)).2]
      exact close state nonzero
    exact oriented_pair_integrable_norm_bound hd data wf shape G F different.symm reversedPair
      seven last first lastOwner firstOwner lastFree firstFree after.symm bond bondForm
      uniqueBond backward he heOne hL tau centers Cstar upsilon B hupsilon Q hQ bound support
      reversedClose

/-! ## The whole `{44}` with its empty spectators (copies of the private chart
of `ActualWholePairStrongCloseGain`) -/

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

/-- **The whole `{44}` gain without regularity.** Original physical support
produces raw-source L1 and the SAME signed-Q gain, with every actual empty
spectator's normalized original box mass, for a weak-good `{44}` read through
its raw afterfix condition of either orientation. -/
theorem whole_pair_integrable_and_abs_jointIntegral_le
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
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
      nativeAfter, nativeBondForm, nativeUnique⟩ :=
    ActualPairRestrictionBridgeRegularityFree.actual_pair_restriction_bridge_regularityFree
      data wf shape F G different wholePair first last firstOwner lastOwner firstFree lastFree
      after bond bondForm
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
  let pairCenters : pair.incidence.Edge → Position d :=
    fun edge => centers (r.edgeEquiv.symm edge).1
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
          ‖(state.1 edge).1 - pairCenters edge‖ ≤ L ^ Cstar ∧
            ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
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
      nativeFirstFree nativeLastFree nativeAfter nativeBond nativeBondForm nativeUnique
      he heOne hL tau pairCenters Cstar upsilon B hupsilon
      (fun state : X component => test (z, state)) hSection sectionBound sectionSupport
      sectionClose
  choose _originalEdge emptyEdge _originalOwner _originalEmpty _emptyDecoder emptyOnly emptyForm
    _zero _emptyFull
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
  have sectionZero (z : Z) (outside : z ∉ outerBox) (state : X component) :
      test (z, state) = 0 := by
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
        rw [integral_indicator_const K outerBoxMeasurable, Measure.real_def, outerMass,
          smul_eq_mul, mul_comm]
  have normalizedBound : |∫ state, Q state ∂normalizedActualSource data wf d epsilon| ≤
      pairGainCoefficient d epsilon L tau Cstar upsilon B *
        (spectatorBoxMass data d epsilon L Cstar centers bond).toReal := by
    rw [sameSignedIntegral]
    exact signedBound
  have factorPositive : 0 < definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    zpow_pos he _
  have factorNonzero :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr factorPositive)
  refine ⟨(integrable_smul_measure factorNonzero ENNReal.ofReal_ne_top).mp normalizedIntegrable, ?_⟩
  change |∫ state, Q state ∂(ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        actualSource data wf d epsilon)| ≤ _
    at normalizedBound
  rw [integral_smul_measure, ENNReal.toReal_ofReal factorPositive.le, smul_eq_mul]
    at normalizedBound
  exact normalizedBound

/-! ## The good `{44}` event masses -/

private theorem abs_indicator_one_le {α : Type*} (S : Set α) (x : α) :
    |S.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases member : x ∈ S
  · simp [Set.indicator_of_mem member]
  · simp [Set.indicator_of_notMem member]

private theorem mem_of_indicator_one_ne_zero {α : Type*} {S : Set α} {x : α}
    (nonzero : S.indicator (1 : α → ℝ) x ≠ 0) : x ∈ S := by
  by_contra absent
  exact nonzero (Set.indicator_of_notMem absent 1)

variable {d : ℕ}

/-- **Good `{44}` without regularity (Definition 9.4(3d), Proposition 9.3(3)).**
For a whole `{44}` piece with its two free ends `first` at `F` and `last` at
`G`, becoming `{33A}` after fixing (either orientation), the normalized kernel
mass of the good-`{44}` event is at most `epsilon^upsilon * |log epsilon|^K`
times the normalized box mass of the piece's empty spectator components. No
regularity after fixing is assumed. -/
theorem isolated_good_fortyFour_kernel_event_mass_le_spectators (hd : 2 ≤ d)
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(goodFortyFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary
          (goodFortyFourEvent data.layers tau epsilon Cx Cv centers
            (data.incidence.portEdge first) (data.incidence.portEdge last)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        (spectatorBoxMass data d epsilon |Real.log epsilon| (max Cx Cv) centers bond).toReal *
        |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) := by
  set L := |Real.log epsilon| with hLdef
  have logarithm : Real.log epsilon ≤ -(goodFortyFourThreshold d tau) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have thresholdLeLog : goodFortyFourThreshold d tau ≤ L :=
    (by linarith : goodFortyFourThreshold d tau ≤ -Real.log epsilon).trans (neg_le_abs _)
  have oneLeL : (1 : ℝ) ≤ L := (le_max_left _ _).trans thresholdLeLog
  have positiveL : 0 < L := zero_lt_one.trans_le oneLeL
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left _ _))))
  set S := goodFortyFourEvent data.layers tau epsilon Cx Cv centers
    (data.incidence.portEdge first) (data.incidence.portEdge last) with hSdef
  have hS : MeasurableSet S := measurableSet_goodFortyFourEvent data.layers tau epsilon Cx Cv
    centers (data.incidence.portEdge first) (data.incidence.portEdge last)
  let Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ := S.indicator 1
  have hQ : Measurable Q := measurable_const.indicator hS
  have support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ max Cx Cv ∧
          ‖(state.1 edge).2‖ ≤ L ^ max Cx Cv) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    intro state nonzero
    obtain ⟨⟨times, boxes⟩, _⟩ := mem_of_indicator_one_ne_zero nonzero
    refine ⟨fun edge => ⟨(boxes edge).1.trans ?_, (boxes edge).2.trans ?_⟩, times⟩
    · exact Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_left _ _)
    · exact Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_right _ _)
  have near : ∀ state, Q state ≠ 0 →
      ‖(state.1 (data.incidence.portEdge first)).1 -
          (state.1 (data.incidence.portEdge last)).1‖ ≤
          epsilon ^ (1 - RawIncidence.upsilon d) ∧
        ‖(state.1 (data.incidence.portEdge first)).2 -
            (state.1 (data.incidence.portEdge last)).2‖ ≤
          epsilon ^ (1 - RawIncidence.upsilon d) := by
    intro state nonzero
    obtain ⟨_, nearX, nearV⟩ := mem_of_indicator_one_ne_zero nonzero
    rw [dist_eq_norm, nearThreshold_eq] at nearX nearV
    exact ⟨nearX, nearV⟩
  have range := upsilon_range (d := d) (by omega)
  have result : Integrable Q (actualSource data wf d epsilon) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂actualSource data wf d epsilon| ≤
        pairGainCoefficient d epsilon L tau (max Cx Cv) (RawIncidence.upsilon d) 1 *
          (spectatorBoxMass data d epsilon L (max Cx Cv) centers bond).toReal :=
    whole_pair_integrable_and_abs_jointIntegral_le hd data wf shape F G different wholePair
      first last firstOwner lastOwner firstFree lastFree after bond bondForm he heOne positiveL
      tau centers (max Cx Cv) (RawIncidence.upsilon d) 1 range Q hQ (abs_indicator_one_le S)
      support (by
        intro state nonzero
        obtain ⟨nearX, nearV⟩ := near state nonzero
        exact ⟨(norm_sub_rev _ _).le.trans nearX, (norm_sub_rev _ _).le.trans nearV⟩)
  rw [isolatedKernel, ProbabilityTheory.Kernel.const_apply]
  refine (ofReal_mul_measure_le_of_indicator_integral hS (zpow_nonneg he.le _) result.1
    result.2).trans (ENNReal.ofReal_le_ofReal ?_)
  set spectator := (spectatorBoxMass data d epsilon L (max Cx Cv) centers bond).toReal
    with hspectator
  have coefficientLe : 2 * 1 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 5 ≤ L := by
    rw [mul_one]
    exact (le_max_right _ _).trans thresholdLeLog
  have restNonnegative : 0 ≤ L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) *
      epsilon ^ RawIncidence.upsilon d * spectator :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg positiveL.le _) (Real.rpow_nonneg he.le _))
      ENNReal.toReal_nonneg
  calc pairGainCoefficient d epsilon L tau (max Cx Cv) (RawIncidence.upsilon d) 1 * spectator
      = (2 * 1 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
          (L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) * epsilon ^ RawIncidence.upsilon d * spectator) := by
        unfold pairGainCoefficient
        ring
    _ ≤ L * (L ^ ((3 * (d : ℝ) + 1) * max Cx Cv) * epsilon ^ RawIncidence.upsilon d *
          spectator) := mul_le_mul_of_nonneg_right coefficientLe restNonnegative
    _ = epsilon ^ RawIncidence.upsilon d * spectator * L ^ goodFortyFourLogExponent d Cx Cv := by
        unfold goodFortyFourLogExponent
        rw [Real.rpow_add_one positiveL.ne']
        ring

/-- **Good `{44}` on a single-component piece, without regularity:** the
normalized kernel mass of the good-`{44}` event is at most
`epsilon^upsilon * |log epsilon|^K`, with coefficient one. Same conclusion as
`Section92ActualIsolatedGoodEventMass.isolated_good_fortyFour_kernel_event_mass_le`,
without its two `RegularAfterFixing` premises. -/
theorem isolated_good_fortyFour_kernel_event_mass_le (hd : 2 ≤ d)
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset data.incidence.Atom) = Finset.univ)
    (first last : data.incidence.Port)
    (firstOwner : data.incidence.portAtom first = F) (lastOwner : data.incidence.portAtom last = G)
    (firstFree : (data.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (data.incidence.pairPiece F G).IsFreePort last)
    (after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (single : ∀ c : data.incidence.MoleculeComponent,
      c = data.incidence.moleculeComponentOfEdge bond)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(goodFortyFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : data.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        isolatedKernel data wf d epsilon boundary
          (goodFortyFourEvent data.layers tau epsilon Cx Cv centers
            (data.incidence.portEdge first) (data.incidence.portEdge last)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) := by
  have general := isolated_good_fortyFour_kernel_event_mass_le_spectators hd data wf shape F G
    different wholePair first last firstOwner lastOwner firstFree lastFree after bond bondForm
    tau he hsmall Cx Cv centers boundary
  rw [spectatorBoxMass_eq_one_of_single data d epsilon |Real.log epsilon| (max Cx Cv) centers bond
    single, ENNReal.toReal_one, mul_one] at general
  exact general

end

end Boltzmann.Estimates.Section92ActualIsolatedGoodFortyFourRegularityFree
