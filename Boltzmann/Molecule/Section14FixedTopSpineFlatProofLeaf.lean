module

public import Boltzmann.Molecule.Section14FixedTopSpineFlat
public import Boltzmann.Molecule.SoleComponentRetainedSource
public import Boltzmann.Molecule.SoleComponentBottomSource
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor
public import Boltzmann.Molecule.RetainedBottomTerminalAngular
public import Boltzmann.Molecule.Section14SingleAtomLeafFactoryGeometry
public import Boltzmann.Molecule.Definition73ScheduledContactSupport

/-!
# Flattening a sided spine, II: the single-component leaf identity (node B4f)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7) and Proposition 8.18
(printed pp. 72--74), for the one-atom leaves of the sided spines of Section
14.3 Point 5 (printed pp. 176--177).

A leaf `L` without empty edges and with at most one atom has at most one
complete component, and a supplied component is the whole incidence through the
existing literal sole-component isomorphism (`SmallSoleComponentIso`). The
ordered integral of the leaf tree runs over that single terminal, at its
inherited fixed tuple `fixedRestriction`, with the component's own ε-factor.

* `leaf_flat`: the leaf's ordered integral is `ofReal ε(L) * ∫ Q d(K fixed)` for
  any leaf law `K` that transports to the component's terminal law and reads back
  its fixed tuple (the glued final state is then the raw state itself).
* Transports to the sole component at EVERY fixed tuple: the native top law
  (`fixedSideKernel_top_map_sole`, positive epsilon), the native bottom law
  (`fixedSideKernel_bottom_map_sole`), the pinned O law (`pinnedOKernel_map_sole`:
  `pinnedBottom` is presentation-free and commutes with the isomorphism) and the
  O-site law (`oSiteLeafKernel_map_sole`).
* Readbacks: `fixedEndsAreBottom_of_no_fixedTop`, and `pinnedOKernel_ae_readback`
  (a single O atom whose fixed top ends sit over non-fixed serial bottom ends:
  bottom ends by the raw bottom readback, top ends by O transparency), hence
  `oSiteLeafKernel_ae_readback`.
* `kindLeaf_flat`, `singleLeaf_flat`, `zeroLeaf_flat`: the leaf identity for every
  peel kind, and the atom-free leaf (no terminal, ε-factor one, Dirac top law).

No step law and no estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineFlatProof

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration
open ActualTerminalExecutionOrder NonfullFixedCoordinateTransfer
open ComponentRestrictionConstruction SmallSoleComponentIso ActualComponentProfileDensity
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration ActualNativeFreeSpine
open ActualEmptyCutCollapse
open scoped ENNReal

noncomputable section

section Leaf

variable (L : MoleculeData) (lwf : L.WellFormed) (small : L.incidence.atomCount ≤ 1)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
  (component : L.incidence.MoleculeComponent) (d : ℕ)


include small noEmpty in
/-- The terminal execution order of a small leaf with a component is that sole component. -/
theorem terminalExecutionOrder_leaf_single :
    terminalExecutionOrder (CutTree.leaf L lwf) = [component] := by
  letI := subsingleton_components_of_small_noEmpty L lwf small noEmpty
  have length : (terminalExecutionOrder (CutTree.leaf L lwf)).length = 1 := by
    rw [length_terminalExecutionOrder]
    exact Fintype.card_eq_one_iff.mpr
      ⟨component, fun other => Subsingleton.elim (α := L.incidence.MoleculeComponent) other component⟩
  obtain ⟨single, equal⟩ := List.length_eq_one_iff.mp length
  rw [equal, Subsingleton.elim (α := L.incidence.MoleculeComponent) single component]
  rfl

/-- The component's star/time coordinates of a raw state are its literal component
restriction, read through the sole-component incidence isomorphism. -/
theorem associatedRestriction_eq_iso
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    associatedRestriction L lwf d
        (definition73RestrictStarPhase d L.incidence state.1, state.2) component =
      (definition73RestrictStarPhase d (componentRestrictionData L lwf {component}).incidence
          ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d state).1,
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d state).2) := by
  have glue := pullback_glue L lwf d (definition73RestrictFixedPhase d L.incidence state.1)
    (definition73RestrictStarPhase d L.incidence state.1, state.2) component
  have restore : (definition73GlueFixedPhase d L.incidence
        (definition73RestrictFixedPhase d L.incidence state.1)
        (definition73RestrictStarPhase d L.incidence state.1), state.2) = state :=
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := L.incidence)).symm_apply_apply state
  rw [restore, ← soleComponentIso_rawState L lwf small noEmpty component state] at glue
  rw [glue]
  have inverse := (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := (componentRestrictionData L lwf {component}).incidence)).apply_symm_apply
    (associatedRestriction L lwf d
        (definition73RestrictStarPhase d L.incidence state.1, state.2) component,
      fixedRestriction L lwf d (definition73RestrictFixedPhase d L.incidence state.1) component)
  rw [nonfullFixedCoordinateMeasurableEquiv_apply] at inverse
  exact (congrArg Prod.fst inverse).symm

/-- Replacing the sole component's coordinates by the isomorphic image of a raw
state and gluing back its own fixed phases restores that raw state. -/
theorem leaf_originalState_update_iso (ri : Inputs (CutTree.leaf L lwf) d)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    originalState (CutTree.leaf L lwf) d (definition73RestrictFixedPhase d L.incidence state.1)
        (update (CutTree.leaf L lwf) d ri component
          ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d state)) = state := by
  letI := subsingleton_components_of_small_noEmpty L lwf small noEmpty
  have source : (ActualComponentProductCoordinates.associatedMeasurableEquiv L lwf d).symm
      (update (CutTree.leaf L lwf) d ri component
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d state)) =
      (definition73RestrictStarPhase d L.incidence state.1, state.2) := by
    apply (ActualComponentProductCoordinates.associatedMeasurableEquiv L lwf d).injective
    rw [MeasurableEquiv.apply_symm_apply]
    funext other
    obtain rfl : other = component := Subsingleton.elim (α := L.incidence.MoleculeComponent) _ _
    simp only [update, Function.update_self]
    exact (associatedRestriction_eq_iso L lwf small noEmpty other d state).symm
  change (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := L.incidence)).symm
      ((ActualComponentProductCoordinates.associatedMeasurableEquiv L lwf d).symm
        (update (CutTree.leaf L lwf) d ri component
          ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d state)),
        definition73RestrictFixedPhase d L.incidence state.1) = state
  rw [source]
  exact (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := L.incidence)).symm_apply_apply state

include small noEmpty in
/-- **The ordered integral of a small leaf is its leaf law**, given that the leaf
law transports to the component's terminal law and reads back its fixed tuple. -/
theorem leaf_flat (epsilon : ℝ)
    (source : (terminal : TerminalComponent (CutTree.leaf L lwf)) →
      Kernel (Definition73FixedPhaseConfiguration d
          (terminalData (CutTree.leaf L lwf) terminal).incidence)
        (Definition73AllEdgeRealAssociatedVariables d
          (terminalData (CutTree.leaf L lwf) terminal).incidence))
    (kernel : Kernel (Definition73FixedPhaseConfiguration d L.incidence)
      (Definition73AllEdgeRealAssociatedVariables d L.incidence))
    (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (transport : (kernel fixed).map ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      source component (fixedRestriction L lwf d fixed component))
    (readback : ∀ᵐ state ∂kernel fixed,
      definition73RestrictFixedPhase d L.incidence state.1 = fixed)
    (Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (ri : Inputs (CutTree.leaf L lwf) d) :
    orderedIntegral (CutTree.leaf L lwf) d id epsilon source fixed
        (terminalExecutionOrder (CutTree.leaf L lwf)) Q ri =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, Q state ∂kernel fixed := by
  unfold orderedIntegral
  refine (congrArg (fun order => List.foldr
    (normalizedStep (CutTree.leaf L lwf) d id epsilon source fixed)
    (fun value => Q (originalState (CutTree.leaf L lwf) d fixed value)) order ri)
    (terminalExecutionOrder_leaf_single L lwf small noEmpty component)).trans ?_
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (componentRestrictionData L lwf {component}).incidence epsilon) *
      ∫⁻ state, Q (originalState (CutTree.leaf L lwf) d fixed
        (update (CutTree.leaf L lwf) d ri component state))
        ∂source component (fixedRestriction L lwf d fixed component) = _
  have integral : (∫⁻ state, Q (originalState (CutTree.leaf L lwf) d fixed
        (update (CutTree.leaf L lwf) d ri component state))
        ∂source component (fixedRestriction L lwf d fixed component)) =
      ∫⁻ state, Q state ∂kernel fixed := by
    refine (congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d
        (componentRestrictionData L lwf {component}).incidence) =>
      ∫⁻ state, Q (originalState (CutTree.leaf L lwf) d fixed
        (update (CutTree.leaf L lwf) d ri component state)) ∂measure) transport.symm).trans ?_
    refine (lintegral_map_equiv _ _).trans ?_
    apply lintegral_congr_ae
    filter_upwards [readback] with state read
    have restored := leaf_originalState_update_iso L lwf small noEmpty component d ri state
    rw [read] at restored
    exact congrArg Q restored
  rw [integral,
    ← (soleComponentIso L lwf small noEmpty component).definition73AssociatedEpsilonFactor_eq d epsilon]

end Leaf

section Transport

variable (L : MoleculeData) (lwf : L.WellFormed) (small : L.incidence.atomCount ≤ 1)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
  (component : L.incidence.MoleculeComponent) (d : ℕ)

/-- The component restriction of a fixed tuple reads the original tuple at the
inverse sole-component edge. -/
theorem fixedRestriction_apply_iso (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (edge : Definition73FixedEdge (componentRestrictionData L lwf {component}).incidence) :
    fixedRestriction L lwf d fixed component edge =
      fixed ⟨(soleComponentIso L lwf small noEmpty component).edgeEquiv.symm edge.1,
        (FixedTopIsoVolume.fixed_mem_map (soleComponentIso L lwf small noEmpty component).symm
          edge.1).mpr edge.2⟩ := rfl

/-- **Top law transport** to the sole component, at every fixed tuple. -/
theorem fixedSideKernel_top_map_sole {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (fixedSideKernel L lwf (canonicalFamily lwf) .top d epsilon fixed).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      fixedSideKernel (componentRestrictionData L lwf {component})
        (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed
        (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
        .top d epsilon (fixedRestriction L lwf d fixed component) := by
  rw [fixedSideKernel_top_eq, fixedSideKernel_top_eq]
  have maps : ⇑((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      (canonicalComponentRestrictionRealization lwf {component}).pullbackAllEdgeRealAssociatedState :=
    funext (soleComponentIso_rawState L lwf small noEmpty component)
  rw [maps, SoleComponentRetainedSource.map_retained_sole_component L lwf small noEmpty component
      (canonicalSchedule lwf)
      (canonicalSchedule (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      (canonicalFamily lwf) epsilon,
    retainedFixedTopKernel_eq_of_choices _ _ _ _
      (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed) he]
  congr 1
  funext edge
  obtain ⟨original, rfl⟩ :=
    (FixedTopIsoVolume.fixedEdgeEquiv (soleComponentIso L lwf small noEmpty component)).surjective edge
  rw [FixedTopIsoVolume.fixedPhaseEquiv, MeasurableEquiv.piCongrLeft_apply_apply]
  apply congrArg fixed
  apply Subtype.ext
  exact ((soleComponentIso L lwf small noEmpty component).edgeEquiv.symm_apply_apply
    original.1.1).symm

/-- **Bottom law transport** to the sole component, at every fixed tuple. -/
theorem fixedSideKernel_bottom_map_sole {epsilon : ℝ}
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (fixedSideKernel L lwf (canonicalFamily lwf) .bottom d epsilon fixed).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      fixedSideKernel (componentRestrictionData L lwf {component})
        (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed
        (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
        .bottom d epsilon (fixedRestriction L lwf d fixed component) := by
  change (retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
      (fun edge => fixed ⟨edge.1.val, edge.property⟩)).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
    retainedFixedBottomKernel
      (canonicalSchedule (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      epsilon (fun edge => fixedRestriction L lwf d fixed component ⟨edge.1.val, edge.property⟩)
  have maps : ⇑((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      (canonicalComponentRestrictionRealization lwf {component}).pullbackAllEdgeRealAssociatedState :=
    funext (soleComponentIso_rawState L lwf small noEmpty component)
  rw [maps, SoleComponentBottomSource.map_retained_sole_component L lwf small noEmpty component
      (canonicalSchedule lwf)
      (canonicalSchedule (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      (canonicalFamily lwf) epsilon,
    RetainedBottomTerminalAngular.retainedFixedBottomKernel_eq_of_choices
      (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed.linePathWellFormed
      _ _ _ (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      epsilon]
  congr 1
  funext edge
  obtain ⟨original, rfl⟩ :=
    (RetainedBottomIsoSource.fixedEdgeEquiv (soleComponentIso L lwf small noEmpty component)).surjective edge
  rw [RetainedBottomIsoSource.fixedPhaseEquiv, MeasurableEquiv.piCongrLeft_apply_apply]
  apply congrArg fixed
  apply Subtype.ext
  exact ((soleComponentIso L lwf small noEmpty component).edgeEquiv.symm_apply_apply
    original.1.1).symm

end Transport

section Pinned

/-- Pinned-law transport: the pinned bottom boundary is presentation-free and
commutes with the sole-component isomorphism. -/
theorem pinnedBottom_map_sole (L : MoleculeData) (lwf : L.WellFormed)
    (small : L.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (component : L.incidence.MoleculeComponent) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (soleComponentIso L lwf small noEmpty component).definition73BottomPhaseMeasurableEquiv d
        (pinnedBottom L d fixed) =
      pinnedBottom (componentRestrictionData L lwf {component}) d
        (fixedRestriction L lwf d fixed component) := by
  funext edge
  obtain ⟨original, rfl⟩ :=
    (soleComponentIso L lwf small noEmpty component).bottomEndEquiv.surjective edge
  rw [RawIncidenceIso.definition73BottomPhaseMeasurableEquiv,
    MeasurableEquiv.piCongrLeft_apply_apply]
  unfold pinnedBottom
  by_cases member : original.1 ∈ L.incidence.fixedEndEdges
  · have image : ((soleComponentIso L lwf small noEmpty component).bottomEndEquiv original).1 ∈
        (componentRestrictionData L lwf {component}).incidence.fixedEndEdges :=
      (FixedTopIsoVolume.fixed_mem_map (soleComponentIso L lwf small noEmpty component)
        original.1).mpr member
    rw [dite_eq_left member, dite_eq_left image]
    apply congrArg fixed
    apply Subtype.ext
    exact ((soleComponentIso L lwf small noEmpty component).edgeEquiv.symm_apply_apply
      original.1).symm
  · have image : ((soleComponentIso L lwf small noEmpty component).bottomEndEquiv original).1 ∉
        (componentRestrictionData L lwf {component}).incidence.fixedEndEdges := fun inside =>
      member ((FixedTopIsoVolume.fixed_mem_map (soleComponentIso L lwf small noEmpty component)
        original.1).mp inside)
    rw [dite_eq_right member, dite_eq_right image]
    let fixedEquiv : Definition73FixedEdge L.incidence ≃
        Definition73FixedEdge (componentRestrictionData L lwf {component}).incidence :=
      (soleComponentIso L lwf small noEmpty component).edgeEquiv.subtypeEquiv
        (fun edge => (FixedTopIsoVolume.fixed_mem_map
          (soleComponentIso L lwf small noEmpty component) edge).symm)
    refine Finset.sum_equiv fixedEquiv ?_ ?_
    · intro other
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨atom, serial⟩
        exact ⟨(soleComponentIso L lwf small noEmpty component).atomEquiv atom,
          (soleComponentIso L lwf small noEmpty component).serialAt serial⟩
      · rintro ⟨atom, serial⟩
        obtain ⟨source, rfl⟩ :=
          (soleComponentIso L lwf small noEmpty component).atomEquiv.surjective atom
        exact ⟨source, ((soleComponentIso L lwf small noEmpty component).serialAt_iff source
          original.1 other.1).mp serial⟩
    · intro other _
      apply congrArg fixed
      apply Subtype.ext
      exact ((soleComponentIso L lwf small noEmpty component).edgeEquiv.symm_apply_apply
        other.1).symm

/-- **Pinned law transport** to the sole component, at every fixed tuple. -/
theorem pinnedOKernel_map_sole (L : MoleculeData) (lwf : L.WellFormed)
    (small : L.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (component : L.incidence.MoleculeComponent) (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (pinnedOKernel L lwf d epsilon fixed).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      pinnedOKernel (componentRestrictionData L lwf {component})
        (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed d epsilon
        (fixedRestriction L lwf d fixed component) := by
  change ((canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf) epsilon
      (pinnedBottom L d fixed)).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
    (canonicalSchedule (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed).definition73RawBottomBoundaryKernel
      (canonicalFamily (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed)
      epsilon (pinnedBottom (componentRestrictionData L lwf {component}) d
        (fixedRestriction L lwf d fixed component))
  rw [(soleComponentIso L lwf small noEmpty component).definition73RawBottomBoundaryKernel_map_realStateMeasurableEquiv_eq
    lwf.linePathWellFormed _ _ _ _ epsilon (pinnedBottom L d fixed),
    pinnedBottom_map_sole L lwf small noEmpty component d fixed]

/-- **O-site law transport** to the sole component, at every fixed tuple. -/
theorem oSiteLeafKernel_map_sole (L : MoleculeData) (lwf : L.WellFormed)
    (small : L.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (component : L.incidence.MoleculeComponent) (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (oSiteLeafKernel L lwf d epsilon fixed).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      oSiteLeafKernel (componentRestrictionData L lwf {component})
        (canonicalComponentRestrictionRealization lwf {component}).targetWellFormed d epsilon
        (fixedRestriction L lwf d fixed component) := by
  have condition : (∃ edge : (componentRestrictionData L lwf {component}).incidence.Edge,
        edge ∈ (componentRestrictionData L lwf {component}).incidence.fixedEndEdges ∧
          (componentRestrictionData L lwf {component}).incidence.IsTopEnd edge) ↔
      ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧ L.incidence.IsTopEnd edge := by
    constructor
    · rintro ⟨edge, member, top⟩
      obtain ⟨original, rfl⟩ :=
        (soleComponentIso L lwf small noEmpty component).edgeEquiv.surjective edge
      exact ⟨original, (FixedTopIsoVolume.fixed_mem_map _ original).mp member,
        ((soleComponentIso L lwf small noEmpty component).isTopEnd_iff original).mp top⟩
    · rintro ⟨edge, member, top⟩
      exact ⟨(soleComponentIso L lwf small noEmpty component).edgeEquiv edge,
        (FixedTopIsoVolume.fixed_mem_map _ edge).mpr member,
        ((soleComponentIso L lwf small noEmpty component).isTopEnd_iff edge).mpr top⟩
  unfold oSiteLeafKernel
  by_cases pinned : ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧
      L.incidence.IsTopEnd edge
  · rw [ite_eq_left pinned, ite_eq_left (condition.mpr pinned)]
    exact pinnedOKernel_map_sole L lwf small noEmpty component d epsilon fixed
  · rw [ite_eq_right pinned, ite_eq_right (fun inside => pinned (condition.mp inside))]
    exact fixedSideKernel_bottom_map_sole L lwf small noEmpty component d fixed

end Pinned

section Readback

/-- In a single-atom parent-acyclic molecule no edge is a bond. -/
theorem noBond_of_single {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (edge : M.Edge) : M.edgeForm edge ≠ .bond := by
  intro form
  let bond : M.BondEdge := ⟨edge, form⟩
  have parent : M.Parent (hpath.bondOrientation.parentAtom bond)
      (hpath.bondOrientation.childAtom bond) :=
    ⟨edge, hpath.bondOrientation.parentVia_endpoints bond⟩
  exact hacyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)

/-- A leaf with no fixed top end has only bottom fixed ends. -/
theorem fixedEndsAreBottom_of_no_fixedTop (L : MoleculeData) (lwf : L.WellFormed)
    (noTop : ¬ ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧
      L.incidence.IsTopEnd edge) :
    FixedEndsAreBottom L := by
  intro edge member
  have form := (L.incidence.mem_fixedEndEdges edge).mp member
  obtain ⟨port, single⟩ :=
    Finset.card_eq_one.mp (lwf.linePathWellFormed.nonemptyEndArity edge .fixed form)
  have own : port ∈ L.incidence.portsOfEdge edge := by
    rw [single]
    exact Finset.mem_singleton_self _
  have endMember : edge ∈ L.incidence.endEdges :=
    (L.incidence.mem_endEdges edge).mpr (Or.inr (Or.inl form))
  cases side : L.incidence.portSide port with
  | top =>
      exact absurd ⟨edge, member,
        (L.incidence.isTopEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, own, side⟩⟩⟩ noTop
  | bottom => exact (L.incidence.isBottomEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, own, side⟩⟩

/-- **Pinned readback.** In a single O-atom leaf without empty edges in which the
bottom end serial to a fixed top end is never fixed, the pinned law reads back
its whole fixed tuple: bottom ends from the raw bottom readback, top ends by O
transparency from their serial bottom end. -/
theorem pinnedOKernel_ae_readback (L : MoleculeData) (lwf : L.WellFormed)
    (atom : L.incidence.Atom) (onlyAtom : ∀ other : L.incidence.Atom, other = atom)
    (kindO : L.incidence.atomKind atom = .O)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (topFree : ∀ bottom top : L.incidence.Port,
      L.incidence.Definition73SerialPairAt atom bottom top →
      L.incidence.portEdge top ∈ L.incidence.fixedEndEdges →
      L.incidence.portEdge bottom ∉ L.incidence.fixedEndEdges)
    (d : ℕ) (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    ∀ᵐ state ∂pinnedOKernel L lwf d epsilon fixed,
      definition73RestrictFixedPhase d L.incidence state.1 = fixed := by
  have noBond := noBond_of_single lwf.linePathWellFormed lwf.parentAcyclic atom onlyAtom
  have endOfPort : ∀ port : L.incidence.Port,
      L.incidence.portEdge port ∈ L.incidence.endEdges := by
    intro port
    rw [L.incidence.mem_endEdges]
    cases form : L.incidence.edgeForm (L.incidence.portEdge port) with
    | bond => exact absurd form (noBond _)
    | emptyEnd => exact absurd form (noEmpty _)
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
  have bottomOfPort : ∀ port : L.incidence.Port, L.incidence.portSide port = .bottom →
      L.incidence.IsBottomEnd (L.incidence.portEdge port) := fun port side =>
    (L.incidence.isBottomEnd_iff _).mpr ⟨endOfPort port,
      Or.inr ⟨port, (L.incidence.mem_portsOfEdge _ _).mpr rfl, side⟩⟩
  change ∀ᵐ state ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel
      (canonicalFamily lwf) epsilon (pinnedBottom L d fixed), _
  filter_upwards [(canonicalSchedule lwf).definition73RawBottomBoundaryKernel_ae_bottomEndPhase
      lwf.linePathWellFormed (canonicalFamily lwf) epsilon (pinnedBottom L d fixed),
    (canonicalSchedule lwf).ae_definition73RawBottomBoundaryKernel_contact
      lwf.linePathWellFormed (canonicalFamily lwf) epsilon (pinnedBottom L d fixed)]
    with state bottomRead contact
  have bottomValue : ∀ (edge : L.incidence.Edge) (isBottom : L.incidence.IsBottomEnd edge),
      state.1 edge = pinnedBottom L d fixed ⟨edge, isBottom⟩ := fun edge isBottom =>
    congrFun bottomRead ⟨edge, isBottom⟩
  have serialPhase : (canonicalFamily lwf atom).outgoingPhasePair state.1 =
      (canonicalFamily lwf atom).incomingPhasePair state.1 := by
    have out := (contact atom).2.2
    rw [kindO] at out
    exact out
  funext target
  change state.1 target.1 = fixed target
  have form := (L.incidence.mem_fixedEndEdges target.1).mp target.2
  obtain ⟨port, single⟩ := Finset.card_eq_one.mp
    (lwf.linePathWellFormed.nonemptyEndArity target.1 .fixed form)
  have own : port ∈ L.incidence.portsOfEdge target.1 := by
    rw [single]
    exact Finset.mem_singleton_self _
  have portEdge : L.incidence.portEdge port = target.1 := (L.incidence.mem_portsOfEdge _ _).mp own
  -- a fixed top end reads the pin of its serial bottom end
  have viaSerial : ∀ bottom top : L.incidence.Port,
      L.incidence.Definition73SerialPairAt atom bottom top → L.incidence.portEdge top = target.1 →
      state.1 (L.incidence.portEdge top) = state.1 (L.incidence.portEdge bottom) →
      state.1 target.1 = fixed target := by
    intro bottom top pair topEdge transparent
    have bottomFree : L.incidence.portEdge bottom ∉ L.incidence.fixedEndEdges :=
      topFree bottom top pair (topEdge ▸ target.2)
    have bottomSide : L.incidence.portSide bottom = .bottom :=
      ((L.incidence.mem_bottomPortsAt atom bottom).mp pair.1).2
    rw [← topEdge, transparent, bottomValue _ (bottomOfPort bottom bottomSide)]
    unfold pinnedBottom
    rw [dite_eq_right bottomFree]
    refine Finset.sum_eq_single_of_mem target ?_ ?_
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, atom, ⟨bottom, pair.1, rfl⟩, ⟨top, pair.2.1, topEdge⟩, ?_⟩
      rw [← topEdge]
      exact pair.2.2
    · intro other member different
      exfalso
      obtain ⟨_, otherAtom, serial⟩ := Finset.mem_filter.mp member
      obtain ⟨otherTop, otherTopMember, otherTopEdge⟩ := serial.2.1
      have atAtom : otherAtom = atom := onlyAtom otherAtom
      subst atAtom
      have otherPair : L.incidence.Definition73SerialPairAt otherAtom bottom otherTop :=
        ⟨pair.1, otherTopMember, by rw [otherTopEdge]; exact serial.2.2⟩
      have same : otherTop = top :=
        (L.incidence.existsUnique_definition73TopPort_of_bottomPort lwf.linePathWellFormed
          pair.1).unique otherPair pair
      apply different
      apply Subtype.ext
      rw [← otherTopEdge, same, topEdge]
  cases side : L.incidence.portSide port with
  | bottom =>
      have isBottom : L.incidence.IsBottomEnd target.1 := portEdge ▸ bottomOfPort port side
      rw [bottomValue _ isBottom]
      unfold pinnedBottom
      rw [dite_eq_left target.2]
  | top =>
      have atAtom : L.incidence.portAtom port = atom := onlyAtom _
      have topMember : port ∈ L.incidence.topPortsAt atom :=
        (L.incidence.mem_topPortsAt atom port).mpr ⟨atAtom, side⟩
      rcases (canonicalFamily lwf atom).top_exhaustive port topMember with first | second
      · exact viaSerial _ _ (canonicalFamily lwf atom).first_serial (first ▸ portEdge)
          (congrArg Prod.fst serialPhase)
      · exact viaSerial _ _ (canonicalFamily lwf atom).second_serial (second ▸ portEdge)
          (congrArg Prod.snd serialPhase)

/-- **O-site readback**: the O-site law reads back its whole fixed tuple. -/
theorem oSiteLeafKernel_ae_readback (L : MoleculeData) (lwf : L.WellFormed)
    (atom : L.incidence.Atom) (onlyAtom : ∀ other : L.incidence.Atom, other = atom)
    (kindO : L.incidence.atomKind atom = .O)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (topFree : ∀ bottom top : L.incidence.Port,
      L.incidence.Definition73SerialPairAt atom bottom top →
      L.incidence.portEdge top ∈ L.incidence.fixedEndEdges →
      L.incidence.portEdge bottom ∉ L.incidence.fixedEndEdges)
    (d : ℕ) (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    ∀ᵐ state ∂oSiteLeafKernel L lwf d epsilon fixed,
      definition73RestrictFixedPhase d L.incidence state.1 = fixed := by
  unfold oSiteLeafKernel
  by_cases pinned : ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧
      L.incidence.IsTopEnd edge
  · rw [ite_eq_left pinned]
    exact pinnedOKernel_ae_readback L lwf atom onlyAtom kindO noEmpty topFree d epsilon fixed
  · rw [ite_eq_right pinned]
    exact Section14SingleAtomLeafFactory.fixedSideKernel_ae_readback L lwf (canonicalFamily lwf)
      .bottom (fixedEndsAreBottom_of_no_fixedTop L lwf pinned) d epsilon fixed

end Readback

section Kinds

/-- The leaf law of a peel kind, read on a molecule's own data. -/
def kindKernel (X : MoleculeData) (xwf : X.WellFormed) (kind : PeelKind) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d X.incidence)
      (Definition73AllEdgeRealAssociatedVariables d X.incidence) :=
  match kind with
  | .top => fixedSideKernel X xwf (canonicalFamily xwf) .top d epsilon
  | .bottom => fixedSideKernel X xwf (canonicalFamily xwf) .bottom d epsilon
  | .oSite => oSiteLeafKernel X xwf d epsilon

instance isSFiniteKernel_kindKernel (X : MoleculeData) (xwf : X.WellFormed) (kind : PeelKind)
    (d : ℕ) (epsilon : ℝ) : IsSFiniteKernel (kindKernel X xwf kind d epsilon) := by
  cases kind <;> (unfold kindKernel; infer_instance)

/-- Every leaf law transports to the terminal law of the sole component. -/
theorem kindKernel_map_sole (L : MoleculeData) (lwf : L.WellFormed)
    (small : L.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (component : L.incidence.MoleculeComponent) (d : ℕ) (kind : PeelKind) {epsilon : ℝ}
    (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    (kindKernel L lwf kind d epsilon fixed).map
        ((soleComponentIso L lwf small noEmpty component).definition73RealStateMeasurableEquiv d) =
      terminalLeafKernel (CutTree.leaf L lwf) kind d epsilon component
        (fixedRestriction L lwf d fixed component) := by
  cases kind
  · exact fixedSideKernel_top_map_sole L lwf small noEmpty component d he fixed
  · exact fixedSideKernel_bottom_map_sole L lwf small noEmpty component d fixed
  · exact oSiteLeafKernel_map_sole L lwf small noEmpty component d epsilon fixed

/-- **Leaf identity for a leaf of at most one atom with a component**: the ordered
integral of the terminal laws of a kind is the ε-normalized leaf law of that kind,
whenever the leaf law reads back its fixed tuple. -/
theorem kindLeaf_flat (L : MoleculeData) (lwf : L.WellFormed)
    (small : L.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (component : L.incidence.MoleculeComponent) (d : ℕ) (kind : PeelKind) {epsilon : ℝ}
    (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (readback : ∀ᵐ state ∂kindKernel L lwf kind d epsilon fixed,
      definition73RestrictFixedPhase d L.incidence state.1 = fixed)
    (Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (ri : Inputs (CutTree.leaf L lwf) d) :
    orderedIntegral (CutTree.leaf L lwf) d id epsilon
        (fun terminal => terminalLeafKernel (CutTree.leaf L lwf) kind d epsilon terminal) fixed
        (terminalExecutionOrder (CutTree.leaf L lwf)) Q ri =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, Q state ∂kindKernel L lwf kind d epsilon fixed :=
  leaf_flat L lwf small noEmpty component d epsilon _ _ fixed
    (kindKernel_map_sole L lwf small noEmpty component d kind he fixed) readback Q ri

/-- **Leaf identity for a leaf of one atom.** -/
theorem singleLeaf_flat (L : MoleculeData) (lwf : L.WellFormed)
    (one : L.incidence.atomCount = 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (d : ℕ) (kind : PeelKind) {epsilon : ℝ}
    (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (readback : ∀ᵐ state ∂kindKernel L lwf kind d epsilon fixed,
      definition73RestrictFixedPhase d L.incidence state.1 = fixed)
    (Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (ri : Inputs (CutTree.leaf L lwf) d) :
    orderedIntegral (CutTree.leaf L lwf) d id epsilon
        (fun terminal => terminalLeafKernel (CutTree.leaf L lwf) kind d epsilon terminal) fixed
        (terminalExecutionOrder (CutTree.leaf L lwf)) Q ri =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, Q state ∂kindKernel L lwf kind d epsilon fixed := by
  have card : Fintype.card L.incidence.Atom = 1 := by
    rw [Identity.card]
    exact one
  obtain ⟨atom, _⟩ := Fintype.card_eq_one_iff.mp card
  exact kindLeaf_flat L lwf one.le noEmpty
    (L.incidence.moleculeComponentOfAtom lwf.atomsHaveTwoBottomPorts atom) d kind he fixed
    readback Q ri

/-- **The atom-free leaf**: no terminal, the ε-factor is one and the top law is the
Dirac mass at the glued final state. -/
theorem zeroLeaf_flat (L : MoleculeData) (lwf : L.WellFormed)
    (zero : L.incidence.atomCount = 0)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (d : ℕ) (epsilon : ℝ)
    (source : (terminal : TerminalComponent (CutTree.leaf L lwf)) →
      Kernel (Definition73FixedPhaseConfiguration d
          (terminalData (CutTree.leaf L lwf) terminal).incidence)
        (Definition73AllEdgeRealAssociatedVariables d
          (terminalData (CutTree.leaf L lwf) terminal).incidence))
    (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (G : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞) (hG : Measurable G)
    (inputs : Inputs (CutTree.leaf L lwf) d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, G state ∂fixedSideKernel L lwf (canonicalFamily lwf) .top d epsilon fixed =
      orderedIntegral (CutTree.leaf L lwf) d id epsilon source fixed
        (terminalExecutionOrder (CutTree.leaf L lwf)) G inputs := by
  letI := isEmpty_components_of_zero_atoms_noEmpty L lwf zero noEmpty
  letI := isEmpty_edges_of_zero_atoms_noEmpty L lwf zero noEmpty
  have order : terminalExecutionOrder (CutTree.leaf L lwf) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_terminalExecutionOrder]
    exact Fintype.card_eq_zero (α := L.incidence.MoleculeComponent)
  have factor : definition73AssociatedEpsilonFactor d L.incidence epsilon = 1 := by
    unfold definition73AssociatedEpsilonFactor definition73AssociatedEpsilonExponent
    have stars : L.incidence.starEdges.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [stars, RawIncidence.atomNumber_eq_atomCount, zero]
    simp
  unfold orderedIntegral
  refine Eq.trans ?_ (congrArg (fun order => List.foldr
    (normalizedStep (CutTree.leaf L lwf) d id epsilon source fixed)
    (fun value => G (originalState (CutTree.leaf L lwf) d fixed value)) order inputs) order).symm
  rw [fixedSideKernel_top_eq, retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty L lwf zero
      noEmpty d _ _ epsilon _ (originalState (CutTree.leaf L lwf) d fixed inputs),
    lintegral_dirac' _ hG, factor, ENNReal.ofReal_one, one_mul]
  rfl

end Kinds

end

end Boltzmann.Molecule.Section14FixedTopSpineFlatProof
