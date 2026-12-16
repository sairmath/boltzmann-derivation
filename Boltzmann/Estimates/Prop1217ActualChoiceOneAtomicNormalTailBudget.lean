module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalTailOriginalHeadBudget
public import Boltzmann.Estimates.Prop1217ActualChoiceOneSelectedComponentNormalTally
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalRestTree
public import Boltzmann.Estimates.Prop1217ActualPairEmptySameQ
public import Boltzmann.Estimates.Prop1217ActualEmptyBoxMass
public import Boltzmann.Molecule.ActualThinComponentOwner
public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition818FinitePiDensity

/-!
# Choice1's atomic normal-tail budget with the shared EMPTY factor cancelled

The actual free output of one original layer bond component and its SAME
once-cut head each have one atom-bearing complete component. Every other
complete component is the literal restriction of an original empty edge.
The genuine component-source chart, the strict clock domain and every
velocity cap give a product with the same positive finite EMPTY box mass
on the two sides of the arbitrary-weight normal-tail bound. Cancelling
that mass leaves the atomic restrictions' exact normalized sources.

The paid count is chosen before the atomic head weight. Its coefficient is
the exact C3 power, including when C3 is smaller than one. No tally is
transported to a component restriction, and no independent-source,
measure-preservation, phase-constancy or positive-box-mass premise is used.
This file compares one actual component with its actual head; identifying
it with a part of a union-selected cut remains a separate geometry step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors
open ComponentRestrictionConstruction ActualComponentCarrierPartition
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualDeletedFreeCutEdges
open Boltzmann.Estimates.ActualPairEmptySameQ Boltzmann.Estimates.ActualEmptyBoxMass
open GeneralCutStarEmptyPreservation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open scoped ENNReal BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance 2000] Fintype.ofFinite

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

private theorem owner_eq_of_parent
    {data : MoleculeData} (wf : data.WellFormed)
    {first second : data.incidence.Atom} (parent : data.incidence.Parent first second) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second := by
  obtain ⟨edge, _, firstIncident, secondIncident⟩ := parent
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts first .bottom edge firstIncident).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts second .top edge secondIncident)

private theorem owner_eq_of_same_bond_component
    {data : MoleculeData} (wf : data.WellFormed)
    {first second : data.incidence.AtomIn Finset.univ}
    (connected : data.incidence.SameBondComponentWithin Finset.univ first second) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first.1 =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second.1 := by
  induction connected with
  | rel first second adjacent =>
      rcases adjacent with parent | parent
      · exact owner_eq_of_parent wf parent
      · exact (owner_eq_of_parent wf parent).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private theorem selected_all_atoms_owner
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (data.layers.atomsAt layer)) :
    let A := data.incidence.componentOfClass (data.layers.atomsAt layer) component
    let F := generalCutOutputData data wf A true
    let fw := generalCutOutputData_wellFormed data wf A true
    ∀ n a : F.incidence.Atom,
      F.incidence.moleculeComponentOfAtom fw.atomsHaveTwoBottomPorts a =
        F.incidence.moleculeComponentOfAtom fw.atomsHaveTwoBottomPorts n := by
  intro A F fw n a
  have count : F.incidence.bondComponentNumber Finset.univ ≤ 1 :=
    (q1215_actual_free_component_count_le data wf wf.bondOrientation A).trans_eq
      (data.incidence.proposition129_bondComponentNumber_componentOfClass
        (data.layers.atomsAt layer) component)
  letI : Subsingleton (F.incidence.BondComponent Finset.univ) :=
    Fintype.card_le_one_iff_subsingleton.mp (by
      unfold RawIncidence.bondComponentNumber at count
      rw [Fintype.card_eq_nat_card] at count ⊢
      exact count)
  exact owner_eq_of_same_bond_component fw
    (first := ⟨a, Finset.mem_univ a⟩) (second := ⟨n, Finset.mem_univ n⟩)
    ((F.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp
      (Subsingleton.elim _ _))

private theorem eq_empty_anchor_iff_of_same_component
    (M : RawIncidence) (arity : M.EmptyEndsHaveNoPorts)
    (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    {first second : M.Edge} (same : M.SameMoleculeComponent first second) :
    first = edge ↔ second = edge := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨_atom, _firstSide, _secondSide, firstAt, secondAt⟩ := adjacent
      apply iff_of_false
      · intro equal
        exact (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity firstAt)
          ((congrArg M.edgeForm equal).trans empty)
      · intro equal
        exact (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity secondAt)
          ((congrArg M.edgeForm equal).trans empty)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private theorem atom_member_of_owner
    (data : MoleculeData) (wf : data.WellFormed)
    (c : data.incidence.MoleculeComponent) (a : data.incidence.Atom)
    (owner : data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a = c) :
    a ∈ data.atomsInMoleculeComponents {c} := by
  rw [data.mem_atomsInMoleculeComponents_iff]
  let p := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts a
  refine ⟨data.incidence.portEdge p.first, .bottom, ?_,
    RawIncidence.edgeAtAtomOnBottom_portEdge p.first_mem⟩
  simpa only [MoleculeData.EdgeInMoleculeComponents, Finset.mem_singleton,
    RawIncidence.moleculeComponentOfAtom, p] using owner

private theorem nonempty_edge_owner
    (data : MoleculeData) (wf : data.WellFormed)
    (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (edge : data.incidence.Edge) (nonempty : data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.moleculeComponentOfEdge edge =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n := by
  obtain ⟨p, read⟩ :=
    (data.incidence.edge_ne_emptyEnd_iff_exists_port wf.linePathWellFormed edge).mp nonempty
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts (data.incidence.portAtom p) (data.incidence.portSide p)
    edge ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, read⟩)).trans
      (allAtoms _)

private theorem empty_edge_owner_ne
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (edge : data.incidence.Edge) (empty : data.incidence.edgeForm edge = .emptyEnd) :
    data.incidence.moleculeComponentOfEdge edge ≠
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n := by
  intro same
  let p := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts n
  have equal : data.incidence.portEdge p.first = edge :=
    (eq_empty_anchor_iff_of_same_component data.incidence
      wf.linePathWellFormed.emptyEndArity edge empty
      ((data.incidence.moleculeComponentOfEdge_eq_iff _ _).mp same.symm)).mpr rfl
  exact (data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    wf.linePathWellFormed.emptyEndArity (RawIncidence.edgeAtAtomOnBottom_portEdge p.first_mem))
      ((congrArg data.incidence.edgeForm equal).trans empty)

private theorem spectator_geometry
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (c : data.incidence.MoleculeComponent)
    (different : c ≠ data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n) :
    let part := componentRestrictionData data wf {c}
    ∃ edge : part.incidence.Edge, (∀ other : part.incidence.Edge, other = edge) ∧
      part.incidence.edgeForm edge = .emptyEnd ∧ part.incidence.atomCount = 0 := by
  intro part
  let original : data.incidence.Edge := Quotient.out c
  have owner : data.incidence.moleculeComponentOfEdge original = c := Quotient.out_eq c
  have empty : data.incidence.edgeForm original = .emptyEnd := by
    by_contra nonempty
    exact different (owner.symm.trans (nonempty_edge_owner data wf n allAtoms original nonempty))
  have geometry := ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
    data wf original empty
  dsimp only at geometry
  rw [owner] at geometry
  obtain ⟨edge, _read, only, form, zero, _full⟩ := geometry
  exact ⟨edge, only, form, zero⟩

private def emptySpectatorEquiv
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n) :
    {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} ≃
      {c : data.incidence.MoleculeComponent //
        c ≠ data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n} := by
  let f := fun e : {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} =>
    (⟨data.incidence.moleculeComponentOfEdge e.1, empty_edge_owner_ne data wf n e.1 e.2⟩ :
      {c : data.incidence.MoleculeComponent //
        c ≠ data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n})
  apply Equiv.ofBijective f
  constructor
  · intro e e' equal
    apply Subtype.ext
    exact (eq_empty_anchor_iff_of_same_component data.incidence
      wf.linePathWellFormed.emptyEndArity e'.1 e'.2
      ((data.incidence.moleculeComponentOfEdge_eq_iff _ _).mp
        (congrArg Subtype.val equal))).mpr rfl
  · intro c
    let e : data.incidence.Edge := Quotient.out c.1
    have owner : data.incidence.moleculeComponentOfEdge e = c.1 := Quotient.out_eq c.1
    have empty : data.incidence.edgeForm e = .emptyEnd := by
      by_contra nonempty
      exact c.2 (owner.symm.trans (nonempty_edge_owner data wf n allAtoms e nonempty))
    exact ⟨⟨e, empty⟩, Subtype.ext owner⟩

private abbrev partState (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (c : data.incidence.MoleculeComponent) :=
  Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf {c}).incidence

private abbrev emptyBoxMass (d : ℕ) (epsilon L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
    (volume : Measure (Position d)) (Metric.closedBall 0 1) *
    (volume : Measure (Velocity d)) (Metric.closedBall 0 L)

private def emptyPositionTest (data : MoleculeData) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
  {s | ∀ e : data.incidence.Edge, data.incidence.edgeForm e = .emptyEnd →
    ‖(s.1 e).1‖ ≤ 1}.indicator (fun _ => 1)

private def partBoxTest (data : MoleculeData) (d : ℕ) (L : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
  {s | ∀ e : data.incidence.Edge, ‖(s.1 e).1‖ ≤ 1 ∧
    ‖(s.1 e).2‖ ≤ L}.indicator (fun _ => 1)

private theorem measurable_emptyPositionTest (data : MoleculeData) (d : ℕ) :
    Measurable (emptyPositionTest data d) := by
  apply measurable_const.indicator
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => measurableSet_le
    (((measurable_pi_apply e).comp measurable_fst).fst.norm) measurable_const

private theorem measurable_partBoxTest (data : MoleculeData) (d : ℕ) (L : ℝ) :
    Measurable (partBoxTest data d L) := by
  apply measurable_const.indicator
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun e =>
    (measurableSet_le (((measurable_pi_apply e).comp measurable_fst).fst.norm)
      measurable_const).inter
    (measurableSet_le (((measurable_pi_apply e).comp measurable_fst).snd.norm)
      measurable_const)

private theorem measurable_clock_cap_unit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    Measurable (q1217ActualClockCapUnit data d tau L) := by
  apply measurable_const.indicator
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      data.incidence | ∀ edge, ‖(state.1 edge).2‖ ≤ L}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le
      (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const

private theorem time_domain_atomic_iff
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes data.incidence) :
    let c := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
    let r := canonicalComponentRestrictionRealization wf {c}
    (fun a => times (r.atomEquiv.symm a).1) ∈
        definition73RealAssociatedTimeDomain (componentRestrictionData data wf {c}).layers tau ↔
      times ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  intro c r
  rw [r.pullbackRealAtomTimes_mem_realAssociatedTimeDomain_iff]
  constructor
  · rintro ⟨bounds, order⟩
    exact ⟨fun a => bounds ⟨a, atom_member_of_owner data wf c a (allAtoms a)⟩,
      fun a b parent => order
        ⟨a, atom_member_of_owner data wf c a (allAtoms a)⟩
        ⟨b, atom_member_of_owner data wf c b (allAtoms b)⟩ parent⟩
  · intro member
    exact ⟨fun a => member.1 a.1, fun a b parent => member.2 a.1 b.1 parent⟩

private theorem componentStateChart_inverse_read
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ)
    (states : ∀ c : data.incidence.MoleculeComponent, partState data wf d c)
    (c : data.incidence.MoleculeComponent) :
    (canonicalComponentRestrictionRealization wf {c}).pullbackAllEdgeRealAssociatedState
      ((componentStateChart data wf d).symm states) = states c :=
  (componentStateChart_apply data wf d ((componentStateChart data wf d).symm states) c).symm.trans
    (congrFun ((componentStateChart data wf d).apply_symm_apply states) c)

private abbrev spectators (data : MoleculeData) (c : data.incidence.MoleculeComponent) :=
  {other : data.incidence.MoleculeComponent // other ≠ c}

private abbrev spectatorStates (data : MoleculeData) (wf : data.WellFormed)
    (c : data.incidence.MoleculeComponent) (d : ℕ) :=
  ∀ other : spectators data c, partState data wf d other.1

private def pairRestChart (data : MoleculeData) (wf : data.WellFormed)
    (pairComponent : data.incidence.MoleculeComponent) (d : ℕ) :
    (∀ c : data.incidence.MoleculeComponent, partState data wf d c) ≃ᵐ
      spectatorStates data wf pairComponent d × partState data wf d pairComponent := by
  letI : Unique {c : data.incidence.MoleculeComponent // c = pairComponent} :=
    { default := ⟨pairComponent, rfl⟩
      uniq := fun c => Subtype.ext c.2 }
  exact ((MeasurableEquiv.piEquivPiSubtypeProd (partState data wf d)
      (fun c => c = pairComponent)).trans
    ((MeasurableEquiv.piUnique (fun c : {c : data.incidence.MoleculeComponent //
        c = pairComponent} => partState data wf d c.1)).prodCongr
      (MeasurableEquiv.refl (spectatorStates data wf pairComponent d)))).trans
    (MeasurableEquiv.prodComm)

private theorem pairRestChart_symm_pair
    (data : MoleculeData) (wf : data.WellFormed)
    (pairComponent : data.incidence.MoleculeComponent) (d : ℕ)
    (state : spectatorStates data wf pairComponent d × partState data wf d pairComponent) :
    (pairRestChart data wf pairComponent d).symm state pairComponent = state.2 := by
  have read := congrArg Prod.snd ((pairRestChart data wf pairComponent d).apply_symm_apply state)
  exact read

private theorem pairRestChart_symm_spectator
    (data : MoleculeData) (wf : data.WellFormed)
    (pairComponent : data.incidence.MoleculeComponent) (d : ℕ)
    (state : spectatorStates data wf pairComponent d × partState data wf d pairComponent)
    (c : spectators data pairComponent) :
    (pairRestChart data wf pairComponent d).symm state c.1 = state.1 c := by
  have read := congrArg (fun output => output.1 c)
    ((pairRestChart data wf pairComponent d).apply_symm_apply state)
  exact read

private theorem measurePreserving_pairRestChart
    (data : MoleculeData) (wf : data.WellFormed)
    (pairComponent : data.incidence.MoleculeComponent) (d : ℕ) (epsilon : ℝ) :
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
      (MeasurableEquiv.piEquivPiSubtypeProd (partState data wf d)
        (fun c => c = pairComponent))
      (Measure.pi (normalizedComponentSource data wf d epsilon))
      ((Measure.pi (fun c : {c : data.incidence.MoleculeComponent // c = pairComponent} =>
        normalizedComponentSource data wf d epsilon c.1)).prod
        (Measure.pi (fun c : spectators data pairComponent =>
          normalizedComponentSource data wf d epsilon c.1))) := by
    convert first using 1
    congr 2 <;> exact Subsingleton.elim _ _
  exact third.comp (second.comp first')

private theorem clock_empty_product
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (d : ℕ) (tau : PositiveLayerWidth) (L : ℝ)
    (states : ∀ c : data.incidence.MoleculeComponent, partState data wf d c) :
    let c := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
    let original := (componentStateChart data wf d).symm states
    emptyPositionTest data d original * q1217ActualClockCapUnit data d tau L original =
      q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L (states c) *
        ∏ other : spectators data c,
          partBoxTest (componentRestrictionData data wf {other.1}) d L (states other.1) := by
  intro c original
  have reads (other : data.incidence.MoleculeComponent) :=
    componentStateChart_inverse_read data wf d states other
  have times : (states c).2 ∈
      definition73RealAssociatedTimeDomain (componentRestrictionData data wf {c}).layers tau ↔
      original.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    rw [← reads c]
    exact time_domain_atomic_iff data wf n allAtoms tau original.2
  have caps : (∀ e : data.incidence.Edge, ‖(original.1 e).2‖ ≤ L) ↔
      (∀ e : (componentRestrictionData data wf {c}).incidence.Edge,
        ‖((states c).1 e).2‖ ≤ L) ∧
      ∀ other : spectators data c,
        ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
          ‖((states other.1).1 e).2‖ ≤ L := by
    constructor
    · intro capped
      constructor
      · intro e
        rw [← reads c]
        exact capped _
      · intro other e
        rw [← reads other.1]
        exact capped _
    · rintro ⟨atomic, rest⟩ e
      obtain ⟨⟨owner, edge⟩, equal⟩ := (edgeSigmaEquiv data wf).surjective e
      have literal := edgeSigmaEquiv_apply data wf owner edge
      rw [← equal, literal]
      change ‖(((canonicalComponentRestrictionRealization wf {owner}).pullbackAllEdgeRealAssociatedState
        original).1 edge).2‖ ≤ L
      rw [reads owner]
      by_cases same : owner = c
      · subst owner; exact atomic edge
      · exact rest ⟨owner, same⟩ edge
  have positions : (∀ e : data.incidence.Edge,
      data.incidence.edgeForm e = .emptyEnd → ‖(original.1 e).1‖ ≤ 1) ↔
      ∀ other : spectators data c,
        ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
          ‖((states other.1).1 e).1‖ ≤ 1 := by
    constructor
    · intro boxed other e
      let r := canonicalComponentRestrictionRealization wf {other.1}
      let decoded := r.edgeEquiv.symm e
      have owner : data.incidence.moleculeComponentOfEdge decoded.1 = other.1 := by
        simpa only [data.mem_edgesInMoleculeComponents_iff, MoleculeData.EdgeInMoleculeComponents,
          Finset.mem_singleton] using decoded.2
      have empty : data.incidence.edgeForm decoded.1 = .emptyEnd := by
        by_contra nonempty
        exact other.2 (owner.symm.trans (nonempty_edge_owner data wf n allAtoms _ nonempty))
      rw [← reads other.1]
      exact boxed decoded.1 empty
    · intro boxed e empty
      let owner := data.incidence.moleculeComponentOfEdge e
      let r := canonicalComponentRestrictionRealization wf {owner}
      let retained : ComponentRestrictionEdge data {owner} :=
        ⟨e, (data.mem_edgesInMoleculeComponents_iff {owner} e).mpr (by
          change data.incidence.moleculeComponentOfEdge e ∈ {owner}
          exact Finset.mem_singleton.mpr rfl)⟩
      have different : owner ≠ c := empty_edge_owner_ne data wf n e empty
      have result := boxed ⟨owner, different⟩ (r.edgeEquiv retained)
      rw [← reads owner] at result
      change ‖(original.1 (r.edgeEquiv.symm (r.edgeEquiv retained)).val).1‖ ≤ 1 at result
      rw [r.edgeEquiv.symm_apply_apply] at result
      exact result
  have boxes : (∀ other : spectators data c,
      ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
        ‖((states other.1).1 e).1‖ ≤ 1 ∧ ‖((states other.1).1 e).2‖ ≤ L) ↔
      (∀ other : spectators data c,
        ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
          ‖((states other.1).1 e).1‖ ≤ 1) ∧
      (∀ other : spectators data c,
        ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
          ‖((states other.1).1 e).2‖ ≤ L) := by
    simp only [forall_and]
  simp only [emptyPositionTest, q1217ActualClockCapUnit, partBoxTest,
    Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Fintype.prod_boole]
  change
    ((if ∀ e : data.incidence.Edge,
        data.incidence.edgeForm e = .emptyEnd → ‖(original.1 e).1‖ ≤ 1
      then (1 : ℝ≥0∞) else 0) *
      (if original.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          ∀ e : data.incidence.Edge, ‖(original.1 e).2‖ ≤ L
        then 1 else 0)) =
    ((if (states c).2 ∈
          definition73RealAssociatedTimeDomain (componentRestrictionData data wf {c}).layers tau ∧
          ∀ e : (componentRestrictionData data wf {c}).incidence.Edge,
            ‖((states c).1 e).2‖ ≤ L
        then 1 else 0) *
      (if ∀ other : spectators data c,
          ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
            ‖((states other.1).1 e).1‖ ≤ 1 ∧ ‖((states other.1).1 e).2‖ ≤ L
        then 1 else 0))
  simp only [positions, caps, ← times, boxes]
  by_cases t : (states c).2 ∈
      definition73RealAssociatedTimeDomain (componentRestrictionData data wf {c}).layers tau <;>
    by_cases a : ∀ e : (componentRestrictionData data wf {c}).incidence.Edge,
      ‖((states c).1 e).2‖ ≤ L <;>
    by_cases x : ∀ other : spectators data c,
      ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
        ‖((states other.1).1 e).1‖ ≤ 1 <;>
    by_cases v : ∀ other : spectators data c,
      ∀ e : (componentRestrictionData data wf {other.1}).incidence.Edge,
        ‖((states other.1).1 e).2‖ ≤ L <;>
    simp only [t, a, x, v, forall_true_iff, and_self, and_false, false_and,
      ite_false, zero_mul, mul_zero]

private theorem spectator_box_integral
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (other : spectators data (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n))
    (d : ℕ) (epsilon L : ℝ) :
    (∫⁻ state, partBoxTest (componentRestrictionData data wf {other.1}) d L state
      ∂normalizedComponentSource data wf d epsilon other.1) = emptyBoxMass d epsilon L := by
  let part := componentRestrictionData data wf {other.1}
  obtain ⟨edge, only, empty, _zero⟩ := spectator_geometry data wf n allAtoms other.1 other.2
  have box : {s : Definition73AllEdgeRealAssociatedVariables d part.incidence |
      ∀ e : part.incidence.Edge, ‖(s.1 e).1‖ ≤ 1 ∧ ‖(s.1 e).2‖ ≤ L} =
      phaseBoxStateSet part d edge 0 1 L := by
    ext s
    simp only [phaseBoxStateSet, Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, Set.mem_ofPred_eq]
    exact ⟨fun h => h edge, fun h e => by simpa only [only e] using h⟩
  rw [partBoxTest, box, lintegral_indicator_const
    (measurableSet_phaseBoxStateSet part d edge 0 1 L), one_mul]
  exact normalized_actualSource_phase_box_mass part (canonicalRestrictionWellFormed wf {other.1})
    edge only empty d epsilon 0 1 L

private theorem atomic_integral_factor
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (d : ℕ) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth) (L : ℝ)
    (f : partState data wf d
      (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n) → ℝ≥0∞)
    (measurableF : Measurable f) :
    let c := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
    let r := canonicalComponentRestrictionRealization wf {c}
    (∫⁻ s, f (r.pullbackAllEdgeRealAssociatedState s) * emptyPositionTest data d s *
      q1217ActualClockCapUnit data d tau L s ∂normalizedActualSource data wf d epsilon) =
      emptyBoxMass d epsilon L ^ Fintype.card
        {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} *
      (∫⁻ s, f s * q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L s
        ∂normalizedComponentSource data wf d epsilon c) := by
  intro c r
  letI : ∀ other : data.incidence.MoleculeComponent,
      SigmaFinite (normalizedComponentSource data wf d epsilon other) := fun other =>
    sigmaFinite_normalizedActualSource (componentRestrictionData data wf {other})
      (canonicalRestrictionWellFormed wf {other}) d epsilon
  let chart := (componentStateChart data wf d).trans (pairRestChart data wf c d)
  have preserving : MeasurePreserving chart
      (normalizedActualSource data wf d epsilon)
      ((Measure.pi (fun other : spectators data c =>
        normalizedComponentSource data wf d epsilon other.1)).prod
          (normalizedComponentSource data wf d epsilon c)) :=
    (measurePreserving_pairRestChart data wf c d epsilon).comp
      (measurePreserving_componentStateChart data wf full d epsilon positive)
  have factor (z : spectatorStates data wf c d × partState data wf d c) :
      f (r.pullbackAllEdgeRealAssociatedState (chart.symm z)) *
        emptyPositionTest data d (chart.symm z) *
        q1217ActualClockCapUnit data d tau L (chart.symm z) =
      (∏ other : spectators data c,
        partBoxTest (componentRestrictionData data wf {other.1}) d L (z.1 other)) *
        (f z.2 * q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L z.2) := by
    have product := clock_empty_product data wf n allAtoms d tau L
      ((pairRestChart data wf c d).symm z)
    have atomic := componentStateChart_inverse_read data wf d
      ((pairRestChart data wf c d).symm z) c
    change emptyPositionTest data d (chart.symm z) *
        q1217ActualClockCapUnit data d tau L (chart.symm z) =
      q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L
        ((pairRestChart data wf c d).symm z c) *
        ∏ other : spectators data c,
          partBoxTest (componentRestrictionData data wf {other.1}) d L
            ((pairRestChart data wf c d).symm z other.1) at product
    change r.pullbackAllEdgeRealAssociatedState (chart.symm z) =
      (pairRestChart data wf c d).symm z c at atomic
    rw [pairRestChart_symm_pair data wf c d z] at atomic product
    simp_rw [pairRestChart_symm_spectator data wf c d z] at product
    rw [mul_assoc]
    rw [show r.pullbackAllEdgeRealAssociatedState (chart.symm z) = z.2 from atomic, product]
    ac_rfl
  have restMeasurable : Measurable (fun z : spectatorStates data wf c d =>
      ∏ other : spectators data c,
        partBoxTest (componentRestrictionData data wf {other.1}) d L (z other)) :=
    Finset.measurable_prod Finset.univ fun other _ =>
      (measurable_partBoxTest _ d L).comp (measurable_pi_apply other)
  have restMass : (∫⁻ z : spectatorStates data wf c d,
      ∏ other : spectators data c,
        partBoxTest (componentRestrictionData data wf {other.1}) d L (z other)
      ∂Measure.pi (fun other : spectators data c =>
        normalizedComponentSource data wf d epsilon other.1)) =
      emptyBoxMass d epsilon L ^ Fintype.card
        {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} := by
    rw [FinitePiDensity.lintegral_pi_prod]
    · simp_rw [spectator_box_integral data wf n allAtoms _ d epsilon L]
      rw [Finset.prod_const, Finset.card_univ,
        ← Fintype.card_congr (emptySpectatorEquiv data wf n allAtoms)]
    · intro other; exact measurable_partBoxTest _ d L
  calc
    _ = ∫⁻ z : spectatorStates data wf c d × partState data wf d c,
        (∏ other : spectators data c,
          partBoxTest (componentRestrictionData data wf {other.1}) d L (z.1 other)) *
          (f z.2 * q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L z.2)
        ∂(Measure.pi (fun other : spectators data c =>
          normalizedComponentSource data wf d epsilon other.1)).prod
            (normalizedComponentSource data wf d epsilon c) := by
      rw [← preserving.lintegral_comp_emb chart.measurableEmbedding]
      apply lintegral_congr
      intro s
      simpa only [MeasurableEquiv.symm_apply_apply] using factor (chart s)
    _ = _ := by
      rw [lintegral_prod_mul
        (f := fun z : spectatorStates data wf c d =>
          ∏ other : spectators data c,
            partBoxTest (componentRestrictionData data wf {other.1}) d L (z other))
        (g := fun p : partState data wf d c =>
          f p * q1217ActualClockCapUnit (componentRestrictionData data wf {c}) d tau L p)
        restMeasurable.aemeasurable
        (measurableF.mul (measurable_clock_cap_unit _ d tau L)).aemeasurable, restMass]

private theorem actual_free_whole_fortyFour
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsFortyFour Finset.univ A) :
    (generalCutOutputData data wf A true).incidence.PieceIsFortyFour
      Finset.univ Finset.univ := by
  let F := generalCutOutputData data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have image : (Finset.univ.image decode : Finset data.incidence.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact of_decide_eq_true (atoms b).property
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  obtain ⟨x, y, different, carrier, bond, firstDegree, secondDegree⟩ := shape
  have xMember : x ∈ A := carrier.symm ▸ (by simp)
  have yMember : y ∈ A := carrier.symm ▸ (by simp)
  let a : F.incidence.Atom := atoms.symm ⟨x, decide_eq_true xMember⟩
  let b : F.incidence.Atom := atoms.symm ⟨y, decide_eq_true yMember⟩
  have firstRead : decode a = x := congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : decode b = y := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeDifferent : a ≠ b := fun equal =>
    different (firstRead.symm.trans ((congrArg decode equal).trans secondRead))
  have nativeCarrier : (Finset.univ : Finset F.incidence.Atom) = {a, b} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, firstRead, secondRead]
    exact carrier
  have nativeBond : F.incidence.PieceBondBetween Finset.univ Finset.univ a b := by
    have lifted := (q1217_actual_free_piece_bond_iff data wf A ∅
      (Finset.empty_subset A) Finset.univ a b (Finset.mem_univ _)
      (Finset.mem_univ _) nativeDifferent).mpr
        (by
          change data.incidence.PieceBondBetween (Finset.univ \ ∅)
            (Finset.univ.image decode) (decode a) (decode b)
          rw [Finset.sdiff_empty, image, firstRead, secondRead]
          exact bond)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using lifted
  refine ⟨a, b, nativeDifferent, nativeCarrier, nativeBond, ?_, ?_⟩
  · have degree := q1217_actual_native_free_whole_degree data wf regular A a
    change F.incidence.pieceDegree Finset.univ Finset.univ a =
      data.incidence.pieceDegree Finset.univ A (decode a) at degree
    rw [firstRead] at degree
    exact degree.trans firstDegree
  · have degree := q1217_actual_native_free_whole_degree data wf regular A b
    change F.incidence.pieceDegree Finset.univ Finset.univ b =
      data.incidence.pieceDegree Finset.univ A (decode b) at degree
    rw [secondRead] at degree
    exact degree.trans secondDegree

private theorem pair_atom_bond_incidence
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (form : data.incidence.edgeForm bond = .bond) :
    ∀ atom : data.incidence.Atom, ∃ side,
      data.incidence.EdgeAtAtomOnSide atom side bond := by
  obtain ⟨first, second, _different, allAtoms, _pairBond, _firstDegree, _secondDegree⟩ := shape
  let certified : data.incidence.BondEdge := ⟨bond, form⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive : ∀ atom : data.incidence.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset data.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have firstIncident : ∃ side, data.incidence.EdgeAtAtomOnSide first side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
      · exact False.elim (different (parent.trans child.symm))
  have secondIncident : ∃ side, data.incidence.EdgeAtAtomOnSide second side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact False.elim (different (parent.trans child.symm))
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
  intro atom
  rcases exhaustive atom with same | same
  · exact same.symm ▸ firstIncident
  · exact same.symm ▸ secondIncident

private theorem whole_pair_all_atoms_owner
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (n a : data.incidence.Atom) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n := by
  have wholeShape := shape
  obtain ⟨_x, _y, _different, _carrier, bond, _firstDegree, _secondDegree⟩ := shape
  obtain ⟨p, _q, _first, _second, pBond, _qBond, _sees, _other⟩ := bond
  have form : data.incidence.edgeForm (data.incidence.portEdge p) = .bond :=
    (data.incidence.piecePortForm_of_inside (data.incidence.segmentIntact_univ _)
      (data.incidence.segmentIntact_univ _)).symm.trans pBond
  obtain ⟨side, incident⟩ := pair_atom_bond_incidence data wf wholeShape _ form a
  obtain ⟨otherSide, otherIncident⟩ := pair_atom_bond_incidence data wf wholeShape _ form n
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts a side _ incident).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts n otherSide _ otherIncident)

private def freeEdgeRead
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge) : data.incidence.Edge :=
  (generalCutOutputOriginalStarSumEquiv data wf A (Sum.inl
    ((definition73FullStarEdgeEquiv
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full)).symm edge))).val

private theorem freeReader_phase
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (A : Finset data.incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf A true).incidence.Edge) :
    (freeReader data wf A d state).1 edge = state.1 (freeEdgeRead data wf full A edge) := by
  let star : Definition73StarEdge (generalCutOutputData data wf A true).incidence :=
    (definition73FullStarEdgeEquiv
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full)).symm edge
  have read := generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic A d state.1
    (generalCutOutputStarSumEquiv data wf A (Sum.inl star))
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
      (generalCutOutputEdgeEquiv data wf A true star.val).val =
    state.1 (generalCutOutputOriginalStarSumEquiv data wf A (Sum.inl star)).val at read
  have starVal : star.val = edge := rfl
  rw [starVal] at read
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
    (generalCutOutputEdgeEquiv data wf A true edge).val = _
  exact read

private theorem freeEdgeRead_nonempty
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge)
    (nonempty : (generalCutOutputData data wf A true).incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.edgeForm (freeEdgeRead data wf full A edge) ≠ .emptyEnd :=
  (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wf A (Sum.inl
    ((definition73FullStarEdgeEquiv
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full)).symm edge))).mp nonempty

private theorem atomic_edge_nonempty
    (data : MoleculeData) (wf : data.WellFormed) (n : data.incidence.Atom)
    (edge : (componentRestrictionData data wf
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n}).incidence.Edge) :
    data.incidence.edgeForm
      ((canonicalComponentRestrictionRealization wf
        {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n}).edgeEquiv.symm edge).1 ≠
        .emptyEnd := by
  let r := canonicalComponentRestrictionRealization wf
    {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n}
  let original := r.edgeEquiv.symm edge
  have owner : data.incidence.moleculeComponentOfEdge original.1 =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n := by
    simpa only [data.mem_edgesInMoleculeComponents_iff, MoleculeData.EdgeInMoleculeComponents,
      Finset.mem_singleton] using original.2
  intro empty
  exact empty_edge_owner_ne data wf n original.1 empty owner

private def atomicFreeReader
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (A : Finset data.incidence.Atom)
    (h : (generalCutOutputData data wf A true).incidence.Atom) (d : ℕ) :
    partState data wf d (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n) →
      partState (generalCutOutputData data wf A true)
        (generalCutOutputData_wellFormed data wf A true) d
        ((generalCutOutputData data wf A true).incidence.moleculeComponentOfAtom
          (generalCutOutputData_wellFormed data wf A true).atomsHaveTwoBottomPorts h) := by
  let H := generalCutOutputData data wf A true
  let hw := generalCutOutputData_wellFormed data wf A true
  let c := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
  let ch := H.incidence.moleculeComponentOfAtom hw.atomsHaveTwoBottomPorts h
  let r := canonicalComponentRestrictionRealization wf {c}
  let rh := canonicalComponentRestrictionRealization hw {ch}
  let edgeMap := fun e : (componentRestrictionData H hw {ch}).incidence.Edge =>
    let original := (rh.edgeEquiv.symm e).1
    let decoded := freeEdgeRead data wf full A original
    let nonempty := atomic_edge_nonempty H hw h e
    let owner := nonempty_edge_owner data wf n allAtoms decoded
      (freeEdgeRead_nonempty data wf full A original nonempty)
    r.edgeEquiv ⟨decoded, (data.mem_edgesInMoleculeComponents_iff {c} decoded).mpr
      (Finset.mem_singleton.mpr owner)⟩
  let atomMap := fun a : (componentRestrictionData H hw {ch}).incidence.Atom =>
    let decoded := (generalCutOutputAtomEquiv data wf A true (rh.atomEquiv.symm a).1).val
    r.atomEquiv ⟨decoded, atom_member_of_owner data wf c decoded (allAtoms decoded)⟩
  exact fun state => (fun e => state.1 (edgeMap e), fun a => state.2 (atomMap a))

private theorem measurable_atomicFreeReader
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (A : Finset data.incidence.Atom)
    (h : (generalCutOutputData data wf A true).incidence.Atom) (d : ℕ) :
    Measurable (atomicFreeReader data wf full n allAtoms A h d) := by
  unfold atomicFreeReader
  exact (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

private theorem atomicFreeReader_square
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (n : data.incidence.Atom)
    (allAtoms : ∀ a : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n)
    (A : Finset data.incidence.Atom)
    (h : (generalCutOutputData data wf A true).incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let H := generalCutOutputData data wf A true
    let hw := generalCutOutputData_wellFormed data wf A true
    let c := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
    let ch := H.incidence.moleculeComponentOfAtom hw.atomsHaveTwoBottomPorts h
    (canonicalComponentRestrictionRealization hw {ch}).pullbackAllEdgeRealAssociatedState
        (freeReader data wf A d state) =
      atomicFreeReader data wf full n allAtoms A h d
        ((canonicalComponentRestrictionRealization wf {c}).pullbackAllEdgeRealAssociatedState state) := by
  intro H hw c ch
  let r := canonicalComponentRestrictionRealization wf {c}
  let rh := canonicalComponentRestrictionRealization hw {ch}
  apply Prod.ext
  · funext edge
    let original := (rh.edgeEquiv.symm edge).val
    let decoded := freeEdgeRead data wf full A original
    have nonempty := atomic_edge_nonempty H hw h edge
    have owner := nonempty_edge_owner data wf n allAtoms decoded
      (freeEdgeRead_nonempty data wf full A original nonempty)
    let retained : ComponentRestrictionEdge data {c} :=
      ⟨decoded, (data.mem_edgesInMoleculeComponents_iff {c} decoded).mpr
        (Finset.mem_singleton.mpr owner)⟩
    change (freeReader data wf A d state).1 original =
      state.1 (r.edgeEquiv.symm (r.edgeEquiv retained)).val
    rw [r.edgeEquiv.symm_apply_apply]
    exact freeReader_phase data wf full A d state original
  · funext atom
    let original := (rh.atomEquiv.symm atom).val
    let decoded := (generalCutOutputAtomEquiv data wf A true original).val
    let retained : ComponentRestrictionAtom data {c} :=
      ⟨decoded, atom_member_of_owner data wf c decoded (allAtoms decoded)⟩
    change (freeReader data wf A d state).2 original =
      state.2 (r.atomEquiv.symm (r.atomEquiv retained)).val
    rw [r.atomEquiv.symm_apply_apply]
    exact (generalCutOutputState_time data wf A true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state) original).trans
        (generalCutOriginalState_time wf.linePathWellFormed wf.parentAcyclic A state decoded)

private theorem freeReader_empty
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {e : (generalCutOutputData data wf A true).incidence.Edge //
      (generalCutOutputData data wf A true).incidence.edgeForm e = .emptyEnd}) :
    (freeReader data wf A d state).1 edge.val =
      state.1 (freeCutEmptyOriginalEquiv data wf A edge).val := by
  let star : Definition73StarEdge (generalCutOutputData data wf A true).incidence :=
    ⟨edge.val, (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr edge.property))⟩
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
    (generalCutOutputStarSumEquiv data wf A (Sum.inl star)).val =
      state.1 (generalCutOutputOriginalStarSumEquiv data wf A (Sum.inl star)).val
  exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic A d state.1 _

private theorem emptyPositionTest_freeReader
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    emptyPositionTest (generalCutOutputData data wf A true) d (freeReader data wf A d state) =
      emptyPositionTest data d state := by
  have iff : (∀ e : (generalCutOutputData data wf A true).incidence.Edge,
      (generalCutOutputData data wf A true).incidence.edgeForm e = .emptyEnd →
        ‖((freeReader data wf A d state).1 e).1‖ ≤ 1) ↔
      ∀ e : data.incidence.Edge, data.incidence.edgeForm e = .emptyEnd → ‖(state.1 e).1‖ ≤ 1 := by
    constructor
    · intro boxed e empty
      let old : {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} := ⟨e, empty⟩
      let native := (freeCutEmptyOriginalEquiv data wf A).symm old
      have result := boxed native.1 native.2
      rw [freeReader_empty data wf A d state native] at result
      change ‖(state.1 ((freeCutEmptyOriginalEquiv data wf A)
        ((freeCutEmptyOriginalEquiv data wf A).symm old)).val).1‖ ≤ 1 at result
      rw [(freeCutEmptyOriginalEquiv data wf A).apply_symm_apply] at result
      exact result
    · intro boxed e empty
      rw [freeReader_empty data wf A d state ⟨e, empty⟩]
      exact boxed _ (freeCutEmptyOriginalEquiv data wf A ⟨e, empty⟩).property
  simp only [emptyPositionTest, Set.indicator_apply, Set.mem_ofPred_eq, iff]

private theorem emptyBoxMass_ne_zero
    (d : ℕ) (epsilon L : ℝ) (positive : 0 < epsilon) (capPositive : 0 < L) :
    emptyBoxMass d epsilon L ≠ 0 := by
  have factor : 0 < (epsilon ^ (d - 1))⁻¹ := inv_pos.mpr (pow_pos positive _)
  have positions : 0 < (volume : Measure (Position d)) (Metric.closedBall 0 1) :=
    Metric.measure_closedBall_pos volume 0 (by norm_num)
  have velocities : 0 < (volume : Measure (Velocity d)) (Metric.closedBall 0 L) :=
    Metric.measure_closedBall_pos volume 0 capPositive
  exact mul_ne_zero (mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr factor)) positions.ne')
    velocities.ne'

private theorem emptyBoxMass_ne_top (d : ℕ) (epsilon L : ℝ) :
    emptyBoxMass d epsilon L ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
    measure_closedBall_lt_top.ne

/-- The SAME selected original component and its SAME once-cut head have
an atomic reader and an exact arbitrary-head-weight normal-tail budget.
The common ALL EMPTY source factor is produced from the genuine source
charts and cancelled using its derived positive finite closed-ball mass.
The structural tally/head/tail inputs are exactly the conclusions of the
selected-component normal-tally producer; no target measure law or budget
is assumed. The native paid count is chosen once before every weight. -/
theorem q1217_actual_choice_one_atomic_normal_tail_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (data.layers.atomsAt layer))
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) :
    let A := data.incidence.componentOfClass (data.layers.atomsAt layer) component
    let F := generalCutOutputData data wf A true
    let fw := generalCutOutputData_wellFormed data wf A true
    ∀ (T : F.incidence.proposition1217Tally) (n n' : F.incidence.Atom),
      T.steps.head? = some (Finset.univ, {n, n'}) →
      F.incidence.PieceIsFortyFour Finset.univ {n, n'} →
      T.fourCount = 0 →
      (∀ sa : Finset F.incidence.Atom × Finset F.incidence.Atom, sa ∈ T.steps.tail →
        F.incidence.PieceIsTwo sa.1 sa.2 ∨
        F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (tau : PositiveLayerWidth) (L : ℝ), 0 < L →
      let H := generalCutOutputData F fw {n, n'} true
      let hw := generalCutOutputData_wellFormed F fw {n, n'} true
      let hn := (generalCutOutputAtomEquiv F fw {n, n'} true).symm
        ⟨n, decide_eq_true (by simp : n ∈ ({n, n'} : Finset F.incidence.Atom))⟩
      let cF := F.incidence.moleculeComponentOfAtom fw.atomsHaveTwoBottomPorts n
      let cH := H.incidence.moleculeComponentOfAtom hw.atomsHaveTwoBottomPorts hn
      let B := componentRestrictionData F fw {cF}
      let Phead := componentRestrictionData H hw {cH}
      let rB := canonicalComponentRestrictionRealization fw {cF}
      let rP := canonicalComponentRestrictionRealization hw {cH}
      ∃ read : Definition73AllEdgeRealAssociatedVariables d B.incidence →
          Definition73AllEdgeRealAssociatedVariables d Phead.incidence,
        Measurable read ∧
        (∀ s : Definition73AllEdgeRealAssociatedVariables d F.incidence,
          rP.pullbackAllEdgeRealAssociatedState (freeReader F fw {n, n'} d s) =
            read (rB.pullbackAllEdgeRealAssociatedState s)) ∧
        (∀ (s : Definition73AllEdgeRealAssociatedVariables d F.incidence)
          (e : {e : H.incidence.Edge // H.incidence.edgeForm e = .emptyEnd}),
          (freeReader F fw {n, n'} d s).1 e.val =
            s.1 (freeCutEmptyOriginalEquiv F fw {n, n'} e).val) ∧
        ∃ paid : ℕ, paid ≤ F.incidence.atomCount ∧
          ∀ w : Definition73AllEdgeRealAssociatedVariables d Phead.incidence → ℝ≥0∞,
            Measurable w →
            (∫⁻ b, w (read b) * q1217ActualClockCapUnit B d tau L b
              ∂normalizedActualSource B (canonicalRestrictionWellFormed fw {cF}) d epsilon) ≤
              (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
                collisionSphereMeasure d Set.univ *
                  volume (Metric.closedBall (0 : Velocity d) L)) ^ paid *
              (∫⁻ p, w p * q1217ActualClockCapUnit Phead d tau L p
                ∂normalizedActualSource Phead (canonicalRestrictionWellFormed hw {cH}) d epsilon) := by
  intro A F fw T n n' head headShape four normal d dimension epsilon positive tau L capPositive
    H hw hn cF cH B Phead rB rP
  have fFull : F.IsFull := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have fRegular : F.incidence.IsRegular := generalCutOutputData_isRegular data wf A regular true
  have fNoTwo : F.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments data wf noTwo A true
  have allF : ∀ a : F.incidence.Atom,
      F.incidence.moleculeComponentOfAtom fw.atomsHaveTwoBottomPorts a = cF :=
    selected_all_atoms_owner data wf layer component n
  have hShape : H.incidence.PieceIsFortyFour Finset.univ Finset.univ :=
    actual_free_whole_fortyFour F fw fRegular {n, n'} headShape
  have allH : ∀ a : H.incidence.Atom,
      H.incidence.moleculeComponentOfAtom hw.atomsHaveTwoBottomPorts a = cH :=
    whole_pair_all_atoms_owner H hw hShape hn
  have hFull : H.IsFull := ActualGeneralFreeFullness.generalCutOutput_free_isFull F fw {n, n'} fFull
  let read := atomicFreeReader F fw fFull n allF {n, n'} hn d
  have readMeasurable : Measurable read :=
    measurable_atomicFreeReader F fw fFull n allF {n, n'} hn d
  have square (s : Definition73AllEdgeRealAssociatedVariables d F.incidence) :
      rP.pullbackAllEdgeRealAssociatedState (freeReader F fw {n, n'} d s) =
        read (rB.pullbackAllEdgeRealAssociatedState s) :=
    atomicFreeReader_square F fw fFull n allF {n, n'} hn d s
  have preservingP : Measurable (rP.pullbackAllEdgeRealAssociatedState (d := d)) := by
    exact (measurable_pi_apply cH).comp (componentStateChart H hw d).measurable
  obtain ⟨paid, paidLe, budget⟩ := q1217_actual_choice_one_normal_tail_original_head_budget
    F fw fRegular fFull fNoTwo T n n' head headShape four normal dimension positive tau L
      capPositive.le
  refine ⟨read, readMeasurable, square, freeReader_empty F fw {n, n'} d, paid, paidLe, ?_⟩
  intro w measurableW
  let W : Definition73AllEdgeRealAssociatedVariables d H.incidence → ℝ≥0∞ :=
    fun s => w (rP.pullbackAllEdgeRealAssociatedState s) * emptyPositionTest H d s
  have measurableWeight : Measurable W :=
    (measurableW.comp preservingP).mul (measurable_emptyPositionTest H d)
  have estimate := budget W measurableWeight
  have leftFactor := atomic_integral_factor F fw fFull n allF d epsilon positive tau L
    (fun b => w (read b)) (measurableW.comp readMeasurable)
  have rightFactor := atomic_integral_factor H hw hFull hn allH d epsilon positive tau L w measurableW
  have leftEq :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d F.incidence epsilon) *
        (∫⁻ s, W (freeReader F fw {n, n'} d s) * q1217ActualClockCapUnit F d tau L s
          ∂actualSource F fw d epsilon) =
      emptyBoxMass d epsilon L ^ Fintype.card
        {e : F.incidence.Edge // F.incidence.edgeForm e = .emptyEnd} *
        (∫⁻ b, w (read b) * q1217ActualClockCapUnit B d tau L b
          ∂normalizedActualSource B (canonicalRestrictionWellFormed fw {cF}) d epsilon) := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    change (∫⁻ s, W (freeReader F fw {n, n'} d s) * q1217ActualClockCapUnit F d tau L s
      ∂normalizedActualSource F fw d epsilon) = _
    convert leftFactor using 1
    congr 1
    funext s
    change w (rP.pullbackAllEdgeRealAssociatedState (freeReader F fw {n, n'} d s)) *
        emptyPositionTest H d (freeReader F fw {n, n'} d s) *
        q1217ActualClockCapUnit F d tau L s =
      w (read (rB.pullbackAllEdgeRealAssociatedState s)) * emptyPositionTest F d s *
        q1217ActualClockCapUnit F d tau L s
    rw [square s, emptyPositionTest_freeReader F fw {n, n'} d s]
  have rightEq :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d H.incidence epsilon) *
        (∫⁻ s, W s * q1217ActualClockCapUnit H d tau L s ∂actualSource H hw d epsilon) =
      emptyBoxMass d epsilon L ^ Fintype.card
        {e : H.incidence.Edge // H.incidence.edgeForm e = .emptyEnd} *
        (∫⁻ p, w p * q1217ActualClockCapUnit Phead d tau L p
          ∂normalizedActualSource Phead (canonicalRestrictionWellFormed hw {cH}) d epsilon) := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact rightFactor
  have emptyCount : Fintype.card {e : H.incidence.Edge // H.incidence.edgeForm e = .emptyEnd} =
      Fintype.card {e : F.incidence.Edge // F.incidence.edgeForm e = .emptyEnd} :=
    Fintype.card_congr (freeCutEmptyOriginalEquiv F fw {n, n'})
  rw [leftEq, rightEq, emptyCount] at estimate
  let m : ℝ≥0∞ := emptyBoxMass d epsilon L ^ Fintype.card
    {e : F.incidence.Edge // F.incidence.edgeForm e = .emptyEnd}
  have nonzero : m ≠ 0 := pow_ne_zero _ (emptyBoxMass_ne_zero d epsilon L positive capPositive)
  have finite : m ≠ ∞ := ENNReal.pow_ne_top (emptyBoxMass_ne_top d epsilon L)
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)
  let leftIntegral : ℝ≥0∞ := ∫⁻ b,
    w (read b) * q1217ActualClockCapUnit B d tau L b
      ∂normalizedActualSource B (canonicalRestrictionWellFormed fw {cF}) d epsilon
  let rightIntegral : ℝ≥0∞ := ∫⁻ p,
    w p * q1217ActualClockCapUnit Phead d tau L p
      ∂normalizedActualSource Phead (canonicalRestrictionWellFormed hw {cH}) d epsilon
  have cancelledEstimate : m * leftIntegral ≤ m * (C ^ paid * rightIntegral) := by
    change m * leftIntegral ≤ C ^ paid * (m * rightIntegral) at estimate
    calc
      m * leftIntegral ≤ C ^ paid * (m * rightIntegral) := estimate
      _ = m * (C ^ paid * rightIntegral) := by ac_rfl
  exact (ENNReal.mul_le_mul_iff_right nonzero finite).mp cancelledEstimate

end
end Boltzmann.HardSphere
