module

public import Boltzmann.Estimates.Section92ActualCellSymmetrization
public import Boltzmann.Estimates.Prop97PerLeafCoreAdapter

/-!
# The symmetrized Proposition 9.7 Output

Locked arXiv:2408.07818v3: Definition 9.4 (normal, bad and good elementary
molecules, printed pp. 83–84), its author-corrected initial-gain branch,
Proposition 9.7 and (9.51) (p. 79), Definition 7.3 (p. 64) and the Section 9.2
payment of the initial-link gains of the empty ends (pp. 85–90).

`Section92ActualCellSymmetrization` replaces the splitting cells of a word by
their preimages under the substitution of the empty-end phases of the source by
a donor's. Here the donor is a point of the support (`canonicalDonor`), and the
Output fields are transferred to the symmetrized word.

## What is proved

* `ContextDominates ctx ctx'`: same `ε`, links and layers, and every state of
  `ctx'.restriction` has a state of `ctx.restriction` with the same clocks and
  the same phase at every port edge. Every Definition 9.4 reader reads only
  port edges (ends and bonds at atoms), atom clocks, links and layers, so
  `ContextDominates.isGood` (and the five clauses), `componentIsGood`,
  `componentIsGoodThree` transfer from `ctx` to `ctx'`, `componentIsNormal`
  transfers from `ctx'` to `ctx`, `componentIsGoodEmptyEnd_iff_of_links` (links
  only) and `classified_transfer` (good/normal/bad from `ctx` to `ctx'`).
* Support: `linkValue_pos` (both families, `0 < ε`), `bottomWeight_graft_ne_zero`,
  `originalPlusQ_symmSource_ne_zero`, `mem_regularContactStateSet_of_portAgree`,
  and **`symmSource_mem_support`**: for `0 < ε`, a donor in the support keeps the
  support stable. `canonicalDonor input` (a support point when the support is
  nonempty) and `canonicalDonor_mem`.
* `goodnessContext_dominates`: the goodness context of a leaf of the symmetrized
  word is dominated by the one of the corresponding leaf;
  `restriction_symmWord_subset`: a restriction state, with the empty-end images
  grafted from the transported donor, lies in the original restriction.
* Leafwise transfers along `symmLeafEquiv`: `classified_symmWord`,
  `goodComponentCount_le_symmWord`, `goodEmptyCount_symmWord`,
  `goodCount_le_symmWord`, `badCount_symmWord`, `nineFiftyOne_symmWord`,
  `gainPaidOnce_symmWord`.
* `Output.symmetrize hε output`, `PerLeafCore.symmetrize hε output` (the same
  Output with the symmetrized word), their leaf equivalences
  `Output.symmetrizeLeafEquiv`, `PerLeafCore.symmetrizeLeafEquiv`
  (`Leaf (output.symmetrize hε).word ≃ Leaf output.word`, targets definitionally
  equal), `Output.symmetrize_toPerLeafCore`, and for the normalized `F^err`
  Output `Proposition97NormalizedError.Output.symmetrize` (its (9.51) with the
  loss `cStar · rootCard` transfers by the same count),
  `Proposition97NormalizedError.Output.symmetrize_toPerLeafCore`.

## Nonclaims

`0 < ε` is used (the link factors are positive only then). No integral or
measure statement is made; nothing is claimed for states outside the support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCellSymmetrization

open Classical MeasureTheory
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## 1. Dominated goodness contexts -/

section Dominates

variable {d : ℕ} {M : RawIncidence}

/-- **`ctx'` is dominated by `ctx`**: the same `ε`, links and layers, and every
state of the restriction of `ctx'` has a state of the restriction of `ctx` with
the same clocks and the same phase at every port edge. -/
structure ContextDominates (ctx ctx' : GoodnessContext d M) : Prop where
  epsilon_eq : ctx'.epsilon = ctx.epsilon
  links_eq : ctx'.links = ctx.links
  layers_eq : ctx'.layers = ctx.layers
  restriction : ∀ z' ∈ ctx'.restriction, ∃ z ∈ ctx.restriction, PortAgree M z z'

namespace ContextDominates

variable {ctx ctx' : GoodnessContext d M}

theorem positionsNear (h : ContextDominates ctx ctx') {p q : M.Port}
    (near : ctx.PositionsNear (M.portEdge p) (M.portEdge q)) :
    ctx'.PositionsNear (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := near z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem positionsFar (h : ContextDominates ctx ctx') {p q : M.Port}
    (far : ctx.PositionsFar (M.portEdge p) (M.portEdge q)) :
    ctx'.PositionsFar (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := far z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem velocitiesNear (h : ContextDominates ctx ctx') {p q : M.Port}
    (near : ctx.VelocitiesNear (M.portEdge p) (M.portEdge q)) :
    ctx'.VelocitiesNear (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := near z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem velocitiesNearWeak (h : ContextDominates ctx ctx') {p q : M.Port}
    (near : ctx.VelocitiesNearWeak (M.portEdge p) (M.portEdge q)) :
    ctx'.VelocitiesNearWeak (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := near z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem velocitiesFar (h : ContextDominates ctx ctx') {p q : M.Port}
    (far : ctx.VelocitiesFar (M.portEdge p) (M.portEdge q)) :
    ctx'.VelocitiesFar (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := far z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem velocitiesFarStrong (h : ContextDominates ctx ctx') {p q : M.Port}
    (far : ctx.VelocitiesFarStrong (M.portEdge p) (M.portEdge q)) :
    ctx'.VelocitiesFarStrong (M.portEdge p) (M.portEdge q) := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := far z hz
  rw [agree.2 p, agree.2 q] at bound
  rw [h.epsilon_eq]
  exact bound

theorem timesNear (h : ContextDominates ctx ctx') {n n' : M.Atom} (near : ctx.TimesNear n n') :
    ctx'.TimesNear n n' := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := near z hz
  rw [agree.1] at bound
  rw [h.epsilon_eq]
  exact bound

theorem timesFar (h : ContextDominates ctx ctx') {n n' : M.Atom} (far : ctx.TimesFar n n') :
    ctx'.TimesFar n n' := by
  intro z' hz'
  obtain ⟨z, hz, agree⟩ := h.restriction z' hz'
  have bound := far z hz
  rw [agree.1] at bound
  rw [h.epsilon_eq]
  exact bound

theorem linksEdges (h : ContextDominates ctx ctx') {e e' : M.Edge}
    (linked : LinksEdges ctx.links e e') : LinksEdges ctx'.links e e' := by
  rw [h.links_eq]
  exact linked

/-- Definition 9.4(3a) transfers. -/
theorem isGoodThree (h : ContextDominates ctx ctx') {earlier : M.CutMolecule}
    {X : M.CutComponent} (good : ctx.IsGoodThree earlier X) : ctx'.IsGoodThree earlier X := by
  obtain ⟨three, n, atoms, e1, fixed, at1, rest⟩ := good
  refine ⟨three, n, atoms, e1, fixed, at1, ?_⟩
  rcases rest with ⟨n', e', live, near⟩ | ⟨ei, ej, pair, near⟩
  · refine Or.inl ⟨n', e', live, ?_⟩
    rcases near with times | ⟨e, free, atE, serial, close⟩
    · exact Or.inl (h.timesNear times)
    · refine Or.inr ⟨e, free, atE, serial, ?_⟩
      rcases close with position | link
      · exact Or.inl (h.positionsNear position)
      · exact Or.inr (h.linksEdges link)
  · refine Or.inr ⟨ei, ej, pair, ?_⟩
    rcases near with velocity | position | link
    · exact Or.inl (h.velocitiesNear velocity)
    · exact Or.inr (Or.inl (h.positionsNear position))
    · exact Or.inr (Or.inr (h.linksEdges link))

/-- Definition 9.4(3b) transfers. -/
theorem isGoodThirtyThreeA (h : ContextDominates ctx ctx') {X : M.CutComponent}
    (good : ctx.IsGoodThirtyThreeA X) : ctx'.IsGoodThirtyThreeA X := by
  obtain ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, at1, fixed7, at7, far⟩ := good
  refine ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, at1, fixed7, at7, ?_⟩
  rcases far with position | velocity | times | layer
  · exact Or.inl (h.positionsFar position)
  · exact Or.inr (Or.inl (h.velocitiesFarStrong velocity))
  · exact Or.inr (Or.inr (Or.inl (h.timesFar times)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [h.layers_eq]
    exact layer

/-- Definition 9.4(3c) transfers. -/
theorem isGoodThirtyThreeB (h : ContextDominates ctx ctx') {X : M.CutComponent}
    (good : ctx.IsGoodThirtyThreeB X) : ctx'.IsGoodThirtyThreeB X := by
  obtain ⟨shape, n1, n2, different, atoms, kind1, kind2, ⟨a, ha, ei, ej, pair, far⟩, times⟩ := good
  exact ⟨shape, n1, n2, different, atoms, kind1, kind2, ⟨a, ha, ei, ej, pair, h.velocitiesFar far⟩,
    h.timesFar times⟩

/-- Definition 9.4(3d) transfers. -/
theorem isGoodFortyFour (h : ContextDominates ctx ctx') {X : M.CutComponent}
    (good : ctx.IsGoodFortyFour X) : ctx'.IsGoodFortyFour X := by
  obtain ⟨shape, n1, n2, different, atoms, e1, e7, free1, at1, free7, at7, becomes, position,
    velocity⟩ := good
  exact ⟨shape, n1, n2, different, atoms, e1, e7, free1, at1, free7, at7, becomes,
    h.positionsNear position, h.velocitiesNearWeak velocity⟩

/-- Definition 9.4(3e) transfers. -/
theorem isGoodFour (h : ContextDominates ctx ctx') {earlier : M.CutMolecule}
    {X : M.CutComponent} (good : ctx.IsGoodFour earlier X) : ctx'.IsGoodFour earlier X := by
  obtain ⟨shape, n, atoms, rest⟩ := good
  refine ⟨shape, n, atoms, ?_⟩
  rcases rest with ⟨n', e', live, e, free, atE, close⟩ | ⟨ei, ej, pair, near⟩
  · refine Or.inl ⟨n', e', live, e, free, atE, ?_⟩
    rcases close with position | link
    · exact Or.inl (h.positionsNear position)
    · exact Or.inr (h.linksEdges link)
  · refine Or.inr ⟨ei, ej, pair, ?_⟩
    rcases near with velocity | position | link
    · exact Or.inl (h.velocitiesNear velocity)
    · exact Or.inr (Or.inl (h.positionsNear position))
    · exact Or.inr (Or.inr (h.linksEdges link))

/-- **Definition 9.4(3) transfers to a dominated context.** -/
theorem isGood (h : ContextDominates ctx ctx') {earlier : M.CutMolecule} {X : M.CutComponent}
    (good : ctx.IsGood earlier X) : ctx'.IsGood earlier X := by
  rcases good with good | good | good | good | good
  · exact Or.inl (h.isGoodThree good)
  · exact Or.inr (Or.inl (h.isGoodThirtyThreeA good))
  · exact Or.inr (Or.inr (Or.inl (h.isGoodThirtyThreeB good)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.isGoodFortyFour good))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.isGoodFour good))))

end ContextDominates

end Dominates

/-! ## 2. The initial-gain branch -/

section Gain

variable {d : ℕ} {data : MoleculeData} {gain : InitialGainSet data}
  {ctx ctx' : GoodnessContext d data.incidence}

theorem ContextDominates.componentIsGoodThree (h : ContextDominates ctx ctx')
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (good : InitialGainGoodness.Component.IsGoodThree gain ctx earlier X) :
    InitialGainGoodness.Component.IsGoodThree gain ctx' earlier X := by
  rcases good with old | new
  · exact Or.inl (h.isGoodThree old)
  · exact Or.inr new

/-- **A good component stays good in a dominated context.** -/
theorem ContextDominates.componentIsGood (h : ContextDominates ctx ctx')
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (good : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain ctx' earlier X := by
  rcases good with old | new
  · exact Or.inl (h.isGood old)
  · exact Or.inr new

/-- **A normal component of a dominated context was normal.** -/
theorem ContextDominates.componentIsNormal (h : ContextDominates ctx ctx')
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (normal : InitialGainGoodness.Component.IsNormal gain ctx' earlier X) :
    InitialGainGoodness.Component.IsNormal gain ctx earlier X := by
  rcases normal with two | ⟨three, notGood⟩ | ⟨pairA, notGood⟩
  · exact Or.inl two
  · exact Or.inr (Or.inl ⟨three, fun good => notGood (h.componentIsGoodThree good)⟩)
  · exact Or.inr (Or.inr ⟨pairA, fun good => notGood (h.isGoodThirtyThreeA good)⟩)

/-- The empty-end clause reads only the links. -/
theorem componentIsGoodEmptyEnd_iff_of_links (same : ctx'.links = ctx.links)
    (edge : data.incidence.Edge) :
    InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx' edge ↔
      InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx edge := by
  unfold InitialGainGoodness.Component.IsGoodEmptyEnd GoodnessContext.IsGoodEmptyEnd
  rw [same]

/-- An initial-gain good `{3}` is good. -/
theorem componentIsGood_of_isGoodThree {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent}
    (good : InitialGainGoodness.Component.IsGoodThree gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X := by
  rcases good with old | ⟨three, marked⟩
  · exact Or.inl (Or.inl old)
  · exact Or.inr ⟨Or.inl three, marked⟩

/-- **The classification transfers to a dominated context**: a good component
stays good, a normal one becomes good or stays normal, a bad one stays bad. -/
theorem classified_transfer (h : ContextDominates ctx ctx')
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (classified : InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X) :
    InitialGainGoodness.Component.IsGood gain ctx' earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx' earlier X ∨ GoodnessContext.IsBad X := by
  rcases classified with good | normal | bad
  · exact Or.inl (h.componentIsGood good)
  · rcases normal with two | ⟨three, _⟩ | ⟨pairA, _⟩
    · exact Or.inr (Or.inl (Or.inl two))
    · by_cases good : InitialGainGoodness.Component.IsGoodThree gain ctx' earlier X
      · exact Or.inl (componentIsGood_of_isGoodThree good)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
    · by_cases good : ctx'.IsGoodThirtyThreeA X
      · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨pairA, good⟩)))
  · exact Or.inr (Or.inr bad)

end Gain

/-! ## 3. The support is stable -/

section Support

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **The link factor of either family is positive** for `0 < ε`. -/
theorem linkValue_pos (hε : 0 < epsilon) (input : QualifiedSourceInput source family d epsilon)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) :
    0 < input.linkValue z := by
  cases family with
  | regular => exact Finset.prod_pos fun link _ => Section10.initialLinkRelaxedFactor_pos _ hε
  | error =>
      obtain ⟨contribution, each, value⟩ := input.initialLinks.satisfies z
      change 0 < input.initialLinks.value z
      rw [value]
      exact Finset.prod_pos fun link _ => (each link).pos hε

/-- The bottom weight of a graft of two states with nonzero bottom weight is
nonzero: each end factor is the factor of one of them. -/
theorem bottomWeight_graft_ne_zero (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (P : Set source.molecule.data.incidence.Edge)
    (donor z : Definition73AllEdgePhaseConfiguration d source.molecule.data.incidence)
    (hd : input.bottomWeight (definition73BottomEndPhaseRestriction donor) ≠ 0)
    (hz : input.bottomWeight (definition73BottomEndPhaseRestriction z) ≠ 0) :
    input.bottomWeight
      (definition73BottomEndPhaseRestriction (fun e => if e ∈ P then donor e else z e)) ≠ 0 := by
  unfold QualifiedSourceInput.bottomWeight at hd hz ⊢
  have hd' := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hd)
  have hz' := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)
  refine mul_ne_zero (linkValue_pos hε input _).ne'
    (Finset.prod_ne_zero_iff.mpr fun endEdge _ => ?_)
  by_cases he : endEdge.1 ∈ P
  · have same : definition73BottomEndPhaseRestriction (fun e => if e ∈ P then donor e else z e)
        endEdge = definition73BottomEndPhaseRestriction donor endEdge := ite_eq_left he
    rw [same]
    exact hd' endEdge (Finset.mem_univ _)
  · have same : definition73BottomEndPhaseRestriction (fun e => if e ∈ P then donor e else z e)
        endEdge = definition73BottomEndPhaseRestriction z endEdge := ite_eq_right he
    rw [same]
    exact hz' endEdge (Finset.mem_univ _)

/-- **The PLUS magnitude does not vanish after the substitution** when it does
not vanish at the state and at the donor. -/
theorem originalPlusQ_symmSource_ne_zero (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon)
    {donor s : Definition73RealAssociatedVariables d source.molecule.data.incidence}
    (hd : input.originalPlusQ donor ≠ 0) (hs : input.originalPlusQ s ≠ 0) :
    input.originalPlusQ (symmSource input.full donor s) ≠ 0 := by
  have hchart := chart_symmSource input.full donor s
  have hclock : (symmSource input.full donor s).2 = s.2 := rfl
  unfold QualifiedSourceInput.originalPlusQ at hd hs ⊢
  rw [hclock, hchart]
  obtain ⟨gainNe, rest⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨-, restDonor⟩ := mul_ne_zero_iff.mp hd
  refine mul_ne_zero gainNe ?_
  by_cases hdom : s.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau
  · rw [ite_eq_left hdom] at rest ⊢
    have hdonor : input.bottomWeight (definition73BottomEndPhaseRestriction
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full donor).1) ≠ 0 := by
      by_cases hdom' : donor.2 ∈
          definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau
      · rwa [ite_eq_left hdom'] at restDonor
      · rw [ite_eq_right hdom'] at restDonor
        exact absurd rfl restDonor
    exact bottomWeight_graft_ne_zero hε input _ _ _ hdonor rest
  · rw [ite_eq_right hdom] at rest
    exact absurd rfl rest

/-- The regular-contact equations at an atom read only port edges and clocks. -/
theorem mem_regularContactStateSet_of_portAgree {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    {z z' : Definition73AllEdgeRealAssociatedVariables d M} (agree : PortAgree M z z')
    (hz : z ∈ presentation.definition73RegularContactStateSet epsilon) :
    z' ∈ presentation.definition73RegularContactStateSet epsilon := by
  have hin : presentation.incomingPhasePair z'.1 = presentation.incomingPhasePair z.1 := by
    simp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair, agree.2]
  have hout : presentation.outgoingPhasePair z'.1 = presentation.outgoingPhasePair z.1 := by
    simp only [RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair, agree.2]
  have htime : z'.2 = z.2 := agree.1.symm
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq] at hz ⊢
  rw [hin, hout, htime]
  exact hz

/-- **The support is stable under the substitution by a donor in the support.** -/
theorem symmSource_mem_support (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon)
    {donor s : Definition73RealAssociatedVariables d source.molecule.data.incidence}
    (hd : donor ∈ input.support) (hs : s ∈ input.support) :
    symmSource input.full donor s ∈ input.support := by
  refine ⟨originalPlusQ_symmSource_ne_zero hε input hd.1 hs.1, fun atom => ?_⟩
  have agree : PortAgree _ (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full s)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
        (symmSource input.full donor s)) := by
    rw [chart_symmSource]
    exact (portAgree_graft (fun _ he p => portEdge_ne_of_empty source.molecule.wellFormed he p)
      _ _).symm
  exact mem_regularContactStateSet_of_portAgree (input.presentations atom) epsilon agree (hs.2 atom)

/-- **The canonical donor**: a point of the support when the support is
nonempty, `0` otherwise. -/
def canonicalDonor (input : QualifiedSourceInput source family d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence :=
  if h : input.support.Nonempty then h.some else 0

theorem canonicalDonor_mem (input : QualifiedSourceInput source family d epsilon)
    {s : Definition73RealAssociatedVariables d source.molecule.data.incidence}
    (hs : s ∈ input.support) : canonicalDonor input ∈ input.support := by
  unfold canonicalDonor
  rw [dite_eq_left ⟨s, hs⟩]
  exact Set.Nonempty.some_mem _

/-- **The support is stable under the substitution by the canonical donor.** -/
theorem symmSource_canonicalDonor_mem_support (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon)
    {s : Definition73RealAssociatedVariables d source.molecule.data.incidence}
    (hs : s ∈ input.support) :
    symmSource input.full (canonicalDonor input) s ∈ input.support :=
  symmSource_mem_support hε input (canonicalDonor_mem input hs) hs

end Support

/-! ## 4. The goodness context of the symmetrized word -/

section Context

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **A restriction state of a leaf of the symmetrized word, with the images of
the empty ends grafted from the transported donor, lies in the restriction of
the corresponding leaf.** -/
theorem restriction_symmWord_subset (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input))) :
    (goodnessContext input (symmWord input.full word (canonicalDonor input)) leaf).restriction ⊆
      graft _ ((word.trace (symmLeafEquiv input.full word (canonicalDonor input) leaf).1).edgeMap ''
          emptyEdges source.molecule.data.incidence)
        ((word.trace (symmLeafEquiv input.full word (canonicalDonor input) leaf).1).stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
            (canonicalDonor input))) ⁻¹'
        (goodnessContext input word (symmLeafEquiv input.full word (canonicalDonor input) leaf)).restriction := by
  rintro _ ⟨_, ⟨s, ⟨hs, hcell⟩, rfl⟩, rfl⟩
  rw [originalCell_symmWord] at hcell
  refine ⟨stageMap (word.trace (symmLeafEquiv input.full word (canonicalDonor input) leaf).1)
      input.full (symmSource input.full (canonicalDonor input) s),
    ⟨symmSource input.full (canonicalDonor input) s,
      ⟨symmSource_canonicalDonor_mem_support hε input hs, hcell⟩, rfl⟩, ?_⟩
  rw [stageMap_symmSource, chart_symmTarget]
  rfl

/-- **The goodness context of a leaf of the symmetrized word is dominated by the
goodness context of the corresponding leaf.** -/
theorem goodnessContext_dominates (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input))) :
    ContextDominates
      (goodnessContext input word (symmLeafEquiv input.full word (canonicalDonor input) leaf))
      (goodnessContext input (symmWord input.full word (canonicalDonor input)) leaf) where
  epsilon_eq := rfl
  links_eq := rfl
  layers_eq := rfl
  restriction _ hz' :=
    ⟨_, restriction_symmWord_subset hε input word leaf hz',
      portAgree_graft (fun _ ht p => portEdge_ne_of_mem_image _ ht p) _ _⟩

end Context

/-! ## 5. The Output fields on the symmetrized word -/

section Fields

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The output molecule, through the blueprint name. -/
theorem blueprintOutputMolecule_symmWord (hfull : source.molecule.data.IsFull)
    (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord hfull word donor)) :
    HardSphere.Proposition97Blueprint.outputMolecule (symmWord hfull word donor) leaf =
      HardSphere.Proposition97Blueprint.outputMolecule word (symmLeafEquiv hfull word donor leaf) :=
  outputMolecule_symmWord hfull word donor leaf

/-- **The bad count is the same.** -/
theorem badCount_symmWord (hfull : source.molecule.data.IsFull) (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord hfull word donor)) :
    badCount (symmWord hfull word donor) leaf = badCount word (symmLeafEquiv hfull word donor leaf) := by
  change GoodnessContext.fourCount (outputMolecule (symmWord hfull word donor) leaf) + _ =
    GoodnessContext.fourCount (outputMolecule word (symmLeafEquiv hfull word donor leaf)) + _
  rw [outputMolecule_symmWord]
  rfl

/-- The once-gain ledger reads only the output molecule and the inherited gain. -/
theorem gainPaidOnce_symmWord (hfull : source.molecule.data.IsFull) (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord hfull word donor))
    (paid : GainPaidOnce (epsilon := epsilon) word (symmLeafEquiv hfull word donor leaf)) :
    GainPaidOnce (epsilon := epsilon) (symmWord hfull word donor) leaf := by
  unfold GainPaidOnce at paid ⊢
  rw [outputMolecule_symmWord]
  exact paid

/-- **The classification transfers.** -/
theorem classified_symmWord (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input)))
    (classified : Classified input word (symmLeafEquiv input.full word (canonicalDonor input) leaf)) :
    Classified input (symmWord input.full word (canonicalDonor input)) leaf := by
  intro i X hX
  rw [outputMolecule_symmWord] at hX ⊢
  exact classified_transfer (goodnessContext_dominates hε input word leaf) (classified i X hX)

/-- **The good components only increase.** -/
theorem goodComponentCount_le_symmWord (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input))) :
    goodComponentCount input word (symmLeafEquiv input.full word (canonicalDonor input) leaf) ≤
      goodComponentCount input (symmWord input.full word (canonicalDonor input)) leaf := by
  have dominates := goodnessContext_dominates hε input word leaf
  unfold goodComponentCount
  rw [outputMolecule_symmWord]
  refine (List.monotone_filter_right _ fun i hi => ?_).length_le
  simp only [decide_eq_true_eq] at hi ⊢
  obtain ⟨X, hX, good⟩ := hi
  exact ⟨X, hX, dominates.componentIsGood good⟩

/-- **The good empty ends are the same** (they read only the links). -/
theorem goodEmptyCount_symmWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord input.full word donor)) :
    goodEmptyCount input (symmWord input.full word donor) leaf =
      goodEmptyCount input word (symmLeafEquiv input.full word donor leaf) := by
  unfold goodEmptyCount
  congr 1

/-- **The good count only increases.** -/
theorem goodCount_le_symmWord (hε : 0 < epsilon)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input))) :
    goodCount input word (symmLeafEquiv input.full word (canonicalDonor input) leaf) ≤
      goodCount input (symmWord input.full word (canonicalDonor input)) leaf := by
  unfold goodCount
  rw [goodEmptyCount_symmWord]
  exact Nat.add_le_add_right (goodComponentCount_le_symmWord hε input word leaf) _

/-- **(9.51) transfers**: the good count only increases, the bad count is the
same. -/
theorem nineFiftyOne_symmWord (hε : 0 < epsilon) {constants : Constants}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf (symmWord input.full word (canonicalDonor input)))
    (estimate : NineFiftyOne constants input word
      (symmLeafEquiv input.full word (canonicalDonor input) leaf)) :
    NineFiftyOne constants input (symmWord input.full word (canonicalDonor input)) leaf := by
  unfold NineFiftyOne at estimate ⊢
  rw [badCount_symmWord]
  have good : (goodCount input word (symmLeafEquiv input.full word (canonicalDonor input) leaf) : ℝ) ≤
      (goodCount input (symmWord input.full word (canonicalDonor input)) leaf : ℝ) := by
    exact_mod_cast goodCount_le_symmWord hε input word leaf
  have weight : 0 ≤ upsilon d / 2 := by
    have := upsilon_pos d
    positivity
  nlinarith [mul_le_mul_of_nonneg_left good weight]

end Fields

end

end Boltzmann.Estimates.Section92ActualCellSymmetrization

/-! ## 6. The symmetrized Output and per-leaf core -/

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule
open Boltzmann.Estimates.Section92ActualCellSymmetrization

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The symmetrized Output**: the same Output on the word whose cells do not
depend on the empty-end coordinates of the source. -/
def Output.symmetrize (hε : 0 < epsilon) (output : Output constants input) :
    Output constants input where
  word := symmWord input.full output.word (canonicalDonor input)
  legal leaf := legal_symmWord input.full output.word (canonicalDonor input) leaf (output.legal _)
  leafCount := by
    rw [card_leaf_symmWord]
    exact output.leafCount
  classified leaf := classified_symmWord hε input output.word leaf (output.classified _)
  paidOnce leaf :=
    gainPaidOnce_symmWord input.full output.word (canonicalDonor input) leaf (output.paidOnce _)
  estimate leaf := nineFiftyOne_symmWord hε input output.word leaf (output.estimate _)

/-- **The symmetrized per-leaf core.** -/
def PerLeafCore.symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input) :
    PerLeafCore constants input where
  word := symmWord input.full output.word (canonicalDonor input)
  legal leaf := legal_symmWord input.full output.word (canonicalDonor input) leaf (output.legal _)
  leafCount := by
    rw [card_leaf_symmWord]
    exact output.leafCount
  classified leaf := classified_symmWord hε input output.word leaf (output.classified _)
  paidOnce leaf :=
    gainPaidOnce_symmWord input.full output.word (canonicalDonor input) leaf (output.paidOnce _)

@[simp] theorem Output.symmetrize_word (hε : 0 < epsilon) (output : Output constants input) :
    (output.symmetrize hε).word = symmWord input.full output.word (canonicalDonor input) := rfl

@[simp] theorem PerLeafCore.symmetrize_word (hε : 0 < epsilon)
    (output : PerLeafCore constants input) :
    (output.symmetrize hε).word = symmWord input.full output.word (canonicalDonor input) := rfl

/-- The core of the symmetrized Output is the symmetrized core. -/
theorem Output.symmetrize_toPerLeafCore (hε : 0 < epsilon) (output : Output constants input) :
    (output.symmetrize hε).toPerLeafCore = output.toPerLeafCore.symmetrize hε := rfl

/-- **The leaves of the symmetrized Output are the leaves of the Output**; along
this equivalence targets, deletion prefixes and inherited gains agree
definitionally. -/
def Output.symmetrizeLeafEquiv (hε : 0 < epsilon) (output : Output constants input) :
    Leaf (output.symmetrize hε).word ≃ Leaf output.word :=
  symmLeafEquiv input.full output.word (canonicalDonor input)

/-- **The leaves of the symmetrized core are the leaves of the core.** -/
def PerLeafCore.symmetrizeLeafEquiv (hε : 0 < epsilon) (output : PerLeafCore constants input) :
    Leaf (output.symmetrize hε).word ≃ Leaf output.word :=
  symmLeafEquiv input.full output.word (canonicalDonor input)

theorem PerLeafCore.symmetrize_target (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    (output.symmetrize hε).word.target leaf.1 =
      output.word.target (output.symmetrizeLeafEquiv hε leaf).1 := rfl

theorem PerLeafCore.symmetrize_trace (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    (output.symmetrize hε).word.trace leaf.1 =
      output.word.trace (output.symmetrizeLeafEquiv hε leaf).1 := rfl

/-- The targets along the inverse equivalence (a propositional equality). -/
theorem PerLeafCore.symmetrize_target_symm (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (output.symmetrize hε).word.target ((output.symmetrizeLeafEquiv hε).symm leaf).1 =
      output.word.target leaf.1 := by
  rw [PerLeafCore.symmetrize_target, Equiv.apply_symm_apply]

theorem PerLeafCore.symmetrize_outputMolecule (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    outputMolecule (output.symmetrize hε).word leaf =
      outputMolecule output.word (output.symmetrizeLeafEquiv hε leaf) :=
  outputMolecule_symmWord _ _ _ leaf

theorem PerLeafCore.symmetrize_badCount (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    badCount (output.symmetrize hε).word leaf =
      badCount output.word (output.symmetrizeLeafEquiv hε leaf) :=
  badCount_symmWord _ _ _ leaf

theorem PerLeafCore.symmetrize_goodCount (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    goodCount input output.word (output.symmetrizeLeafEquiv hε leaf) ≤
      goodCount input (output.symmetrize hε).word leaf :=
  goodCount_le_symmWord hε input output.word leaf

theorem PerLeafCore.symmetrize_goodEmptyCount (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    goodEmptyCount input (output.symmetrize hε).word leaf =
      goodEmptyCount input output.word (output.symmetrizeLeafEquiv hε leaf) :=
  goodEmptyCount_symmWord input output.word _ leaf

/-- **The cells of the symmetrized core**: the preimages of the cells under the
substitution of the empty-end phases by the canonical donor's. -/
theorem PerLeafCore.symmetrize_originalCell (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    originalCell input (output.symmetrize hε).word leaf =
      symmSource input.full (canonicalDonor input) ⁻¹'
        originalCell input output.word (output.symmetrizeLeafEquiv hε leaf) :=
  originalCell_symmWord input output.word _ leaf

/-- **The cells of the symmetrized core do not see the empty-end coordinates.** -/
theorem PerLeafCore.symmetrize_mem_originalCell_subst (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word)
    (w s : Boltzmann.Molecule.Definition73RealAssociatedVariables d
      source.molecule.data.incidence) :
    symmSource input.full w s ∈ originalCell input (output.symmetrize hε).word leaf ↔
      s ∈ originalCell input (output.symmetrize hε).word leaf :=
  mem_originalCell_symmWord_subst input output.word _ leaf w s

/-- The goodness contexts of the symmetrized core are dominated. -/
theorem PerLeafCore.symmetrize_dominates (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    ContextDominates (goodnessContext input output.word (output.symmetrizeLeafEquiv hε leaf))
      (goodnessContext input (output.symmetrize hε).word leaf) :=
  goodnessContext_dominates hε input output.word leaf

end

end Boltzmann.HardSphere.Proposition97Qualified

/-! ## 7. The symmetrized normalized `F^err` Output -/

namespace Boltzmann.HardSphere.Proposition97NormalizedError

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Estimates.Section92ActualCellSymmetrization

noncomputable section

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
  {constants : Proposition97Qualified.Constants} {input : SourceInput source d epsilon}

/-- **The normalized (9.51), with its loss `cStar · rootCard`, transfers**: the
good count only increases, the bad count is the same. -/
theorem nineFiftyOne_symmWord (hε : 0 < epsilon) (input : SourceInput source d epsilon)
    (word : Proposition97Qualified.Word source d)
    (leaf : Proposition97Qualified.Leaf
      (symmWord input.full word (canonicalDonor input.toQualifiedSourceInput)))
    (estimate : Proposition97NormalizedError.NineFiftyOne constants input word
      (symmLeafEquiv input.full word (canonicalDonor input.toQualifiedSourceInput) leaf)) :
    Proposition97NormalizedError.NineFiftyOne constants input
      (symmWord input.full word (canonicalDonor input.toQualifiedSourceInput)) leaf := by
  unfold Proposition97NormalizedError.NineFiftyOne at estimate ⊢
  rw [badCount_symmWord]
  have good : (Proposition97Qualified.goodCount input.toQualifiedSourceInput word
      (symmLeafEquiv input.full word (canonicalDonor input.toQualifiedSourceInput) leaf) : ℝ) ≤
      (Proposition97Qualified.goodCount input.toQualifiedSourceInput
        (symmWord input.full word (canonicalDonor input.toQualifiedSourceInput)) leaf : ℝ) := by
    exact_mod_cast goodCount_le_symmWord hε input.toQualifiedSourceInput word leaf
  have weight : 0 ≤ upsilon d / 2 := by
    have := upsilon_pos d
    positivity
  nlinarith [mul_le_mul_of_nonneg_left good weight]

/-- **The symmetrized normalized `F^err` Output.** -/
def Output.symmetrize (hε : 0 < epsilon) (output : Proposition97NormalizedError.Output constants input) :
    Proposition97NormalizedError.Output constants input where
  word := symmWord input.full output.word (canonicalDonor input.toQualifiedSourceInput)
  legal leaf := legal_symmWord input.full output.word _ leaf (output.legal _)
  leafCount := by
    rw [card_leaf_symmWord]
    exact output.leafCount
  classified leaf :=
    classified_symmWord hε input.toQualifiedSourceInput output.word leaf (output.classified _)
  paidOnce leaf := gainPaidOnce_symmWord input.full output.word _ leaf (output.paidOnce _)
  estimate leaf := nineFiftyOne_symmWord hε input output.word leaf (output.estimate _)

/-- The core of the symmetrized normalized Output is the symmetrized core. -/
theorem Output.symmetrize_toPerLeafCore (hε : 0 < epsilon)
    (output : Proposition97NormalizedError.Output constants input) :
    (output.symmetrize hε).toPerLeafCore = output.toPerLeafCore.symmetrize hε := rfl

/-- The leaves of the symmetrized normalized Output are the leaves of the Output. -/
def Output.symmetrizeLeafEquiv (hε : 0 < epsilon)
    (output : Proposition97NormalizedError.Output constants input) :
    Proposition97Qualified.Leaf (output.symmetrize hε).word ≃ Proposition97Qualified.Leaf output.word :=
  symmLeafEquiv input.full output.word (canonicalDonor input.toQualifiedSourceInput)

end

end Boltzmann.HardSphere.Proposition97NormalizedError
