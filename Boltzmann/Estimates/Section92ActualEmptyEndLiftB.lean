module

public import Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB
public import Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadbackB
public import Boltzmann.Estimates.Section92ActualEmptyEndStepEquivarianceB

/-!
# The prefix lift and the empty-end coordinates (B chain)

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) (printed pp. 88–89) and
Proposition 9.2(3) (p. 77); Definition 8.3 (empty ends are free, p. 68) and
Definition 8.12 (p. 71).

The continuation packages `CPSAtB` of the extended prefix integrate, node by
node, kernels and selected changes of variables of the free outputs of the
cuts; an empty end is never selected, so every node copies its coordinate.
This module records the two structural properties of a package that the
terminal integration of the matched empty ends uses:

* `LiftAdditiveB`: the lift is countably additive in the integrand;
* `LiftEquivariantB`: substituting the phases of a set of empty ends of the
  remainder (read through an edge reader `ρ`) is substituting the phases of the
  corresponding empty ends of the original inside the lift.

## What is proved

* `afterKept_additiveB`, `afterThirtyThreeB_additiveB`,
  `afterSelectedO_additiveB`, `afterSelectedC_additiveB`: the four node
  operators keep `LiftAdditiveB` (the kernel ones by `lintegral_tsum`).
* `afterKept_equivariantB`, `afterThirtyThreeB_equivariantB`,
  `afterSelectedO_equivariantB`, `afterSelectedC_equivariantB`: the four node
  operators keep `LiftEquivariantB`, with the reader composed with the original
  STAR reader of the cut, given that the node's kernel or selected change of
  variables intertwines every empty pair of the cut (`KernelPairEquivariantB`,
  `SelectedOPairEquivariantB`, `SelectedCPairEquivariantB`) and, at a selected O
  node, that its anchor is not an empty end.
* `liftAdditiveB_transport`, `liftEquivariantB_transport`: both properties
  pass along the casts of the actual prefix.

## Nonclaims

The intertwining of the node kernels and selected changes of variables
(`KernelPairEquivariantB`, …) is a hypothesis here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEmptyEndLiftB

open Classical MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB)
open ActualNativeFreeSpine ActualProfileCutTree Section92ActualWordBuildPrefixB
open Section92ActualOriginalPrefixTransitionReadbackB
open Section92ActualCanonicalPrefixJointB Section92ActualEmptyEndCutEquivarianceB
open Section92ActualEmptyEndStepEquivarianceB
open scoped ENNReal

noncomputable section

/-! ## The two properties of a continuation package -/

section Properties

variable {T : MoleculeData} {d : ℕ}

/-- **Countable additivity of the lift** in the integrand (for jointly
measurable integrands). -/
def LiftAdditiveB {R : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB d R S) : Prop :=
  ∀ (F : ℕ → ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d T.incidence → ℝ≥0∞),
    (∀ k, Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence =>
      F k obs.1 obs.2)) →
    ∀ (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
      current.lift (fun b original => ∑' k, F k b original) scalar state =
        ∑' k, current.lift (F k) scalar state

/-- **Equivariance of the lift under the substitution of empty ends**: for
every set `P` of empty ends of the original and every value `ζ`, substituting
in the remainder state the phases of the edges read (through `ρ`) in `P` is
substituting the phases of `P` in the original inside the lift. -/
def LiftEquivariantB {R : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB d R S) (ρ : R.data.incidence.Edge → T.incidence.Edge) : Prop :=
  ∀ (P : T.incidence.Edge → Prop), (∀ e, P e → T.incidence.edgeForm e = .emptyEnd) →
  ∀ (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d T.incidence → ℝ≥0∞),
    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence =>
      F obs.1 obs.2) →
    ∀ (ζ : T.incidence.Edge → PhasePoint d) (scalar : ℝ≥0∞)
      (state : Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
      current.lift F scalar
          (substSetB R.data.incidence (fun e => P (ρ e)) state (fun e => ζ (ρ e))) =
        current.lift (fun b original => F b (substSetB T.incidence P original ζ)) scalar state

/-- The substituted integrand is jointly measurable. -/
theorem measurable_substituted_integrandB
    (P : T.incidence.Edge → Prop) (ζ : T.incidence.Edge → PhasePoint d)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d T.incidence → ℝ≥0∞)
    (hF : Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence =>
      F obs.1 obs.2)) :
    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence =>
      F obs.1 (substSetB T.incidence P obs.2 ζ)) :=
  hF.comp (measurable_fst.prodMk ((measurable_substSetB T.incidence P ζ).comp measurable_snd))

/-- Additivity passes along equal remainders and spines. -/
theorem liftAdditiveB_transport {R R' : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {S' : CoSpineBOn R'.data R'.wf} {current : CPSAtB d R S} {current' : CPSAtB d R' S'}
    (sameR : R = R') (sameS : HEq S S') (same : HEq current current')
    (additive : LiftAdditiveB current) : LiftAdditiveB current' := by
  cases sameR
  cases eq_of_heq sameS
  cases eq_of_heq same
  exact additive

/-- Equivariance passes along equal remainders, spines and readers. -/
theorem liftEquivariantB_transport {R R' : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {S' : CoSpineBOn R'.data R'.wf} {current : CPSAtB d R S} {current' : CPSAtB d R' S'}
    {ρ : R.data.incidence.Edge → T.incidence.Edge} {ρ' : R'.data.incidence.Edge → T.incidence.Edge}
    (sameR : R = R') (sameS : HEq S S') (same : HEq current current') (sameρ : HEq ρ ρ')
    (equivariant : LiftEquivariantB current ρ) : LiftEquivariantB current' ρ' := by
  cases sameR
  cases eq_of_heq sameS
  cases eq_of_heq same
  cases eq_of_heq sameρ
  exact equivariant

end Properties

/-! ## The node intertwinings -/

section Intertwining

variable {d : ℕ}

/-- **A kernel from the free output of a cut intertwines every empty pair**
(`EmptyPairB`) of the cut. -/
def KernelPairEquivariantB (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom)
    (K : ProbabilityTheory.Kernel
      (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence)) : Prop :=
  ∀ (g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence),
    EmptyPairB data wf S g h → Measurable h →
      ∀ s, K (g s) = (K s).map h

/-- **The selected O change of variables intertwines every empty pair that
keeps its anchor.** -/
def SelectedOPairEquivariantB {source child : MoleculeData} (deletion : ODeletion source child)
    (old : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Edge) (epsilon : ℝ) : Prop :=
  ∀ (g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence)
    (h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence),
    EmptyPairB source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) g h →
    (∀ s, (g s).1 old = s.1 old) →
    ∀ s theta,
      ActualNormalThreeAngularChart.flux deletion old (g s) theta =
          ActualNormalThreeAngularChart.flux deletion old s theta ∧
        ActualNormalThreeAngularChart.restore deletion old epsilon (g s) theta =
          h (ActualNormalThreeAngularChart.restore deletion old epsilon s theta)

/-- **The selected C change of variables intertwines every empty pair.** -/
def SelectedCPairEquivariantB (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (full : source.IsFull)
    (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry source site) (epsilon : ℝ) : Prop :=
  ∀ (g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source wf
        (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source wf
        (Finset.univ.erase site) true).incidence)
    (h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence),
    EmptyPairB source wf (Finset.univ.erase site) g h →
    ∀ s theta,
      ActualNormalCStepAngular.flux source wf site full kind shape geometry (g s) theta =
          ActualNormalCStepAngular.flux source wf site full kind shape geometry s theta ∧
        ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon (g s)
            theta =
          h (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon s
            theta)

end Intertwining

/-! ## The node operators keep additivity -/

section Additive

variable {T : MoleculeData} {d : ℕ}

/-- Integration against an s-finite kernel commutes with a countable sum of
measurable integrands. -/
private theorem kernel_tsum_lift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : ProbabilityTheory.Kernel X Y) (x : X) (G : ℕ → Y → ℝ≥0∞) (hG : ∀ k, Measurable (G k)) :
    ∫⁻ y, ∑' k, G k y ∂K x = ∑' k, ∫⁻ y, G k y ∂K x :=
  lintegral_tsum fun k => (hG k).aemeasurable

theorem afterKept_additiveB (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (measurable : current.JointMeasurable) (additive : LiftAdditiveB current) :
    LiftAdditiveB (current.afterKept R selection step next epsilon) := by
  intro F hF scalar
  refine fun (state : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf selection true).incidence) => ?_
  have meas : ∀ k, Measurable (fun parent => current.lift (F k) scalar parent) := fun k =>
    (measurable (F k) (hF k)).comp (measurable_const.prodMk measurable_id)
  have sum := kernel_tsum_lift (step.kernel R.full d epsilon) state
    (fun k parent => current.lift (F k) scalar parent) meas
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (fun b original => ∑' k, F k b original) scalar parent
        ∂step.kernel R.full d epsilon state =
    ∑' k, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (F k) scalar parent ∂step.kernel R.full d epsilon state
  rw [ENNReal.tsum_mul_left, ← sum]
  congr 1
  exact lintegral_congr fun parent => additive F hF scalar parent

theorem afterThirtyThreeB_additiveB (R : FreeRemainder T) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (measurable : current.JointMeasurable) (additive : LiftAdditiveB current) :
    LiftAdditiveB (current.afterThirtyThreeB R selection leaf next epsilon) := by
  intro F hF scalar
  refine fun (state : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf selection true).incidence) => ?_
  have meas : ∀ k, Measurable (fun parent => current.lift (F k) scalar parent) := fun k =>
    (measurable (F k) (hF k)).comp (measurable_const.prodMk measurable_id)
  have sum := kernel_tsum_lift (leaf.stepKernel R.full d epsilon) state
    (fun k parent => current.lift (F k) scalar parent) meas
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (fun b original => ∑' k, F k b original) scalar parent
        ∂leaf.stepKernel R.full d epsilon state =
    ∑' k, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (F k) scalar parent ∂leaf.stepKernel R.full d epsilon state
  rw [ENNReal.tsum_mul_left, ← sum]
  congr 1
  exact lintegral_congr fun parent => additive F hF scalar parent

theorem afterSelectedO_additiveB {child : MoleculeData} (R : FreeRemainder T)
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (additive : LiftAdditiveB current) :
    LiftAdditiveB (current.afterSelectedO R deletion shape next epsilon) := by
  intro F hF scalar state
  exact additive F hF _ _

theorem afterSelectedC_additiveB (R : FreeRemainder T) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (additive : LiftAdditiveB current) :
    LiftAdditiveB (current.afterSelectedC R site kind shape next epsilon) := by
  intro F hF scalar state
  exact additive F hF _ _

end Additive

/-! ## The node operators keep equivariance -/

section Equivariant

variable {T : MoleculeData} {d : ℕ}

/-- The empty pair of a cut read through an edge reader `ρ` of the remainder
that reflects empty ends. -/
theorem readerPairB (R : FreeRemainder T) (selection : Finset R.data.incidence.Atom)
    (ρ : R.data.incidence.Edge → T.incidence.Edge)
    (reflect : ∀ e, T.incidence.edgeForm (ρ e) = .emptyEnd → R.data.incidence.edgeForm e = .emptyEnd)
    (P : T.incidence.Edge → Prop) (hP : ∀ e, P e → T.incidence.edgeForm e = .emptyEnd)
    (ζ : T.incidence.Edge → PhasePoint d) :
    EmptyPairB R.data R.wf selection
      (fun s => substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data
          R.wf selection R.full f))) s
        (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection
          R.full f))))
      (fun x => substSetB _ (fun e => P (ρ e)) x (fun e => ζ (ρ e))) :=
  emptyPairB_substSetB_originalFreeEdge R.data R.wf selection R.full (fun e => P (ρ e))
    (fun e pe => reflect e (hP _ pe)) (fun e => ζ (ρ e))

theorem afterKept_equivariantB (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (measurable : current.JointMeasurable) (ρ : R.data.incidence.Edge → T.incidence.Edge)
    (reflect : ∀ e, T.incidence.edgeForm (ρ e) = .emptyEnd →
      R.data.incidence.edgeForm e = .emptyEnd)
    (equivariant : LiftEquivariantB current ρ)
    (kernel : KernelPairEquivariantB R.data R.wf selection (step.kernel R.full d epsilon)) :
    LiftEquivariantB (current.afterKept R selection step next epsilon)
      (fun f => ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection R.full f)) := by
  intro P hP F hF ζ scalar
  refine fun (state : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf selection true).incidence) => ?_
  have pair := readerPairB R selection ρ reflect P hP ζ
  have meas : Measurable (fun parent => current.lift F scalar parent) :=
    (measurable F hF).comp (measurable_const.prodMk measurable_id)
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full d epsilon
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            selection R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection
            R.full f)))) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (fun b original => F b (substSetB T.incidence P original ζ)) scalar
        parent ∂step.kernel R.full d epsilon state
  rw [kernel _ _ pair (measurable_substSetB _ _ _) state,
    lintegral_map meas (measurable_substSetB _ _ _)]
  congr 1
  exact lintegral_congr fun parent => equivariant P hP F hF ζ scalar parent

theorem afterThirtyThreeB_equivariantB (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (measurable : current.JointMeasurable) (ρ : R.data.incidence.Edge → T.incidence.Edge)
    (reflect : ∀ e, T.incidence.edgeForm (ρ e) = .emptyEnd →
      R.data.incidence.edgeForm e = .emptyEnd)
    (equivariant : LiftEquivariantB current ρ)
    (kernel : KernelPairEquivariantB R.data R.wf selection (leaf.stepKernel R.full d epsilon)) :
    LiftEquivariantB (current.afterThirtyThreeB R selection leaf next epsilon)
      (fun f => ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection R.full f)) := by
  intro P hP F hF ζ scalar
  refine fun (state : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf selection true).incidence) => ?_
  have pair := readerPairB R selection ρ reflect P hP ζ
  have meas : Measurable (fun parent => current.lift F scalar parent) :=
    (measurable F hF).comp (measurable_const.prodMk measurable_id)
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂leaf.stepKernel R.full d epsilon
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            selection R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection
            R.full f)))) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift (fun b original => F b (substSetB T.incidence P original ζ)) scalar
        parent ∂leaf.stepKernel R.full d epsilon state
  rw [kernel _ _ pair (measurable_substSetB _ _ _) state,
    lintegral_map meas (measurable_substSetB _ _ _)]
  congr 1
  exact lintegral_congr fun parent => equivariant P hP F hF ζ scalar parent

theorem afterSelectedO_equivariantB {child : MoleculeData} (R : FreeRemainder T)
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (ρ : R.data.incidence.Edge → T.incidence.Edge)
    (reflect : ∀ e, T.incidence.edgeForm (ρ e) = .emptyEnd →
      R.data.incidence.edgeForm e = .emptyEnd)
    (equivariant : LiftEquivariantB current ρ)
    (anchor : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      true).incidence.edgeForm current.choices.1 ≠ .emptyEnd)
    (selected : SelectedOPairEquivariantB (d := d) deletion current.choices.1 epsilon) :
    LiftEquivariantB (current.afterSelectedO R deletion shape next epsilon)
      (fun f => ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
        (Finset.univ.erase deletion.site.atom) R.full f)) := by
  intro P hP F hF ζ scalar state
  have pair := readerPairB R (Finset.univ.erase deletion.site.atom) ρ reflect P hP ζ
  obtain ⟨fluxEq, restoreEq⟩ := selected _ _ pair
    (fun s => (pair.left s).1 current.choices.1 anchor) state current.theta.1
  change current.lift F
      (ActualNormalThreeAngularChart.flux deletion current.choices.1
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase deletion.site.atom) R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase deletion.site.atom) R.full f)))) current.theta.1 * scalar)
      (ActualNormalThreeAngularChart.restore deletion current.choices.1 epsilon
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase deletion.site.atom) R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase deletion.site.atom) R.full f)))) current.theta.1) =
    current.lift (fun b original => F b (substSetB T.incidence P original ζ))
      (ActualNormalThreeAngularChart.flux deletion current.choices.1 state current.theta.1 * scalar)
      (ActualNormalThreeAngularChart.restore deletion current.choices.1 epsilon state
        current.theta.1)
  rw [fluxEq, restoreEq]
  exact equivariant P hP F hF ζ _ _

theorem afterSelectedC_equivariantB (R : FreeRemainder T) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (ρ : R.data.incidence.Edge → T.incidence.Edge)
    (reflect : ∀ e, T.incidence.edgeForm (ρ e) = .emptyEnd →
      R.data.incidence.edgeForm e = .emptyEnd)
    (equivariant : LiftEquivariantB current ρ)
    (selected : SelectedCPairEquivariantB (d := d) R.data R.wf site R.full kind shape
      current.choices.1 epsilon) :
    LiftEquivariantB (current.afterSelectedC R site kind shape next epsilon)
      (fun f => ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
        (Finset.univ.erase site) R.full f)) := by
  intro P hP F hF ζ scalar state
  have pair := readerPairB R (Finset.univ.erase site) ρ reflect P hP ζ
  obtain ⟨fluxEq, restoreEq⟩ := selected _ _ pair state current.theta.1
  change current.lift F
      (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase site) R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase site) R.full f)))) current.theta.1 * scalar)
      (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
        epsilon
        (substSetB _ (fun f => P (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase site) R.full f))) state
          (fun f => ζ (ρ (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
            (Finset.univ.erase site) R.full f)))) current.theta.1) =
    current.lift (fun b original => F b (substSetB T.incidence P original ζ))
      (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1 state
        current.theta.1 * scalar)
      (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
        epsilon state current.theta.1)
  rw [fluxEq, restoreEq]
  exact equivariant P hP F hF ζ _ _

end Equivariant

/-! ## The anchors of the selected O nodes -/

section Anchors

/-- **The anchors of the selected O nodes of a spine are not empty ends.** -/
def AnchorsNonEmptyB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (choices : ChoicesB spine) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ _ _ next => AnchorsNonEmptyB next choices
  | .thirtyThreeB _ _ _ next => AnchorsNonEmptyB next choices
  | .normalSelect deletion _ _ next =>
      (generalCutOutputData _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        true).incidence.edgeForm choices.1 ≠ .emptyEnd ∧ AnchorsNonEmptyB next choices.2
  | .collisionSelect _ _ _ _ _ next => AnchorsNonEmptyB next choices.2

end Anchors

/-! ## The readers of the prefixes -/

section Readers

variable {T : MoleculeData}

-- copy of `Section92ActualLinkTerminalReadingB.edge_eq_of_phase_eq`
/-- Two edges with the same phase at every state are equal. -/
theorem edge_eq_of_phase_eqB {M : RawIncidence} {e e' : M.Edge}
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables 1 M, state.1 e = state.1 e') :
    e = e' := by
  have vNonzero : ((EuclideanSpace.single (⟨0, Nat.one_pos⟩ : Fin 1) (1 : ℝ), 0) :
      PhasePoint 1) ≠ 0 := by
    intro zero
    have norm := congrArg (fun x : PhasePoint 1 => ‖x.1‖) zero
    simp at norm
  by_contra different
  have other : e' ≠ e := fun h => different h.symm
  have read := same (fun f => if f = e then
    ((EuclideanSpace.single (⟨0, Nat.one_pos⟩ : Fin 1) (1 : ℝ), 0) : PhasePoint 1) else 0,
    fun _ => 0)
  change (if e = e then ((EuclideanSpace.single (⟨0, Nat.one_pos⟩ : Fin 1) (1 : ℝ), 0) :
      PhasePoint 1) else 0) = (if e' = e then ((EuclideanSpace.single (⟨0, Nat.one_pos⟩ : Fin 1)
        (1 : ℝ), 0) : PhasePoint 1) else 0) at read
  rw [ite_eq_left rfl, ite_eq_right other] at read
  exact vNonzero read

/-- **One peel composes the reader with the original STAR reader of the cut.** -/
theorem reader_step_heqB (R R' : FreeRemainder T) (selection : Finset R.data.incidence.Atom)
    (sameR : R' = R.peel selection) (orig : R.data.incidence.Edge → T.incidence.Edge)
    (orig' : R'.data.incidence.Edge → T.incidence.Edge)
    (read : Definition73AllEdgeRealAssociatedVariables 1 T.incidence →
      Definition73AllEdgeRealAssociatedVariables 1 R.data.incidence)
    (read' : Definition73AllEdgeRealAssociatedVariables 1 T.incidence →
      Definition73AllEdgeRealAssociatedVariables 1 R'.data.incidence)
    (phase : ∀ state e, (read state).1 e = state.1 (orig e))
    (phase' : ∀ state e, (read' state).1 e = state.1 (orig' e))
    (heq : ∀ state, HEq (read' state)
      (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection 1 (read state))) :
    HEq orig' (fun f => orig
      (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection R.full f)) := by
  subst sameR
  apply heq_of_eq
  funext e
  apply edge_eq_of_phase_eqB
  intro state
  rw [← phase' state e, eq_of_heq (heq state),
    freeReader_phase_originalFreeEdge R.data R.wf selection R.full, phase]

/-- One peel keeps a reader that reflects empty ends. -/
theorem reflect_stepB (R R' : FreeRemainder T) (selection : Finset R.data.incidence.Atom)
    (sameR : R' = R.peel selection) (orig : R.data.incidence.Edge → T.incidence.Edge)
    (orig' : R'.data.incidence.Edge → T.incidence.Edge)
    (step : HEq orig' (fun f => orig
      (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection R.full f)))
    (reflect : ∀ e, T.incidence.edgeForm (orig e) = .emptyEnd →
      R.data.incidence.edgeForm e = .emptyEnd) :
    ∀ e, T.incidence.edgeForm (orig' e) = .emptyEnd → R'.data.incidence.edgeForm e = .emptyEnd := by
  subst sameR
  intro e empty
  rw [congrFun (eq_of_heq step) e] at empty
  exact (originalFreeEdge_emptyEnd_iff R.data R.wf selection R.full e).mp (reflect _ empty)

open HardSphere.Proposition97Qualified MixedFixedRootComposition.Reorder.Word

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The reader of the next prefix.** -/
theorem prefix_reader_stepB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    HEq (actualBuildPrefixOriginalEdgeB output leaf select noTwo (n + 1))
      (fun f => actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        (ActualFreeOriginalPositionTube.originalFreeEdge
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          (Classical.choose (actual_build_prefix_headB output leaf select noTwo n more)).selection
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full f)) := by
  let exposed := actual_build_prefix_headB output leaf select noTwo n more
  let remainder := Classical.choose_spec exposed
  exact reader_step_heqB (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo (n + 1))
    (Classical.choose exposed).selection (Classical.choose remainder)
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo n)
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo (n + 1))
    (actualBuildPrefixStateB output leaf select noTwo n 1)
    (actualBuildPrefixStateB output leaf select noTwo (n + 1) 1)
    (actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n 1)
    (actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo (n + 1) 1)
    ((Classical.choose_spec remainder).2.2 1)

/-- **The reader of every prefix reflects empty ends.** -/
theorem prefix_reader_reflectB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n : ℕ, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      ∀ e, (output.word.target leaf.1).incidence.edgeForm
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e) = .emptyEnd →
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.edgeForm e =
          .emptyEnd
  | 0, _ => fun _ empty => empty
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        bound.resolve_right (by omega)
      let exposed := actual_build_prefix_headB output leaf select noTwo n more
      let remainder := Classical.choose_spec exposed
      exact reflect_stepB (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
        (actualBuildPrefixFreeRemainderB output leaf select noTwo (n + 1))
        (Classical.choose exposed).selection (Classical.choose remainder)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo (n + 1))
        (prefix_reader_stepB output leaf select noTwo n more)
        (prefix_reader_reflectB output leaf select noTwo n (Or.inl (by omega)))

end Readers

/-! ## The node intertwinings of the actual steps -/

section Discharge

variable {d : ℕ}

theorem kernelPairEquivariant_keptB {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (epsilon : ℝ) :
    KernelPairEquivariantB data wf selection (step.kernel full d epsilon) :=
  fun _ _ pair hh s => keptStep_kernel_apply_of_emptyPairB step full epsilon pair hh s

theorem kernelPairEquivariant_thirtyThreeB {data : MoleculeData} {wf : data.WellFormed}
    {S : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (generalCutOutputData data wf S false)
      (generalCutOutputData_wellFormed data wf S false))
    (full : data.IsFull) (epsilon : ℝ) :
    KernelPairEquivariantB data wf S (leaf.stepKernel full d epsilon) :=
  fun _ _ pair hh s => twoSidedLeaf_stepKernel_apply_of_emptyPairB leaf full epsilon pair hh s

theorem selectedOPairEquivariant_ofB {source child : MoleculeData}
    (deletion : ODeletion source child)
    (old : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Edge) (epsilon : ℝ) :
    SelectedOPairEquivariantB (d := d) deletion old epsilon :=
  fun _ _ pair anchor s theta =>
    ⟨normalThreeFlux_of_anchor deletion old s _ (anchor s) theta,
      normalThreeRestore_of_emptyPairB deletion pair old epsilon s (anchor s) theta⟩

/-- The selected C node intertwines every empty pair, in both geometries,
with no anchor hypothesis (H2: `normalCStepFlux_of_emptyPairB`,
`normalCStepRestore_of_emptyPairB`). -/
theorem selectedCPairEquivariant_ofB (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (full : source.IsFull)
    (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry source site) (epsilon : ℝ) :
    SelectedCPairEquivariantB (d := d) source wf site full kind shape geometry epsilon :=
  fun _ _ pair s theta =>
    ⟨normalCStepFlux_of_emptyPairB source wf site full kind shape geometry pair s theta,
      normalCStepRestore_of_emptyPairB source wf site full kind shape geometry epsilon pair s
        theta⟩

end Discharge

/-! ## Incoming witnesses have nonempty anchors -/

section AnchorsWitness

open MixedFixedRootComposition.ThirtyThreeB (OrientationsB IncomingWitnessB)

/-- The restoration of a selected normal O node reads every source edge at
its whole-target chart coordinate: a free-output coordinate or the partner
phase. -/
theorem normalThreeRestore_fst_applyB {source target : MoleculeData}
    (deletion : ODeletion source target) {d : ℕ}
    (old : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Edge) (epsilon : ℝ)
    (u : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source
      deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) (e : source.incidence.Edge) :
    (ActualNormalThreeAngularChart.restore deletion old epsilon u theta).1 e =
      Sum.elim u.1 (fun _ => normalThreePhaseB deletion old epsilon u theta)
        ((ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm
          (deletion.edgeMap e)) :=
  deletedWholeStateEquiv_fst_apply deletion u _ (deletion.edgeMap e)

/-- **The anchor of an incoming witness is no empty end.** At a selected
normal O node the witness reads the anchor `choices.1` at one incoming port of
the deleted site, for every state and angle. The restoration reads that port
at a coordinate of the whole-target chart: not the partner phase (it moves
with the fresh partner velocity while the anchor does not), so a free-output
coordinate, which is the anchor by phase separation; and a nonempty source
edge (a port) never reads an empty end of the free output. -/
theorem anchor_ne_emptyEnd_of_witnessB {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (next : CoSpineB free)
    (choices : ChoicesB (CoSpineB.normalSelect deletion shape free next))
    (orientations : OrientationsB (CoSpineB.normalSelect deletion shape free next))
    (witness : IncomingWitnessB (CoSpineB.normalSelect deletion shape free next) choices
      orientations) :
    (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.edgeForm choices.1 ≠ .emptyEnd := by
  intro empty
  let normal : HardSphere.CollisionNormal 1 :=
    ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simp⟩
  have key : ∀ port : source.incidence.Port,
      (∀ (u : Definition73AllEdgeRealAssociatedVariables 1 (generalCutOutputData source
          deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence)
        (theta : ActualNormalThreeAngularChart.AngularVariables 1),
        (ActualNormalThreeAngularChart.restore deletion choices.1 0 u theta).1
          (source.incidence.portEdge port) = u.1 choices.1) → False := by
    intro port read
    have nonempty : source.incidence.edgeForm (source.incidence.portEdge port) ≠ .emptyEnd :=
      source.incidence.portEdge_ne_emptyEnd deletion.sourceWellFormed.linePathWellFormed port
    cases split : (ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm
        (deletion.edgeMap (source.incidence.portEdge port)) with
    | inl f =>
        have same : f = choices.1 := edge_eq_of_phase_eqB fun u => by
          have r := read u (0, (normal, 0))
          rw [normalThreeRestore_fst_applyB, split, Sum.elim_inl] at r
          exact r
        exact deletedFullFreeEdgeEquiv_symm_edgeMap_nonempty deletion _ nonempty f split
          (same ▸ empty)
    | inr extra =>
        let u : Definition73AllEdgeRealAssociatedVariables 1 (generalCutOutputData source
            deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence :=
          (fun _ => 0, fun _ => 0)
        have r₀ := read u (0, (normal, 0))
        have r₁ := read u (0, (normal, (normal : Velocity 1)))
        rw [normalThreeRestore_fst_applyB, split, Sum.elim_inr] at r₀ r₁
        have v₀ := congrArg Prod.snd r₀
        have v₁ := congrArg Prod.snd r₁
        have zero : (normal : Velocity 1) = 0 := v₁.trans v₀.symm
        have unit : ‖(normal : Velocity 1)‖ = 1 := mem_sphere_zero_iff_norm.mp normal.2
        rw [zero, norm_zero] at unit
        exact zero_ne_one unit
  obtain ⟨w, -⟩ := witness
  cases h : orientations.1
  · exact key (canonicalFamily deletion.sourceWellFormed deletion.site.atom).bottomFirst
      fun u theta => by
        have r := w 1 0 u theta
        simp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair, h,
          Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at r
        exact r.1
  · exact key (canonicalFamily deletion.sourceWellFormed deletion.site.atom).bottomSecond
      fun u theta => by
        have r := w 1 0 u theta
        simp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair, h,
          ↓reduceIte, Prod.mk.injEq] at r
        exact r.2

/-- **Incoming witnesses have nonempty anchors**: at every selected normal O
node of a co-spine with incoming-witness choices, the anchor is no empty end
of the free output. -/
theorem anchorsNonEmpty_of_incomingWitnessB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (witness : IncomingWitnessB spine choices orientations) :
    AnchorsNonEmptyB spine choices := by
  induction spine with
  | leaf => trivial
  | kept selection step free next ih => exact ih choices orientations witness
  | thirtyThreeB selection leaf free next ih => exact ih choices orientations witness
  | normalSelect deletion shape free next ih =>
      exact ⟨anchor_ne_emptyEnd_of_witnessB deletion shape free next choices orientations witness,
        ih choices.2 orientations.2 witness.2⟩
  | collisionSelect wf site kind shape free next ih => exact ih choices.2 orientations witness

end AnchorsWitness

/-! ## Along the actual prefix -/

section Prefix

open HardSphere.Proposition97Qualified MixedFixedRootComposition.Reorder.Word

variable {T : MoleculeData} {d : ℕ}

private theorem node_spine_heqB (R : FreeRemainder T)
    (node' node : PeelNodeB R.data R.wf) (sameNode : node' = node)
    (next' : CoSpineBOn (R.peel node'.selection).data (R.peel node'.selection).wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (sameNext : HEq next' next) :
    HEq (⟨.cut node'.selection next'.1 (.leaf _ _), node'.node next'.1 next'.2⟩ :
      CoSpineBOn R.data R.wf)
      (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
        CoSpineBOn R.data R.wf) := by
  cases sameNode
  cases eq_of_heq sameNext
  exact HEq.rfl

theorem jointMeasurable_transportB {R R' : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {S' : CoSpineBOn R'.data R'.wf} {current : CPSAtB d R S} {current' : CPSAtB d R' S'}
    (sameR : R = R') (sameS : HEq S S') (same : HEq current current')
    (measurable : current.JointMeasurable) : current'.JointMeasurable := by
  cases sameR
  cases eq_of_heq sameS
  cases eq_of_heq same
  exact measurable

theorem anchors_transportB {R R' : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {S' : CoSpineBOn R'.data R'.wf} {current : CPSAtB d R S} {current' : CPSAtB d R' S'}
    (sameR : R = R') (sameS : HEq S S') (same : HEq current current')
    (anchors : AnchorsNonEmptyB S.2 current.choices) : AnchorsNonEmptyB S'.2 current'.choices := by
  cases sameR
  cases eq_of_heq sameS
  cases eq_of_heq same
  exact anchors

variable (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Every actual prefix package is countably additive.** -/
theorem actual_prefix_additiveB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) :
    ∀ n (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0),
      LiftAdditiveB (actualPrefixB p output leaf select noTwo choices theta Q originalSupport n
        bound).1
  | 0, _ => fun _ _ _ _ => rfl
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        bound.resolve_right (by omega)
      have previousAdditive := actual_prefix_additiveB output leaf select noTwo choices theta Q
        originalSupport n (Or.inl (by omega))
      let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
      let previous := actualRun n (Or.inl (by omega))
      let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
      let exposed := actual_build_prefix_headB output leaf select noTwo n more
      let node := Classical.choose exposed
      let remainder := Classical.choose_spec exposed
      let sameR := Classical.choose remainder
      let facts := Classical.choose_spec remainder
      let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
        Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
          CoSpineBOn R.data R.wf) sameR)
            (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
      let head := previous.1.reindexSpine facts.2.1
      have nodeRead := actual_prefix_step_readbackB p output leaf select noTwo choices theta Q
        originalSupport n more
      change ActualPrefixNodeCasesB R.data R.wf node ∧
        HEq next (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) ∧
        HEq head previous.1 ∧ _ ∧
        AfterActualNodeReadbackB R node next p.epsilon head
          (actualRun (n + 1) (Or.inl more)).1 at nodeRead
      obtain ⟨-, nextSpine, headPrevious, -, readback⟩ := nodeRead
      have headSpine : HEq (actualBuildPrefixSpineB output leaf select noTwo n)
          (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
            CoSpineBOn R.data R.wf) := heq_of_eq facts.2.1
      have headAdditive : LiftAdditiveB head :=
        liftAdditiveB_transport rfl headSpine headPrevious.symm previousAdditive
      have headMeasurable : head.JointMeasurable :=
        jointMeasurable_transportB rfl headSpine headPrevious.symm previous.2.joint_measurable
      unfold AfterActualNodeReadbackB at readback
      rcases readback with kept | thirtyThreeB | selectedO | selectedC
      · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let step : KeptStep R.data R.wf selection :=
          Classical.choose (Classical.choose_spec certificate)
        change node = PeelNodeB.ofKept selection step at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftAdditiveB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterKept_additiveB R selection step next' p.epsilon head'
            (jointMeasurable_transportB rfl spineRead.symm headRead.symm headMeasurable)
            (liftAdditiveB_transport rfl spineRead.symm headRead.symm headAdditive))
      · rcases thirtyThreeB with
          ⟨-, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false) :=
          Classical.choose (Classical.choose_spec certificate)
        change node = ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩
          at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftAdditiveB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterThirtyThreeB_additiveB R selection leaf33 next' p.epsilon head'
            (jointMeasurable_transportB rfl spineRead.symm headRead.symm headMeasurable)
            (liftAdditiveB_transport rfl spineRead.symm headRead.symm headAdditive))
      · rcases selectedO with
          ⟨-, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let child := Classical.choose certificate
        let deletion : ODeletion R.data child := Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase deletion.site.atom,
          fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftAdditiveB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterSelectedO_additiveB R deletion shape next' p.epsilon head'
            (liftAdditiveB_transport rfl spineRead.symm headRead.symm headAdditive))
      · rcases selectedC with
          ⟨-, -, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let site := Classical.choose certificate
        let kind : R.data.incidence.atomKind site = .C :=
          Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase site,
          fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftAdditiveB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterSelectedC_additiveB R site kind shape next' p.epsilon head'
            (liftAdditiveB_transport rfl spineRead.symm headRead.symm headAdditive))

/-- **Every actual prefix package is equivariant under the substitution of
empty ends, read through the prefix reader**, and keeps the anchors of its
selected O nodes nonempty, given nonempty anchors of the whole spine. -/
theorem actual_prefix_equivariantB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon)
    (anchors : AnchorsNonEmptyB (outputCoSpineBCore output leaf select noTwo).2 choices) :
    ∀ n (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0),
      LiftEquivariantB (actualPrefixB p output leaf select noTwo choices theta Q originalSupport n
          bound).1 (actualBuildPrefixOriginalEdgeB output leaf select noTwo n) ∧
        AnchorsNonEmptyB (actualBuildPrefixSpineB output leaf select noTwo n).2
          (actualPrefixB p output leaf select noTwo choices theta Q originalSupport n
            bound).1.choices
  | 0, _ => ⟨fun _ _ _ _ _ _ _ => rfl, anchors⟩
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        bound.resolve_right (by omega)
      obtain ⟨previousEquivariant, previousAnchors⟩ := actual_prefix_equivariantB output leaf
        select noTwo choices theta Q originalSupport anchors n (Or.inl (by omega))
      let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
      let previous := actualRun n (Or.inl (by omega))
      let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
      let ρ := actualBuildPrefixOriginalEdgeB output leaf select noTwo n
      have reflect := prefix_reader_reflectB output leaf select noTwo n (Or.inl (by omega))
      let exposed := actual_build_prefix_headB output leaf select noTwo n more
      let node := Classical.choose exposed
      let remainder := Classical.choose_spec exposed
      let sameR := Classical.choose remainder
      let facts := Classical.choose_spec remainder
      let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
        Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
          CoSpineBOn R.data R.wf) sameR)
            (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
      let head := previous.1.reindexSpine facts.2.1
      have nodeRead := actual_prefix_step_readbackB p output leaf select noTwo choices theta Q
        originalSupport n more
      change ActualPrefixNodeCasesB R.data R.wf node ∧
        HEq next (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) ∧
        HEq head previous.1 ∧ _ ∧
        AfterActualNodeReadbackB R node next p.epsilon head
          (actualRun (n + 1) (Or.inl more)).1 at nodeRead
      obtain ⟨-, nextSpine, headPrevious, -, readback⟩ := nodeRead
      have headSpine : HEq (actualBuildPrefixSpineB output leaf select noTwo n)
          (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
            CoSpineBOn R.data R.wf) := heq_of_eq facts.2.1
      have headEquivariant : LiftEquivariantB head ρ :=
        liftEquivariantB_transport rfl headSpine headPrevious.symm HEq.rfl previousEquivariant
      have headAnchors : AnchorsNonEmptyB
          (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
            CoSpineBOn R.data R.wf).2 head.choices :=
        anchors_transportB rfl headSpine headPrevious.symm previousAnchors
      have headMeasurable : head.JointMeasurable :=
        jointMeasurable_transportB rfl headSpine headPrevious.symm previous.2.joint_measurable
      have readerStep := prefix_reader_stepB output leaf select noTwo n more
      unfold AfterActualNodeReadbackB at readback
      rcases readback with kept | thirtyThreeB | selectedO | selectedC'
      · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let step : KeptStep R.data R.wf selection :=
          Classical.choose (Classical.choose_spec certificate)
        change node = PeelNodeB.ofKept selection step at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        have selectionEq : node.selection = selection := congrArg PeelNodeB.selection nodeEq
        have readerEq := readerStep.trans (congr_arg_heq (fun sel : Finset R.data.incidence.Atom =>
          fun f : (R.peel sel).data.incidence.Edge => ρ
            (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf sel R.full f))
          selectionEq)
        have head'Anchors := anchors_transportB rfl spineRead.symm headRead.symm headAnchors
        refine ⟨liftEquivariantB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          readerEq.symm (afterKept_equivariantB R selection step next' p.epsilon head'
            (jointMeasurable_transportB rfl spineRead.symm headRead.symm headMeasurable) ρ reflect
            (liftEquivariantB_transport rfl spineRead.symm headRead.symm HEq.rfl headEquivariant)
            (kernelPairEquivariant_keptB step R.full p.epsilon)), ?_⟩
        exact anchors_transportB remainderEq (nextRead.trans nextSpine) afterRead.symm
          (S := next') (current := head'.afterKept R selection step next' p.epsilon) head'Anchors
      · rcases thirtyThreeB with
          ⟨-, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false) :=
          Classical.choose (Classical.choose_spec certificate)
        change node = ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩
          at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        have selectionEq : node.selection = selection := congrArg PeelNodeB.selection nodeEq
        have readerEq := readerStep.trans (congr_arg_heq (fun sel : Finset R.data.incidence.Atom =>
          fun f : (R.peel sel).data.incidence.Edge => ρ
            (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf sel R.full f))
          selectionEq)
        have head'Anchors := anchors_transportB rfl spineRead.symm headRead.symm headAnchors
        refine ⟨liftEquivariantB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          readerEq.symm (afterThirtyThreeB_equivariantB R selection leaf33 next' p.epsilon head'
            (jointMeasurable_transportB rfl spineRead.symm headRead.symm headMeasurable) ρ reflect
            (liftEquivariantB_transport rfl spineRead.symm headRead.symm HEq.rfl headEquivariant)
            (kernelPairEquivariant_thirtyThreeB leaf33 R.full p.epsilon)), ?_⟩
        exact anchors_transportB remainderEq (nextRead.trans nextSpine) afterRead.symm
          (S := next') (current := head'.afterThirtyThreeB R selection leaf33 next' p.epsilon)
          head'Anchors
      · rcases selectedO with
          ⟨-, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let child := Classical.choose certificate
        let deletion : ODeletion R.data child := Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase deletion.site.atom,
          fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        have selectionEq : node.selection = Finset.univ.erase deletion.site.atom :=
          congrArg PeelNodeB.selection nodeEq
        have readerEq := readerStep.trans (congr_arg_heq (fun sel : Finset R.data.incidence.Atom =>
          fun f : (R.peel sel).data.incidence.Edge => ρ
            (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf sel R.full f))
          selectionEq)
        have head'Anchors := anchors_transportB rfl spineRead.symm headRead.symm headAnchors
        obtain ⟨anchorHere, anchorsRest⟩ := head'Anchors
        refine ⟨liftEquivariantB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          readerEq.symm (afterSelectedO_equivariantB R deletion shape next' p.epsilon head' ρ
            reflect
            (liftEquivariantB_transport rfl spineRead.symm headRead.symm HEq.rfl headEquivariant)
            anchorHere (selectedOPairEquivariant_ofB deletion head'.choices.1 p.epsilon)), ?_⟩
        exact anchors_transportB remainderEq (nextRead.trans nextSpine) afterRead.symm
          (S := next') (current := head'.afterSelectedO R deletion shape next' p.epsilon)
          anchorsRest
      · rcases selectedC' with
          ⟨-, -, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let site := Classical.choose certificate
        let kind : R.data.incidence.atomKind site = .C :=
          Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase site,
          fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
        have spineRead := node_spine_heqB R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        have selectionEq : node.selection = Finset.univ.erase site :=
          congrArg PeelNodeB.selection nodeEq
        have readerEq := readerStep.trans (congr_arg_heq (fun sel : Finset R.data.incidence.Atom =>
          fun f : (R.peel sel).data.incidence.Edge => ρ
            (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf sel R.full f))
          selectionEq)
        have head'Anchors := anchors_transportB rfl spineRead.symm headRead.symm headAnchors
        refine ⟨liftEquivariantB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          readerEq.symm (afterSelectedC_equivariantB R site kind shape next' p.epsilon head' ρ
            reflect
            (liftEquivariantB_transport rfl spineRead.symm headRead.symm HEq.rfl headEquivariant)
            (selectedCPairEquivariant_ofB R.data R.wf site R.full kind shape head'.choices.1
              p.epsilon)), ?_⟩
        exact anchors_transportB remainderEq (nextRead.trans nextSpine) afterRead.symm
          (S := next') (current := head'.afterSelectedC R site kind shape next' p.epsilon)
          head'Anchors

/-- **At incoming-witness choices every actual prefix package is equivariant**
under the substitution of empty ends, read through the prefix reader: the
witness gives nonempty anchors (`anchorsNonEmpty_of_incomingWitnessB`). -/
theorem actual_prefix_equivariant_of_witnessB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : MixedFixedRootComposition.ThirtyThreeB.OrientationsB
      (outputCoSpineBCore output leaf select noTwo).2)
    (witness : MixedFixedRootComposition.ThirtyThreeB.IncomingWitnessB
      (outputCoSpineBCore output leaf select noTwo).2 choices orientations)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon)
    (n : ℕ) (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    LiftEquivariantB (actualPrefixB p output leaf select noTwo choices theta Q originalSupport n
      bound).1 (actualBuildPrefixOriginalEdgeB output leaf select noTwo n) :=
  (actual_prefix_equivariantB p output leaf select noTwo choices theta Q originalSupport
    (anchorsNonEmpty_of_incomingWitnessB _ choices orientations witness) n bound).1

end Prefix

end

end Boltzmann.Estimates.Section92ActualEmptyEndLiftB
