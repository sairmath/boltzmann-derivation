module

public import Boltzmann.Estimates.Section14PhysicalRootIntegrandIntegrable
public import Boltzmann.Estimates.Section14TreeClassPhysicalRecurrence

/-! # Proposition 14.4: integrability of the physical original-class root term -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal InnerProductSpace
noncomputable section

/-- The literal positive-flux signed root integrand of two existing
original branch-class inputs. This names the expression in the proved
physical class recursion, without defining a new tree integral. -/
def section14TreeRootClassIntegrand {d : ℕ}
    (split : AtomKind × Section14TreeBranchClass × Section14TreeBranchClass)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) : ℝ :=
  let pair := section14BoltzmannBranchPair split.1 rootPhase parameters
  (if split.1 = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
    (if parameters.1 ∈ Set.Ioo 0 time then
      section14TreeBranchSignedInput split.2.1 tau parameters.1 input pair.1 *
      section14TreeBranchSignedInput split.2.2 tau parameters.1 input pair.2 else 0)

namespace Section14DescendantTree
variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The actual original tree's class-root expression is integrable at
every root phase. The proof transports already established whole-tree
integrability through its actual coordinates and the proved child-class
identification. Consumer: physical finite/infinite class sums in P14.4. -/
theorem integrable_rootClassIntegrand {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    Integrable (section14TreeRootClassIntegrand tree.rootSplit tau time input rootPhase)
      (Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) := by
  let R := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  let originalOrder := (M.section14RootBoundaryScheduleEquiv tree.uniqueRoot tree.connected tree.hasAtom).symm schedule
  let index := originalOrder.indexOf R
  let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom R).symm (presentations R)
  have singleLayer (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).val = 1 := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
    have lower := tree.lowerLayer
    have upper := tree.upperLayer
    omega
  have actual := M.integrable_section14SignedTreePhysicalRootIntegrand tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget
    singleLayer previous inRange time upper input measurable spatial finite rootPhase
  have atRoot : schedule.atomAt index = R := originalOrder.atomAt_indexOf R
  have rootKind : B.data.incidence.atomKind (schedule.atomAt index) = M.data.incidence.atomKind R :=
    (congrArg B.data.incidence.atomKind atRoot).trans rfl
  apply actual.congr
  apply Filter.Eventually.of_forall
  intro parameters
  dsimp only [section14TreeRootClassIntegrand, rootSplit]
  change (if B.data.incidence.atomKind (schedule.atomAt index) = .O then -1 else 1) * _ * _ = _
  rw [rootKind]
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · have childUpper : parameters.1 ≤ (tau.val : ℝ) := le_trans (le_of_lt member.2) upper
    rcases tree.root_anchor_direct_or_swapped schedule presentations with direct | swapped
    · have first := signedBranchInput_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree schedule presentations 0 0 direct.1.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).1
      have second := signedBranchInput_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree schedule presentations 1 1 direct.1.2.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).2
      dsimp only [R] at first second ⊢
      simp only [direct.2, ite_true, ite_eq_left member, first, second]
    · have first := signedBranchInput_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree schedule presentations 0 1 swapped.1.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).2
      have second := signedBranchInput_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree schedule presentations 1 0 swapped.1.2.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).1
      dsimp only [R] at first second ⊢
      simp only [swapped.2, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, ite_eq_left member, Prod.swap, first, second]
      ring
  · simp only [ite_eq_right member, mul_zero]

end Section14DescendantTree

/-- Every actual original quotient class has an integrable physical root
term. No integrability or coordinate comparison is supplied as a premise. -/
theorem integrable_section14TreeClassRootIntegrand {n : ℕ} (treeClass : Section14DescendantTreeClass n)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    Integrable (section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase)
      (Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) :=
  Section14DescendantTree.integrable_rootClassIntegrand hd positiveLayers betaPositive largeLayers tau timeBudget previous
    inRange input measurable spatial finite treeClass.out.2 treeClass.out.2.canonicalSchedule
    (treeClass.out.1.section14RootBoundary treeClass.out.2.uniqueRoot treeClass.out.2.connected
      treeClass.out.2.hasAtom).section14CanonicalPresentations time upper rootPhase

end
end Boltzmann.Molecule
