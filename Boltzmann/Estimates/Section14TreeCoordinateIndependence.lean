module

public import Boltzmann.Estimates.Section14RootedBoundaryInputIntegral
public import Boltzmann.Estimates.Section14SignedTreeBoltzmannRecurrence
public import Boltzmann.Estimates.Section14TreeBranchClassInput
public import Boltzmann.Molecule.Section14TreeRootAnchorOrder

/-! # Proposition 14.4: inherited coordinates in the actual first-layer tree recursion -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical MeasureTheory Kinetic
open scoped ENNReal InnerProductSpace
noncomputable section

private def CoordinateIndependentAt {d : ℕ} (tau : PositiveLayerWidth)
    (input : PhasePoint d → ℝ) (n : ℕ) : Prop :=
  ∀ {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (time : ℝ), time ≤ (tau.val : ℝ) → ∀ rootPhase,
      M.section14ZeroTreeInputIntegral tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants tree.rhoZero
        schedule presentations tau time (fun _ => input) rootPhase = tree.canonicalZeroInput tau time input rootPhase

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

private theorem branch_eq_class {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (ih : ∀ m < n, CoordinateIndependentAt tau input m)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (slot intrinsic : Fin 2)
    (samePort :
      let R := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
      let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom R).symm (presentations R)
      (if slot = 0 then p.bottomFirst else p.bottomSecond) =
        (if intrinsic = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond))
    (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    M.section14OriginalSignedBranchInputIntegral tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants tree.rhoZero
      schedule presentations slot tau time input rootPhase =
        section14TreeBranchSignedInput (tree.rootBranchClass intrinsic) tau time input rootPhase := by
  let R := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
  let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom R).symm (presentations R)
  cases occupied : M.section14OriginalChildAtSlot R p slot with
  | none =>
      dsimp only [R] at occupied
      have classRead := tree.rootBranchClass_of_bottomPort_eq p slot intrinsic samePort
      have absent : tree.rootBranchClass intrinsic = none := by
        split at classRead
        · exact classRead
        · rename_i child found
          have impossible := occupied.symm.trans found
          cases impossible
      rw [absent]
      exact M.section14OriginalSignedBranchInputIntegral_none tree.uniqueRoot tree.connected tree.hasAtom
        tree.allDescendants tree.rhoZero schedule presentations slot occupied tau time input rootPhase
  | some child =>
      dsimp only [R] at occupied
      have classRead := tree.rootBranchClass_of_bottomPort_eq p slot intrinsic samePort
      let edge := M.data.incidence.portEdge (if slot = 0 then p.bottomFirst else p.bottomSecond)
      let via := (M.section14OriginalChildAtSlot_some_iff R p slot child).mp occupied
      let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed R child edge via
      let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed R child edge via
      let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed R child edge via
      let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
      let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed R child edge via
      let cr := Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child R tree.allDescendants tree.rhoZero
      let childOrder := Section14DescendantNativeCoordinates.childSchedule M tree.uniqueRoot tree.connected tree.hasAtom R child edge via schedule
      let childPorts := Section14DescendantNativeCoordinates.childPresentations M tree.uniqueRoot tree.connected tree.hasAtom R child edge via presentations
      let childTree := tree.child_member R child edge via
      have bounds := tree.child_order_bounds p slot child occupied
      have normalized := C.section14ZeroTreeInputIntegral_rootBoundary cu cc ch ca cr childOrder childPorts
        ((congrArg LayerBounds.ellLo (Section14DescendantSubmolecule.bounds_eq M.data M.wellFormed child)).trans tree.lowerLayer)
        ((congrArg LayerBounds.ellHi (Section14DescendantSubmolecule.bounds_eq M.data M.wellFormed child)).trans tree.upperLayer)
        (Section14DescendantSubmolecule.linkCount_zero M.data M.wellFormed child tree.noInitialLinks)
        hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange time input measurable spatial finite rootPhase
      have canonical : C.section14ZeroTreeInputIntegral cu cc ch ca cr childOrder childPorts tau time
          (fun _ => input) rootPhase = childTree.canonicalZeroInput tau time input rootPhase :=
        normalized.trans (ih _ bounds.2 childTree _ _ time upper rootPhase)
      have signed := M.section14OriginalSignedBranchInputIntegral_some tree.uniqueRoot tree.connected tree.hasAtom
        tree.allDescendants tree.rhoZero schedule presentations slot child occupied tau time input rootPhase
      have signedCanonical : M.section14OriginalSignedBranchInputIntegral tree.uniqueRoot tree.connected tree.hasAtom
          tree.allDescendants tree.rhoZero schedule presentations slot tau time input rootPhase =
            childTree.canonicalSignedZeroInput tau time input rootPhase :=
        signed.trans (congrArg (fun value : ℝ => (-1 : ℝ) ^ C.data.incidence.overlapAtoms.card * value) canonical)
      have selected : tree.rootBranchClass intrinsic = some ⟨(M.data.incidence.descendantsOf child).card,
          tree.childClass R child edge via⟩ := by
        split at classRead
        · rename_i absent
          have impossible := occupied.symm.trans absent
          cases impossible
        · rename_i actual found
          have equal : actual = child := Option.some.inj (found.symm.trans occupied)
          subst actual
          exact classRead
      rw [selected]
      exact signedCanonical.trans (section14TreeClassSignedInput_mk childTree hd positiveLayers betaPositive largeLayers
        tau timeBudget previous inRange time input measurable spatial finite rootPhase).symm

private theorem signed_eq_root_integral {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (ih : ∀ m < n, CoordinateIndependentAt tau input m)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
      M.section14ZeroTreeInputIntegral tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants tree.rhoZero
        schedule presentations tau time (fun _ => input) rootPhase =
      ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
        let kind := M.data.incidence.atomKind (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom)
        let pair := section14BoltzmannBranchPair kind rootPhase parameters
        (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
          (if parameters.1 ∈ Set.Ioo 0 time then
            section14TreeBranchSignedInput (tree.rootBranchClass 0) tau parameters.1 input pair.1 *
            section14TreeBranchSignedInput (tree.rootBranchClass 1) tau parameters.1 input pair.2 else 0)
        ∂Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d))) := by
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
  have actual := M.section14ZeroTreeInputIntegral_signed_boltzmann_recurrence tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget
    singleLayer previous inRange time upper input measurable spatial finite rootPhase
  have atRoot : schedule.atomAt index = R := originalOrder.atomAt_indexOf R
  have rootKind : B.data.incidence.atomKind (schedule.atomAt index) = M.data.incidence.atomKind R :=
    (congrArg B.data.incidence.atomKind atRoot).trans rfl
  apply actual.trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro parameters
  dsimp only
  change (if B.data.incidence.atomKind (schedule.atomAt index) = .O then -1 else 1) * _ * _ = _
  rw [rootKind]
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · have childUpper : parameters.1 ≤ (tau.val : ℝ) := le_trans (le_of_lt member.2) upper
    rcases tree.root_anchor_direct_or_swapped schedule presentations with direct | swapped
    · have first := branch_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree ih schedule presentations 0 0 direct.1.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).1
      have second := branch_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree ih schedule presentations 1 1 direct.1.2.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).2
      dsimp only [R] at first second ⊢
      simp only [direct.2, ite_true, ite_eq_left member, first, second]
    · have first := branch_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree ih schedule presentations 0 1 swapped.1.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).2
      have second := branch_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite tree ih schedule presentations 1 0 swapped.1.2.1 parameters.1 childUpper
        (section14BoltzmannBranchPair (M.data.incidence.atomKind R) rootPhase parameters).1
      dsimp only [R] at first second ⊢
      simp only [swapped.2, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, ite_eq_left member, Prod.swap, first, second]
      ring
  · simp only [ite_eq_right member, mul_zero]

/-- For an actual first-layer paper tree, every inherited execution order
and serial-port presentation gives the existing canonical integral.
The proof descends through the actual smaller child molecules, whose
coordinate equalities are proved by strong induction on the atom count.
Consumer: the physical original-class recurrence in P14.4, then P6.1/Theorem1. -/
theorem zeroInput_eq_canonical {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    M.section14ZeroTreeInputIntegral tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants tree.rhoZero
      schedule presentations tau time (fun _ => input) rootPhase = tree.canonicalZeroInput tau time input rootPhase := by
  have all (order : ℕ) : CoordinateIndependentAt tau input order := by
    induction order using Nat.strong_induction_on with
    | h order ih =>
      intro N actual actualSchedule actualPresentations t tUpper root
      have first := signed_eq_root_integral hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite actual ih actualSchedule actualPresentations t tUpper root
      have second := signed_eq_root_integral hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
        input measurable spatial finite actual ih actual.canonicalSchedule
        (N.section14RootBoundary actual.uniqueRoot actual.connected actual.hasAtom).section14CanonicalPresentations t tUpper root
      have signNonzero : (-1 : ℝ) ^ N.data.incidence.overlapAtoms.card ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ signNonzero (first.trans second.symm)
  exact all n tree schedule presentations time upper rootPhase


/-- The actual canonical signed integral obeys the original intrinsic
root-kind/two-child-class recursion. Every inherited child coordinate is
identified by the proved strong induction; no child-equality premise
remains. This is the physical single-class input for P14.4 and P6.1. -/
theorem canonicalSignedZeroInput_root_recurrence {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    tree.canonicalSignedZeroInput tau time input rootPhase =
      ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
        let kind := M.data.incidence.atomKind (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom)
        let pair := section14BoltzmannBranchPair kind rootPhase parameters
        (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
          (if parameters.1 ∈ Set.Ioo 0 time then
            section14TreeBranchSignedInput (tree.rootBranchClass 0) tau parameters.1 input pair.1 *
            section14TreeBranchSignedInput (tree.rootBranchClass 1) tau parameters.1 input pair.2 else 0)
        ∂Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d))) := by
  have ih : ∀ m < n, CoordinateIndependentAt tau input m := by
    intro m _ N child childSchedule childPresentations t tUpper phase
    exact zeroInput_eq_canonical hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
      input measurable spatial finite child childSchedule childPresentations t tUpper phase
  exact signed_eq_root_integral hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
    input measurable spatial finite tree ih tree.canonicalSchedule
    (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).section14CanonicalPresentations time upper rootPhase


/-- An actual inherited branch equals its intrinsic original class term,
including empty branches, once the actual bottom-port identity is given.
The child coordinate equality is proved internally. Consumer: transport
of actual root-integrand integrability into the P14.4 class sum, then P6.1. -/
theorem signedBranchInput_eq_class {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (schedule : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (slot intrinsic : Fin 2)
    (samePort :
      let R := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
      let p := (M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom R).symm (presentations R)
      (if slot = 0 then p.bottomFirst else p.bottomSecond) =
        (if intrinsic = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond))
    (time : ℝ) (upper : time ≤ (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    M.section14OriginalSignedBranchInputIntegral tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants tree.rhoZero
      schedule presentations slot tau time input rootPhase =
        section14TreeBranchSignedInput (tree.rootBranchClass intrinsic) tau time input rootPhase := by
  have ih : ∀ m < n, CoordinateIndependentAt tau input m := by
    intro m _ N child childSchedule childPresentations t tUpper phase
    exact zeroInput_eq_canonical hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
      input measurable spatial finite child childSchedule childPresentations t tUpper phase
  exact branch_eq_class hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
    input measurable spatial finite tree ih schedule presentations slot intrinsic samePort time upper rootPhase


end
end Boltzmann.Molecule.Section14DescendantTree
