module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWord
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderRestoration

/-!
# The leaf pairing of (9.66) for an actual qualified word: algebra

Locked arXiv:2408.07818v3, (9.65)–(9.66) and (9.69)–(9.75) (printed
pp. 87–88), Definition 3.10 and Proposition 8.13 (pp. 28, 72).

Operations on the leaf pairing `wordPairing` (the remaining operator
`I^{¬N{3}}` of a word leaf, read back on the ORIGINAL source by the actual
deletion clock restoration inside the leaf's original cell) used by the (9.75)
assembly:

* `measurable_wordPairing`: joint measurability in the selected angles when the
  test depends measurably on them;
* `wordPairing_mono` and `wordPairing_const_mul` (finite constant);
* `wordPairing_eq_expansion`: the pairing evaluates its test at the
  deterministic reconstruction `prefixContactExpansion` of the target state,
  on the restoration's contact support;
* `measurableSet_allEdgeCell`, `measurableSet_wordReadbackGraph` and
  `measurable_incomingFluxProduct`: measurability of the leaf cell, of the
  source parameter graph and of a physical incoming-flux product;
* `lintegral_pi_angularMeasure`: Tonelli on a finite named product of angular
  variables, normals outermost, then clocks, then partner velocities.

No estimate and no almost-everywhere statement is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNormalThreeAngularChart ActualODeletionContactReconstruction
open scoped ENNReal BigOperators

noncomputable section

/-! ## Finite named angular products -/

/-- Split a finite named tuple of angular variables into its normals, clocks
and partner velocities. -/
def namedAngularSplit (I : Type*) [Fintype I] (d : ℕ) :
    (I → AngularVariables d) ≃ᵐ
      (I → HardSphere.CollisionNormal d) × ((I → ℝ) × (I → Velocity d)) :=
  (MeasurableEquiv.arrowProdEquivProdArrow
      ℝ (HardSphere.CollisionNormal d × Velocity d) I).trans
    (((MeasurableEquiv.refl (I → ℝ)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow
        (HardSphere.CollisionNormal d) (Velocity d) I)).trans
      ((MeasurableEquiv.prodAssoc :
          ((I → ℝ) × (I → HardSphere.CollisionNormal d)) × (I → Velocity d) ≃ᵐ
            (I → ℝ) × ((I → HardSphere.CollisionNormal d) × (I → Velocity d))).symm.trans
        (((MeasurableEquiv.prodComm :
            (I → ℝ) × (I → HardSphere.CollisionNormal d) ≃ᵐ
              (I → HardSphere.CollisionNormal d) × (I → ℝ)).prodCongr
          (MeasurableEquiv.refl (I → Velocity d))).trans
            (MeasurableEquiv.prodAssoc :
              ((I → HardSphere.CollisionNormal d) × (I → ℝ)) × (I → Velocity d) ≃ᵐ
                (I → HardSphere.CollisionNormal d) × ((I → ℝ) × (I → Velocity d))))))

theorem namedAngularSplit_symm_apply (I : Type*) [Fintype I] (d : ℕ)
    (omega : I → HardSphere.CollisionNormal d) (time : I → ℝ) (velocity : I → Velocity d) :
    (namedAngularSplit I d).symm (omega, (time, velocity)) =
      fun i => (time i, (omega i, velocity i)) := rfl

/-- The split is measure preserving, without any normalization. -/
theorem measurePreserving_namedAngularSplit (I : Type*) [Fintype I] (d : ℕ) :
    MeasurePreserving (namedAngularSplit I d)
      (Measure.pi (fun _ : I => angularMeasure d))
      ((Measure.pi (fun _ : I => HardSphere.collisionSphereMeasure d)).prod
        ((Measure.pi (fun _ : I => (volume : Measure ℝ))).prod
          (Measure.pi (fun _ : I => (volume : Measure (Velocity d)))))) := by
  let T := I → ℝ
  let N := I → HardSphere.CollisionNormal d
  let V := I → Velocity d
  let timeMeasure : Measure T := Measure.pi (fun _ : I => (volume : Measure ℝ))
  let normalMeasure : Measure N :=
    Measure.pi (fun _ : I => HardSphere.collisionSphereMeasure d)
  let velocityMeasure : Measure V :=
    Measure.pi (fun _ : I => (volume : Measure (Velocity d)))
  letI : SigmaFinite ((HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d))) := by infer_instance
  letI : ∀ _ : I, SigmaFinite ((HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d))) := fun _ => inferInstance
  letI : SigmaFinite timeMeasure := by dsimp only [timeMeasure]; infer_instance
  letI : SigmaFinite normalMeasure := by dsimp only [normalMeasure]; infer_instance
  letI : SigmaFinite velocityMeasure := by dsimp only [velocityMeasure]; infer_instance
  have splitTime := measurePreserving_arrowProdEquivProdArrow
    ℝ (HardSphere.CollisionNormal d × Velocity d) I
    (fun _ : I => (volume : Measure ℝ))
    (fun _ : I => (HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d)))
  have splitNormal := (MeasurePreserving.id timeMeasure).prod
    (measurePreserving_arrowProdEquivProdArrow
      (HardSphere.CollisionNormal d) (Velocity d) I
      (fun _ : I => HardSphere.collisionSphereMeasure d)
      (fun _ : I => (volume : Measure (Velocity d))))
  have unassociate := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : (T × N) × V ≃ᵐ T × (N × V))
    (measurePreserving_prodAssoc timeMeasure normalMeasure velocityMeasure)
  have swap := (Measure.measurePreserving_swap
    (μ := timeMeasure) (ν := normalMeasure)).prod
      (MeasurePreserving.id velocityMeasure)
  have associate := measurePreserving_prodAssoc normalMeasure timeMeasure velocityMeasure
  have result := associate.comp (swap.comp (unassociate.comp (splitNormal.comp splitTime)))
  refine result.congr (namedAngularSplit I d).measurable ?_
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- **Tonelli on a finite named angular product**: normals outermost, then all
clocks, then all partner velocities. -/
theorem lintegral_pi_angularMeasure (I : Type*) [Fintype I] (d : ℕ)
    (F : (I → AngularVariables d) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ named, F named ∂Measure.pi (fun _ : I => angularMeasure d)) =
      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
        F (fun i => (time i, (omega i, velocity i)))
          ∂Measure.pi (fun _ : I => (volume : Measure (Velocity d)))
          ∂Measure.pi (fun _ : I => (volume : Measure ℝ))
          ∂Measure.pi (fun _ : I => HardSphere.collisionSphereMeasure d) := by
  rw [(measurePreserving_namedAngularSplit I d).symm.lintegral_map_equiv F]
  rw [lintegral_prod (fun z => F ((namedAngularSplit I d).symm z))
    (hF.comp (namedAngularSplit I d).symm.measurable).aemeasurable]
  apply lintegral_congr
  intro omega
  rw [lintegral_prod (fun z => F ((namedAngularSplit I d).symm (omega, z)))
    ((hF.comp (namedAngularSplit I d).symm.measurable).comp
      (measurable_const.prodMk measurable_id)).aemeasurable]
  rfl

/-! ## Physical incoming-flux products -/

/-- A finite product of physical incoming cross sections is measurable on the
all-edge carrier. -/
theorem measurable_incomingFluxProduct {M : RawIncidence} {d : ℕ}
    (atoms : Finset M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      ∏ atom ∈ atoms, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact Finset.measurable_prod atoms fun atom _ => measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((presentations atom).measurable_incomingPhasePair.comp measurable_fst))

/-! ## The leaf pairing -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

theorem measurableSet_allEdgeCell (output : Output constants input) (leaf : Leaf output.word) :
    MeasurableSet (allEdgeCell (d := d) output leaf) :=
  (measurableSet_originalCell input output.word leaf).preimage
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm.measurable

/-- The source parameter graph of a word leaf is measurable. -/
theorem measurableSet_wordReadbackGraph (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    MeasurableSet (wordReadbackGraph output leaf no33B choices orientations
      sourcePresentations) := by
  have regular : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ atom : source.molecule.data.incidence.Atom, state ∈
          (sourcePresentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (sourcePresentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact (regular.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst
      ((measurable_parameterReader (wordSpine output leaf no33B).2 d choices orientations
        (targetFull output leaf) epsilon).comp
        ((ODeletionPrefix.measurable_stateTransport (output.word.trace leaf.1)).comp
          measurable_snd)))

/-- The cell-restricted test of a measurable joint test is jointly measurable. -/
private theorem measurable_cellTest (output : Output constants input) (leaf : Leaf output.word)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun point : Theta × Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence =>
      (allEdgeCell output leaf).indicator (fun state => H (point.1, state)) point.2) := by
  simp only [Set.indicator_apply]
  exact Measurable.ite ((measurableSet_allEdgeCell output leaf).preimage measurable_snd) hH
    measurable_const

/-- **The leaf pairing is jointly measurable in the selected angles** when the
test depends measurably on them. -/
theorem measurable_wordPairing (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    {H : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) →
        ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun theta => wordPairing output leaf no33B choices sourceSchedule
      sourcePresentations theta (fun obs => H (theta, obs))) := by
  have cell := measurable_cellTest output leaf
    (Theta := Angles (wordSpine output leaf no33B).2 d × ℝ≥0∞)
    (H := fun point => H (point.1.1, (point.1.2, point.2)))
    (hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have restored := measurable_restoredObservable_parameter (output.word.trace leaf.1)
    sourceSchedule sourcePresentations epsilon cell
  have outer : Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) =>
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
        ((allEdgeCell output leaf).indicator (fun state => H (point.1, (point.2.1, state))))
        point.2.2) :=
    restored.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact measurable_unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf)
    d epsilon outer

/-- **The leaf pairing is monotone** in a measurable test. -/
theorem wordPairing_mono (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    {W V : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hW : Measurable W) (hV : Measurable V) (hle : ∀ obs, W obs ≤ V obs) :
    wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta W ≤
      wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta V := by
  unfold wordPairing
  apply unweighted_mono _ d epsilon _ choices theta
  intro obs
  have hWcell : Measurable ((allEdgeCell output leaf).indicator (fun state => W (obs.1, state))) :=
    (hW.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCell output leaf)
  have hVcell : Measurable ((allEdgeCell output leaf).indicator (fun state => V (obs.1, state))) :=
    (hV.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCell output leaf)
  refine restoredObservable_mono (output.word.trace leaf.1) sourceSchedule sourcePresentations
    epsilon hWcell hVcell (fun state => ?_) obs.2
  by_cases member : state ∈ allEdgeCell output leaf
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    exact hle _
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member]

/-- The cell restriction commutes with a constant factor. -/
theorem allEdgeCell_indicator_const_mul (output : Output constants input) (leaf : Leaf output.word)
    (c : ℝ≥0∞)
    (F : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞) :
    (allEdgeCell output leaf).indicator (fun state => c * F state) =
      fun state => c * (allEdgeCell output leaf).indicator F state := by
  funext state
  by_cases member : state ∈ allEdgeCell output leaf
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]

/-- **A finite constant factor leaves the leaf pairing.** -/
theorem wordPairing_const_mul (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : Angles (wordSpine output leaf no33B).2 d) (c : ℝ≥0∞) (finite : c ≠ ⊤)
    {W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hW : Measurable W) :
    wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta
        (fun obs => c * W obs) =
      c * wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta W := by
  unfold wordPairing
  rw [← unweighted_const_mul _ d epsilon c finite]
  congr 1
  funext obs
  have hcell : Measurable ((allEdgeCell output leaf).indicator (fun state => W (obs.1, state))) :=
    (hW.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCell output leaf)
  rw [allEdgeCell_indicator_const_mul output leaf c (fun state => W (obs.1, state))]
  exact congrFun (restoredObservable_const_mul (output.word.trace leaf.1) sourceSchedule
    sourcePresentations epsilon c _ hcell) obs.2

/-- **The leaf pairing evaluates its test at the deterministic reconstruction**
of the target state, on the restoration's contact support. -/
theorem wordPairing_eq_expansion (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    {W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hW : Measurable W) :
    wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta W =
      unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d epsilon theta
        (fun obs => (prefixContactSupport (output.word.trace leaf.1) sourcePresentations
            epsilon).indicator
          (fun state => (allEdgeCell output leaf).indicator (fun original => W (obs.1, original))
            (prefixContactExpansion (output.word.trace leaf.1) sourcePresentations epsilon state))
          obs.2) := by
  unfold wordPairing
  congr 1
  funext obs
  have hcell : Measurable ((allEdgeCell output leaf).indicator (fun state => W (obs.1, state))) :=
    (hW.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCell output leaf)
  rw [restoredObservable_eq_indicator (output.word.trace leaf.1) sourceSchedule
    sourcePresentations epsilon _ hcell]

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
