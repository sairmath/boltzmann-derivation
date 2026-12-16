module

public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch

/-!
# Further measurable restriction of a genuine physical open-gap word

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the fixed-branch source and inverse changes of variables in
(A.1)--(A.2). Restrict the EXISTING physical gated word by any measurable
set of full physical initial configurations. Its forward and inverse
maps, original labeling, both clocks and every coordinate are unchanged.

The exact new source is the old source intersected with the additional
gate; the exact new target is the old target intersected with its inverse
preimage. Both domains and maps are measurable. Forward preservation is
derived by restricting the existing pushforward identity and using the
partial inverse only on the source. The same source identity then proves
inverse preservation. Neither desired measure law is a new hypothesis.

The additional gate need not be a selected-flow support or a priority
piece. No support identification, branch partition, trajectory existence,
global physical volume law or transport integral identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- The SAME physical open-gap word with an additional initial gate.
The gate changes only the two partial-equivalence domains. -/
def definition73PhysicalOpenGapCollisionWordRestrict
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  (definition73PhysicalOpenGapCollisionWordBranch
    he labels initialClock queryClock word).restr extraGate

/-- The exact restricted source, without assuming that the extra gate
already lies inside the original source. -/
theorem definition73PhysicalOpenGapCollisionWordRestrict_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) :
    (definition73PhysicalOpenGapCollisionWordRestrict
      he labels initialClock queryClock word extraGate).source =
      (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock word).source ∩ extraGate := rfl

/-- The target retains the original target and the SAME inverse reader
of the additional source gate. -/
theorem definition73PhysicalOpenGapCollisionWordRestrict_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) :
    (definition73PhysicalOpenGapCollisionWordRestrict
      he labels initialClock queryClock word extraGate).target =
      (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock word).target ∩
      (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock word).symm ⁻¹' extraGate := rfl

/-- Both unchanged physical maps and both exact restricted domains are
measurable for every measurable additional gate. -/
theorem definition73PhysicalOpenGapCollisionWordRestrict_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) (gateMeasurable : MeasurableSet extraGate) :
    let branch := definition73PhysicalOpenGapCollisionWordRestrict
      he labels initialClock queryClock word extraGate
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have data := definition73PhysicalOpenGapCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  exact ⟨data.1, data.2.1, data.2.2.1.inter gateMeasurable,
    data.2.2.2.inter (gateMeasurable.preimage data.2.1)⟩

/-- Forward measure preservation on precisely the additional restricted
source and its corresponding inverse-preimage target. -/
theorem measurePreserving_definition73PhysicalOpenGapCollisionWordRestrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) (gateMeasurable : MeasurableSet extraGate) :
    let branch := definition73PhysicalOpenGapCollisionWordRestrict
      he labels initialClock queryClock word extraGate
    MeasurePreserving branch (volume.restrict branch.source)
      (volume.restrict branch.target) := by
  let branch := definition73PhysicalOpenGapCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  have data := definition73PhysicalOpenGapCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalOpenGapCollisionWordBranch_restrict
    hd he labels initialClock queryClock word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage data.2.1)
  rw [Measure.restrict_restrict
      ((gateMeasurable.preimage data.2.1).preimage data.1),
    Measure.restrict_restrict (gateMeasurable.preimage data.2.1)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' extraGate) ∩ branch.source =
      branch.source ∩ extraGate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ extraGate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' extraGate))
  simpa only [Set.inter_comm] using restricted

/-- Inverse measure preservation for the SAME further restricted branch,
derived from forward preservation and its genuine source left-inverse. -/
theorem measurePreserving_definition73PhysicalOpenGapCollisionWordRestrict_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (extraGate : Set (Configuration d M.lineCount)) (gateMeasurable : MeasurableSet extraGate) :
    let branch := definition73PhysicalOpenGapCollisionWordRestrict
      he labels initialClock queryClock word extraGate
    MeasurePreserving branch.symm (volume.restrict branch.target)
      (volume.restrict branch.source) := by
  let branch := definition73PhysicalOpenGapCollisionWordRestrict
    he labels initialClock queryClock word extraGate
  have data := definition73PhysicalOpenGapCollisionWordRestrict_measurableData
    he labels initialClock queryClock word extraGate gateMeasurable
  have forward := measurePreserving_definition73PhysicalOpenGapCollisionWordRestrict
    hd he labels initialClock queryClock word extraGate gateMeasurable
  refine ⟨data.2.1, ?_⟩
  change (volume.restrict branch.target).map branch.symm = volume.restrict branch.source
  rw [← forward.map_eq, Measure.map_map data.2.1 data.1]
  calc
    (volume.restrict branch.source).map (branch.symm ∘ branch) =
        (volume.restrict branch.source).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem data.2.2.1] with initial member
      exact branch.left_inv member
    _ = volume.restrict branch.source := Measure.map_id

end

end Boltzmann.Molecule
