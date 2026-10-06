module

public import Boltzmann.Molecule.Definition73AssembledStrictCollisionGraph
public import Boltzmann.HardSphere.Section4ActualHistoryGate

/-!
# Measurability of the original strict-past atom graph gate

The existing strict collision graph keeps original C-atom identities and
all physical particles. Its gate depends only on which original atoms have
times in [0,query). The finite threshold partition proves measurability,
retaining zero-time events, excluding query-time events, and keeping all
isolated vertices. No trajectory or governing equivalence is assumed here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.RawIncidence
open Classical MeasureTheory Set Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal
noncomputable section
attribute [local instance] Fintype.ofFinite

/-- A predicate constant on a finite measurable test partition is measurable.
This also covers the two original atom carriers in a composed history. -/
theorem measurableSet_of_finiteHistoryTests
    {X I : Type*} [MeasurableSpace X] [Finite I]
    (test : X → I → Prop) (gate : X → Prop)
    (measurableTest : ∀ index, MeasurableSet {point | test point index})
    (invariant : ∀ first second, (∀ index, test first index ↔ test second index) →
      (gate first ↔ gate second)) : MeasurableSet {point | gate point} := by
  let agrees := fun (mask : Finset I) (point : X) => ∀ index, index ∈ mask ↔ test point index
  have fibers (mask : Finset I) : MeasurableSet {point | agrees mask point} := by
    change MeasurableSet {point | ∀ index, index ∈ mask ↔ test point index}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro index
    by_cases member : index ∈ mask
    · simpa only [member, true_iff] using measurableTest index
    · simpa only [member, false_iff, Set.compl_ofPred] using (measurableTest index).compl
  let active := {mask : Finset I // ∃ point, agrees mask point ∧ gate point}
  have event : {point | gate point} = ⋃ mask : active, {point | agrees mask.1 point} := by
    ext point
    constructor
    · intro happens
      let mask := Finset.univ.filter (test point)
      have matched : agrees mask point := by
        intro index
        simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Set.mem_iUnion.mpr ⟨⟨mask, point, matched, happens⟩, matched⟩
    · intro member
      obtain ⟨mask, matched⟩ := Set.mem_iUnion.mp member
      obtain ⟨original, originalMatches, originalGate⟩ := mask.2
      exact (invariant original point
        (fun index => (originalMatches index).symm.trans (matched index))).mp originalGate
  rw [event]
  exact MeasurableSet.iUnion (fun mask => fibers mask.1)

/-- The original atom identity equivalence for equal strict-past masks. -/
def originalAtomGraphIso_of_same_strictMask
    {M : RawIncidence} (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (firstTimes secondTimes : Definition73RealAtomTimes M) (firstQuery secondQuery : ℝ≥0)
    (same : ∀ atom : M.CollisionAtom,
      (0 ≤ firstTimes atom.1 ∧ firstTimes atom.1 < (firstQuery : ℝ)) ↔
        (0 ≤ secondTimes atom.1 ∧ secondTimes atom.1 < (secondQuery : ℝ))) :
    FiniteUndirectedMultigraphIso
      (definition73StrictCollisionAtomPhysicalGraph labels presentations firstTimes firstQuery)
      (definition73StrictCollisionAtomPhysicalGraph labels presentations secondTimes secondQuery) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.subtypeEquivRight same
  endpoints_map := by
    intro atom
    change Sym2.mk _ _ = Sym2.map (Equiv.refl _) (Sym2.mk _ _)
    simp only [Sym2.map_mk, Equiv.refl_apply]
    rfl

/-- Equal original strict-past atom masks give the same component cap/rank
gate, via an isomorphism retaining each physical vertex and atom identity. -/
theorem originalAtomHistoryGate_iff_of_same_strictMask
    {M : RawIncidence} (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (firstTimes secondTimes : Definition73RealAtomTimes M) (firstQuery secondQuery : ℝ≥0)
    (same : ∀ atom : M.CollisionAtom,
      (0 ≤ firstTimes atom.1 ∧ firstTimes atom.1 < (firstQuery : ℝ)) ↔
        (0 ≤ secondTimes atom.1 ∧ secondTimes atom.1 < (secondQuery : ℝ)))
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) (first second : Fin M.lineCount) :
    Section4UnlayeredGraphGate (definition73StrictCollisionAtomPhysicalGraph labels presentations firstTimes firstQuery)
      reading Lambda Gamma first second ↔
    Section4UnlayeredGraphGate (definition73StrictCollisionAtomPhysicalGraph labels presentations secondTimes secondQuery)
      reading Lambda Gamma first second := by
  exact section4UnlayeredGraphGate_iso_iff
    (originalAtomGraphIso_of_same_strictMask labels presentations firstTimes secondTimes
      firstQuery secondQuery same) reading Lambda Gamma first second

/-- The literal graph gate is measurable for any measurable original
atom-time tuple and nonnegative query, without a supplied graph selector. -/
theorem measurableSet_originalAtomHistoryGate
    {X : Type*} [MeasurableSpace X] {M : RawIncidence}
    (labels : NormalizedLineLabeling M) (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : X → Definition73RealAtomTimes M) (query : X → ℝ≥0)
    (timesMeasurable : Measurable times) (queryMeasurable : Measurable query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) (first second : Fin M.lineCount) :
    MeasurableSet {point | Section4UnlayeredGraphGate
      (definition73StrictCollisionAtomPhysicalGraph labels presentations (times point) (query point))
      reading Lambda Gamma first second} := by
  apply measurableSet_of_finiteHistoryTests
    (fun point (atom : M.CollisionAtom) =>
      0 ≤ times point atom.1 ∧ times point atom.1 < (query point : ℝ))
  · intro atom
    exact (measurableSet_le measurable_const ((measurable_pi_apply atom.1).comp timesMeasurable)).inter
      (measurableSet_lt ((measurable_pi_apply atom.1).comp timesMeasurable) queryMeasurable.coe_nnreal_real)
  · intro original point same
    exact originalAtomHistoryGate_iff_of_same_strictMask labels presentations
      (times original) (times point) (query original) (query point) same reading Lambda Gamma first second

end
end Boltzmann.Molecule.RawIncidence
