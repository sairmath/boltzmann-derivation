module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroForest
public import Boltzmann.Molecule.Cutting.ToyCutNoTwo

/-!
# Section 15: SELECT2 on the actual free macro with original bounds

Locked source: arXiv:2408.07818v3, Proposition 15.8 and Definition 15.9
Option 2(2), pages 183--184. SELECT2 is run on the actual free macro;
its selected atoms are decoded to the original carrier. The degree-three
seed is the literal `pieceDegree S A = 3` seed. Its bound retains the
original cardinalities and integer recollision number, and its complement
is a literal original-bond forest.

The macro here is SELECT2's working carrier, not an extra physical cut in
the outer MAINTR execution. The current state's structural no-two-ov-
segments premise is explicit and is transported through the genuine free
cut output. This file does not assert Proposition 15.10 or supply its
unproved global good/bad counts or missing final-core input conditions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)

/-- The constructed SELECT2 output on the actual free working macro. -/
def section15Select2MacroOutput (Y : Finset M.Atom) :
    Finset (M.section15Select2Macro S stateMap wf A).incidence.Atom :=
  (M.section15Select2Macro S stateMap wf A).incidence.section15SELECT2
    (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ
    ((M.section15Select2Macro S stateMap wf A).incidence.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.filter_subset _ _) (Finset.subset_univ _)

/-- The same selected output decoded to original atoms, with no extra
cut added to the outer execution. -/
def section15Select2MacroOriginalOutput (Y : Finset M.Atom) : Finset M.Atom :=
  (M.section15Select2MacroOutput S stateMap path allC wf A hAS Y).image
    (fun n => (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).val)

/-- Decoding arbitrary actual macro atoms and selecting them back is exact. -/
theorem section15Select2MacroSelection_image_inverse
    (U : Finset (M.section15Select2Macro S stateMap wf A).incidence.Atom) :
    M.section15Select2MacroSelection S stateMap path allC wf A hAS
      (U.image (fun n => (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).val)) = U := by
  ext n
  rw [M.mem_section15Select2MacroSelection]
  constructor
  · intro member
    obtain ⟨m, hm, same⟩ := Finset.mem_image.mp member
    have equal := (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS).injective
      (Subtype.ext same)
    exact equal ▸ hm
  · intro member
    exact Finset.mem_image.mpr ⟨n, member, rfl⟩

theorem section15Select2MacroOriginalOutput_subset (Y : Finset M.Atom) :
    M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y ⊆ A := by
  intro n member
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp member
  exact (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS m).property

/-- Literal original degree-three seed inclusion in the actual decoded
output. This is the seed used by the MAINTR progress argument. -/
theorem section15Select2MacroOriginalOutput_seed (Y : Finset M.Atom) :
    (A.filter fun n => M.pieceDegree S A n = 3) ⊆
      M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y := by
  intro n member
  let decoder := M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS
  let m := decoder.symm ⟨n, (Finset.mem_filter.mp member).1⟩
  have selected : m ∈ M.section15Select2MacroSelection S stateMap path allC wf A hAS
      (A.filter fun n => M.pieceDegree S A n = 3) := by
    rw [M.mem_section15Select2MacroSelection]
    simpa only [m, decoder, Equiv.apply_symm_apply] using member
  rw [← M.section15Select2Macro_degreeThree_seed S stateMap path allC wf A hAS] at selected
  have contained := ((M.section15Select2Macro S stateMap wf A).incidence.section15SELECT2_seed_subset
    (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ
    ((M.section15Select2Macro S stateMap wf A).incidence.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.filter_subset _ _) (Finset.subset_univ _)).1
      (Finset.mem_union_left _ selected)
  exact Finset.mem_image.mpr ⟨m, contained,
    congrArg (fun a : M.AtomIn A => a.val) (decoder.apply_symm_apply _)⟩

/-- The same seed expressed in the actual outer current-state degree,
using the proved free-piece degree invariance, never `degreeIn A`. -/
theorem section15Select2MacroOriginalOutput_state_seed (Y : Finset M.Atom) :
    (A.filter fun n => M.degreeIn S n = 3) ⊆
      M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y := by
  intro n member
  obtain ⟨inside, degree⟩ := Finset.mem_filter.mp member
  apply M.section15Select2MacroOriginalOutput_seed S stateMap path allC wf A hAS Y
  exact Finset.mem_filter.mpr ⟨inside,
    (M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) inside).trans degree⟩

theorem section15Select2MacroOriginalOutput_marked (Y : Finset M.Atom) (hYA : Y ⊆ A) :
    Y ⊆ M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y := by
  intro n member
  let decoder := M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS
  let m := decoder.symm ⟨n, hYA member⟩
  have selected : m ∈ M.section15Select2MacroSelection S stateMap path allC wf A hAS Y := by
    rw [M.mem_section15Select2MacroSelection]
    simpa only [m, decoder, Equiv.apply_symm_apply] using member
  have contained := ((M.section15Select2Macro S stateMap wf A).incidence.section15SELECT2_seed_subset
    (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ
    ((M.section15Select2Macro S stateMap wf A).incidence.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.filter_subset _ _) (Finset.subset_univ _)).1
      (Finset.mem_union_right _ selected)
  exact Finset.mem_image.mpr ⟨m, contained,
    congrArg (fun a : M.AtomIn A => a.val) (decoder.apply_symm_apply _)⟩

theorem section15Select2MacroOriginalOutput_card (Y : Finset M.Atom) :
    (M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y).card =
      (M.section15Select2MacroOutput S stateMap path allC wf A hAS Y).card := by
  exact Finset.card_image_of_injective _
    (Subtype.val_injective.comp
      (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS).injective)

/-- The actual selected output has the original constant-10 bound on the
original atoms and original multigraph rank. -/
theorem section15Select2MacroOriginalOutput_card_le (Y : Finset M.Atom) (hYA : Y ⊆ A) :
    ((M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y).card : ℤ) ≤
      10 * ((Y.card : ℤ) + ((A.filter fun n => M.pieceDegree S A n = 3).card : ℤ) +
        M.recollisionNumber orientation A) := by
  rw [M.section15Select2MacroOriginalOutput_card]
  have bound := (M.section15Select2Macro S stateMap wf A).incidence.section15SELECT2_card_le
    (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ
    ((M.section15Select2Macro S stateMap wf A).incidence.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.filter_subset _ _) (Finset.subset_univ _)
  have seedCard :
      ((M.section15Select2Macro S stateMap wf A).incidence.section15DegreeThreeAtoms Finset.univ).card =
        (A.filter fun n => M.pieceDegree S A n = 3).card := by
    rw [M.section15Select2Macro_degreeThree_seed S stateMap path allC wf A hAS]
    exact M.section15Select2MacroSelection_card S stateMap path allC wf A hAS _ (Finset.filter_subset _ _)
  rw [M.section15Select2MacroSelection_card S stateMap path allC wf A hAS Y hYA, seedCard,
    M.section15Select2Macro_recollisionNumber S stateMap path allC wf A hAS orientation] at bound
  exact bound

include allC in
/-- The existing current-state structural hypothesis is transported
through the actual macro construction, not assumed for the macro. -/
theorem section15Select2Macro_noTwoOvSegments (currentNoTwo : data.incidence.NoTwoOvSegments) :
    (M.section15Select2Macro S stateMap wf A).incidence.NoTwoOvSegments := by
  have currentC : data.IsCMolecule :=
    stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
  exact data.toyCutOutput_noTwoOvSegments wf currentC currentNoTwo _ true

/-- Proposition 15.8 applied to the genuine working macro. Properness is
asserted on that carrier; the remaining forest is also transported to the
exact original complement. Current-state no-two-ov-segments, input degree
and bottom-end conditions, and the original feedback-set condition remain
explicit inputs. No resulting properness or bound is supplied as a field. -/
theorem section15Select2MacroOutput_proper_originalForest
    (currentNoTwo : data.incidence.NoTwoOvSegments)
    (Y : Finset M.Atom)
    (noBottom : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .bottom →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed)
    (noDegreeTwo : ∀ n ∈ A, M.pieceDegree S A n ≠ 2)
    (forestAfterY : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    let N := (M.section15Select2Macro S stateMap wf A).incidence
    let selected := M.section15Select2MacroOutput S stateMap path allC wf A hAS Y
    N.ToyProper (Finset.univ \ selected) (Finset.univ \ selected) ∧
      (M.inducedBondMultigraph orientation
        (A \ M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y)).IsForest := by
  let macroWF := M.section15Select2Macro_wellFormed S stateMap wf A
  have macroC := M.section15Select2Macro_isCMolecule S stateMap path allC wf A hAS
  have macroNoTwo := M.section15Select2Macro_noTwoOvSegments S stateMap allC wf A currentNoTwo
  have macroNoBottom := M.section15Select2Macro_noBottom S stateMap path allC wf A hAS noBottom
  have macroDegree : ∀ n ∈ (Finset.univ : Finset (M.section15Select2Macro S stateMap wf A).incidence.Atom),
      (M.section15Select2Macro S stateMap wf A).incidence.degreeIn Finset.univ n ≠ 2 := by
    intro n _
    rw [M.section15Select2Macro_degree S stateMap path allC wf A hAS]
    exact noDegreeTwo _ (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).property
  have macroForest := (M.section15Select2Macro_complement_isForest_iff S stateMap path allC wf A hAS
    orientation Y).mpr forestAfterY
  have result := (M.section15Select2Macro S stateMap wf A).incidence.section15SELECT2_properForest_and_card_le
    (M.section15Select2MacroOrientation S stateMap wf A)
    macroWF.linePathWellFormed macroWF.parentAcyclic macroC
    macroWF.atomsHaveTwoTopPorts macroWF.atomsHaveTwoBottomPorts macroNoTwo
    Finset.univ (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.subset_univ _) macroNoBottom macroDegree macroForest
  refine ⟨result.1, ?_⟩
  apply (M.section15Select2Macro_complement_isForest_iff S stateMap path allC wf A hAS
    orientation (M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y)).mp
  rw [section15Select2MacroOriginalOutput, M.section15Select2MacroSelection_image_inverse]
  exact result.2.1

end

end Boltzmann.Molecule.RawIncidence
