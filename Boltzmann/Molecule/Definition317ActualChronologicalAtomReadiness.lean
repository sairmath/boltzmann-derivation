module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixAtomLayers
public import Boltzmann.Molecule.Governing
public import Mathlib.Data.Fin.Tuple.Take

/-!
# Readiness at the actual original chronological collision indices

The original well-formed C-molecule and its regular whole-domain real state
determine the existing chronological collision-atom equivalence. At each
actual strict event index, the literal original atom is enabled relative to
exactly the preceding list entries. Every proper descendant has smaller
real time; the SAME genuine equivalence supplies its earlier event index.
The intrinsic unordered occurrence pair meets that atom through the actual
bottom-port readers, without choosing a new pair orientation.

The complete decoded list has exactly the original atoms strictly before
the query. This finite-set equality is proved directly from the genuine
equivalence, not used backwards to infer eventwise readiness. Lowest layer
one and the original whole domain supply nonnegative original clocks. No
fullness, dimension bound, positive query, prescribed-layer band, dynamics
certificate, prefix oracle or acceptance hypothesis is added. The empty
strict history at query zero is included. Full list-decoder correctness is
a separate consumer of the per-index result proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem mem_take_ofFn_iff_earlier_index
    {α : Type*} {count : ℕ} (values : Fin count → α)
    (cut : ℕ) (bounded : cut ≤ count) (value : α) :
    value ∈ (List.ofFn values).take cut ↔
      ∃ index : Fin count, index.val < cut ∧ values index = value := by
  rw [← Fin.ofFn_take_eq_take_ofFn bounded values, List.mem_ofFn']
  change (∃ index : Fin cut, values (Fin.castLE bounded index) = value) ↔ _
  constructor
  · rintro ⟨index, reader⟩
    exact ⟨Fin.castLE bounded index, index.isLt, reader⟩
  · rintro ⟨index, earlier, reader⟩
    refine ⟨⟨index.val, earlier⟩, ?_⟩
    have same : Fin.castLE bounded (⟨index.val, earlier⟩ : Fin cut) = index :=
      Fin.ext rfl
    exact (congrArg values same).trans reader

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Chronological" =>
  RawIncidence.LinePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "AtomAt" =>
  (fun index : Fin (Regular).strictPastCollisionCount =>
    Subtype.val (Subtype.val ((Chronological) index)))

include hC firstLayer in
/-- At the actual chronological index, the original atom is enabled after
exactly the preceding original atoms, and the SAME intrinsic occurrence
pair meets that atom. No independent event/atom matching is assumed. -/
theorem definition73AssembledChronologicalCollisionAtom_enabled_at_prefix
    (index : Fin (Regular).strictPastCollisionCount) :
    IsEnabledNextCollisionAtom target
        ((List.ofFn AtomAt).take index.val).toFinset ((AtomAt) index) ∧
      NormalizedParticlePairIntersectsAtAtom target labels
        (⟨((Regular).strictPastCollisionOccurrenceEquiv index).1.particlePair,
          ((Regular).strictPastCollisionOccurrenceEquiv index).1.particlePair_not_isDiag⟩ :
          DistinctParticlePair target.incidence.lineCount)
        ((AtomAt) index) := by
  classical
  have nonnegative (atom : target.incidence.Atom) : 0 ≤ state.2 atom :=
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant target.layers tau
        (by simpa only [firstLayer] using (le_refl 1)) hD)) atom
  have increasing :=
    hWF.linePathWellFormed.strictMono_definition73AssembledChronologicalCollisionAtomTime
      labels presentations hepsilon state hregular hD.2 hinjective query
  refine ⟨⟨((Chronological) index).1.2, ?_, ?_⟩, ?_⟩
  · intro member
    obtain ⟨earlier, less, reader⟩ :=
      (mem_take_ofFn_iff_earlier_index AtomAt index.val index.isLt.le
        ((AtomAt) index)).mp (List.mem_toFinset.mp member)
    have before := increasing (show earlier < index from less)
    dsimp only at before
    rw [reader] at before
    exact lt_irrefl _ before
  · intro descendant member
    obtain ⟨different, related⟩ :=
      (mem_properDescendantsOf target ((AtomAt) index) descendant).mp member
    have precedes :=
      ((target.incidence.isDescendant_iff_eq_or_precedes descendant ((AtomAt) index)).mp
        related).resolve_left different
    have before := definition73RealAssociatedTimeDomain_time_lt_of_precedes hD precedes
    obtain ⟨earlier, retainedReader⟩ := (Chronological).surjective
      ⟨⟨descendant, hC descendant⟩, nonnegative descendant,
        before.trans ((Chronological) index).2.2⟩
    have reader : (AtomAt) earlier = descendant :=
      congrArg (fun atom => atom.1.1) retainedReader
    have less : earlier < index := increasing.lt_iff_lt.mp (by
      simpa only [reader] using before)
    exact List.mem_toFinset.mpr
      ((mem_take_ofFn_iff_earlier_index AtomAt index.val index.isLt.le descendant).mpr
        ⟨earlier, less, reader⟩)
  · refine ⟨target.incidence.lineOfEdge
      (target.incidence.portEdge (presentations ((AtomAt) index)).bottomFirst),
      target.incidence.lineOfEdge
        (target.incidence.portEdge (presentations ((AtomAt) index)).bottomSecond),
      ?_, ?_, ?_⟩
    · exact ((Regular).strictPastCollisionOrderedPair_particlePair index).trans
        (hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_orderedPair
          labels presentations hepsilon state hregular hD.2 hinjective query index)
    · exact ⟨(presentations ((AtomAt) index)).bottomFirst,
        ((target.incidence.mem_bottomPortsAt _ _).mp
          (presentations ((AtomAt) index)).bottomFirst_mem).1, rfl⟩
    · exact ⟨(presentations ((AtomAt) index)).bottomSecond,
        ((target.incidence.mem_bottomPortsAt _ _).mp
          (presentations ((AtomAt) index)).bottomSecond_mem).1, rfl⟩

include hC firstLayer in
/-- The literal full original-atom list covers exactly the strict original
time filter. Surjectivity is that of the SAME actual event/atom equivalence,
and includes all atoms because the supplied original molecule is C-only. -/
theorem definition73AssembledChronologicalCollisionAtoms_toFinset :
    (List.ofFn AtomAt).toFinset =
      Finset.univ.filter (fun atom : target.incidence.Atom => state.2 atom < (query : ℝ)) := by
  classical
  ext atom
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_ofFn']
  change (∃ index, (AtomAt) index = atom) ↔ state.2 atom < (query : ℝ)
  constructor
  · rintro ⟨index, rfl⟩
    exact ((Chronological) index).2.2
  · intro before
    have nonnegative : 0 ≤ state.2 atom :=
      (mem_definition73NonnegativeTimeOrthant_iff.mp
        (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant target.layers tau
          (by simpa only [firstLayer] using (le_refl 1)) hD)) atom
    obtain ⟨index, retainedReader⟩ := (Chronological).surjective
      ⟨⟨atom, hC atom⟩, nonnegative, before⟩
    exact ⟨index, congrArg (fun retained => retained.1.1) retainedReader⟩

end

end Boltzmann.Molecule.MoleculeData.WellFormed
