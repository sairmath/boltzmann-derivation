module

public import Boltzmann.Estimates.Prop1217ActualEffectivePieceCapacity
public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory

/-!
# Derive finite fibers for actual effective-pair good steps

Choose a step only from actual good-piece witnesses on the SAME tally.
Different reached OWN identities have different native endpoint pairs;
the proved elementary-piece capacity bounds each fiber by eight. No fiber
bound, injection into good steps, or final counting inequality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Actual good-step existence for each selected OWN identity implies
the concrete eight-to-one bound, by the actual piece's finite incidence. -/
theorem q1217_actual_effective_good_count (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : (generalCutOutputData M.data M.wellFormed A true).incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (selected : Finset (q1217ActualFreeEffectiveEdge M lowest A candidate))
    (witnesses : ∀ edge : {edge // edge ∈ selected}, ∃ sa ∈ T.steps,
      (generalCutOutputData M.data M.wellFormed A true).incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData D T) ∧
      ∃ ending ∈ q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val,
        (sa.2 ∩ (generalCutOutputData M.data M.wellFormed A true).incidence.segmentAtoms ending.val).Nonempty) :
    selected.card ≤ 8 * T.goodCount (q1217_actual_tally_splittingData D T) := by
  let native := (generalCutOutputData M.data M.wellFormed A true).incidence
  let endpoints := fun edge : {edge // edge ∈ selected} =>
    q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val
  have injective : Function.Injective endpoints :=
    (q1217_actual_free_effective_endpoints_injective M lowest A closed candidate).comp Subtype.val_injective
  choose step member good hit using witnesses
  have fibers (sa : Finset native.Atom × Finset native.Atom) :
      (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).card ≤ 8 := by
    by_cases present : sa ∈ T.steps
    · have subset : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).image endpoints ⊆
          q1217PieceEffectivePairs native (q1217ActualFreeEffectivePairs M lowest A closed candidate) sa.2 := by
        intro pair included
        obtain ⟨edge, inFiber, rfl⟩ := Finset.mem_image.mp included
        have same := (Finset.mem_filter.mp inFiber).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨edge.val, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa only [same] using hit edge
      have bound := (Finset.card_le_card subset).trans
        (q1217_actual_free_effective_piece_capacity M lowest A closed candidate sa.1 sa.2 (T.elementary sa present))
      rwa [Finset.card_image_of_injective _ injective] at bound
    · have empty : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro edge included
        exact present ((Finset.mem_filter.mp included).2 ▸ member edge)
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _
  have count : (Finset.univ : Finset {edge // edge ∈ selected}).card ≤
      8 * T.goodCount (q1217_actual_tally_splittingData D T) := by
    apply q1217_card_le_mul_goodCount (R := T.toproposition1217Run)
      (D := q1217_actual_tally_splittingData D T) (f := step)
    · exact fun edge _ => member edge
    · exact fun edge _ => good edge
    · exact fibers
  simpa only [Finset.card_univ, Fintype.card_coe] using count

end Boltzmann.HardSphere
