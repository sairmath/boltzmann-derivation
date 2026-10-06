module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectivePairs

/-!
# Degree of the actual internal effective pairs on the free output

Decode each native free OWN pair to its SAME whole-cut OWN pair. The
native-to-whole bottom map is injective. Hence the incident free pairs
embed into the already bounded whole-cut incident pairs, giving degree
at most two at every actual free bottom. No degree property of arbitrary
raw initial links is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents OvSegment.GeneralCutInheritedEnds

/-- The actual internal OWN pair set, with its constructed native endpoints. -/
noncomputable def q1217ActualFreeEffectivePairs (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Finset (Sym2 (generalCutOutputData M.data M.wellFormed A true).incidence.BottomEnd) :=
  Finset.univ.image (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate)

/-- Native component restriction decodes each free OWN identity to the
SAME whole-cut endpoint pair, without recoding it as a raw Link. -/
theorem q1217_actual_free_effective_whole_pair (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    Sym2.map (fun ending => ((generalCutOutputRealization M.data M.wellFormed A true).bottomEndEquiv.symm ending).val)
      (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge) =
        q1217ActualEffectiveCutEndpoints M lowest A candidate edge.val := by
  let tagged := (initialLinkReplacementBottomEndpoints M lowest candidate edge.val).pmap Subtype.mk edge.property
  let native := q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed
  let restriction := generalCutOutputRealization M.data M.wellFormed A true
  let whole : M.data.incidence.BottomEnd ↪ (generalCutData M.data M.wellFormed A).incidence.BottomEnd :=
    generalCutBottomEndEmbedding M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic A
  change Sym2.map _ (Sym2.map native tagged) = _
  calc
    _ = Sym2.map (fun ending : {ending : M.data.incidence.BottomEnd //
          M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)} => whole ending.val) tagged := by
      rw [Sym2.map_map]
      congr 1
      funext ending
      exact congrArg Subtype.val (restriction.bottomEndEquiv.symm_apply_apply _)
    _ = Sym2.map whole (Sym2.map Subtype.val tagged) := by
      rw [Sym2.map_map]
      rfl
    _ = _ := by rw [Sym2.pmap_subtype_map_subtypeVal]; rfl

/-- At most two actual internal effective pairs meet any native free
bottom, by an injective map into the SAME whole-cut incident pair set. -/
theorem q1217_actual_free_effective_degree (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (ending : (generalCutOutputData M.data M.wellFormed A true).incidence.BottomEnd) :
    ((q1217ActualFreeEffectivePairs M lowest A closed candidate).filter (fun pair => ending ∈ pair)).card ≤ 2 := by
  let restriction := generalCutOutputRealization M.data M.wellFormed A true
  let decode : (generalCutOutputData M.data M.wellFormed A true).incidence.BottomEnd ↪
      (generalCutData M.data M.wellFormed A).incidence.BottomEnd :=
    ⟨fun ending => (restriction.bottomEndEquiv.symm ending).val,
      fun _ _ same => restriction.bottomEndEquiv.symm.injective (Subtype.ext same)⟩
  have subset : ((q1217ActualFreeEffectivePairs M lowest A closed candidate).filter
      (fun pair => ending ∈ pair)).image (Sym2.map decode) ⊆
        (q1217ActualEffectiveCutPairs M lowest A candidate).filter (fun pair => decode ending ∈ pair) := by
    intro pair member
    obtain ⟨nativePair, selected, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨nativeMember, incident⟩ := Finset.mem_filter.mp selected
    obtain ⟨edge, _univ, rfl⟩ := Finset.mem_image.mp nativeMember
    refine Finset.mem_filter.mpr ⟨?_, Sym2.mem_map.mpr ⟨ending, incident, rfl⟩⟩
    have read := q1217_actual_free_effective_whole_pair M lowest A closed candidate edge
    change Sym2.map decode (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge) =
      q1217ActualEffectiveCutEndpoints M lowest A candidate edge.val at read
    rw [read]
    apply Finset.mem_image.mpr
    refine ⟨initialLinkReplacementBottomEndpoints M lowest candidate edge.val, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨edge.val.val, edge.val.property, rfl⟩
  have bound := (Finset.card_le_card subset).trans
    (q1217_actual_effective_cut_degree M lowest A candidate (decode ending))
  rwa [Finset.card_image_of_injective _ (Sym2.map.injective decode.injective)] at bound

end Boltzmann.HardSphere
