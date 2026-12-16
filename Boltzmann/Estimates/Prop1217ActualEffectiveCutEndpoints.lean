module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalLink
public import Boltzmann.Estimates.Prop1217EffectiveLinkEndpointDegree
public import Boltzmann.Molecule.Section10.InitialLinkPhysicalFactor

/-!
# Effective OWN pair identities on the actual whole general cut

Transport each effective pair's original bottom endpoints through the
existing general-cut embedding. The pair keeps its OWN identity, distinct
from every raw Link carrier. Its physical phase pair is exactly the
original one, including empty endpoints. Endpoint degree remains at most
two on the actual whole cut. Restriction to an internal free-output pair
and the good-piece charging argument remain subsequent obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutData OvSegment.GeneralCutInheritedEnds OvSegment.GeneralCutPhaseReader

/-- The SAME OWN pair, read at the existing native inherited bottom ends. -/
noncomputable def q1217ActualEffectiveCutEndpoints (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (selection : Finset M.data.incidence.Atom)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : InitialLinkReplacementEdge M candidate) :
    Sym2 (generalCutData M.data M.wellFormed selection).incidence.BottomEnd :=
  let embed : M.data.incidence.BottomEnd ↪
      (generalCutData M.data M.wellFormed selection).incidence.BottomEnd :=
    generalCutBottomEndEmbedding M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic selection
  Sym2.map embed (initialLinkReplacementBottomEndpoints M lowest candidate edge)

/-- Literal effective bottom pairs on the actual whole general cut. -/
noncomputable def q1217ActualEffectiveCutPairs (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (selection : Finset M.data.incidence.Atom)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Finset (Sym2 (generalCutData M.data M.wellFormed selection).incidence.BottomEnd) :=
  let embed : M.data.incidence.BottomEnd ↪
      (generalCutData M.data M.wellFormed selection).incidence.BottomEnd :=
    generalCutBottomEndEmbedding M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic selection
  (initialLinkReplacementBottomPairs M lowest candidate).image (Sym2.map embed)

/-- No distinct OWN pair identities collapse during actual endpoint transport. -/
theorem q1217_actual_effective_cut_endpoints_injective (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (selection : Finset M.data.incidence.Atom)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Function.Injective (q1217ActualEffectiveCutEndpoints M lowest selection candidate) :=
  (Sym2.map.injective (generalCutBottomEndEmbedding M.wellFormed.linePathWellFormed
    M.wellFormed.parentAcyclic selection).injective).comp
      (initialLinkReplacementBottomEndpoints_injective M lowest candidate)

/-- The actual physical reader keeps both endpoint phases exactly for
every OWN pair, without a regularity or near-distance assumption. -/
theorem q1217_actual_effective_cut_phase_pair (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (selection : Finset M.data.incidence.Atom)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (source : Definition73AllEdgePhaseConfiguration d M.data.incidence)
    (edge : InitialLinkReplacementEdge M candidate) :
    Sym2.map (fun ending => generalCutPhaseReader M.wellFormed.linePathWellFormed
      M.wellFormed.parentAcyclic selection d source ending.val)
      (q1217ActualEffectiveCutEndpoints M lowest selection candidate edge) =
        Sym2.map (fun ending => source ending.val)
          (initialLinkReplacementBottomEndpoints M lowest candidate edge) := by
  unfold q1217ActualEffectiveCutEndpoints
  rw [Sym2.map_map]
  congr 1
  funext ending
  exact generalCutPhaseReader_named_untouched M.wellFormed.linePathWellFormed
    M.wellFormed.parentAcyclic selection d source _

/-- Every native bottom end meets at most two effective pairs. Newly
created bottoms outside the inherited image meet none of these pairs. -/
theorem q1217_actual_effective_cut_degree (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (selection : Finset M.data.incidence.Atom)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (ending : (generalCutData M.data M.wellFormed selection).incidence.BottomEnd) :
    ((q1217ActualEffectiveCutPairs M lowest selection candidate).filter (fun pair => ending ∈ pair)).card ≤ 2 := by
  let embed : M.data.incidence.BottomEnd ↪
      (generalCutData M.data M.wellFormed selection).incidence.BottomEnd :=
    generalCutBottomEndEmbedding M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic selection
  by_cases inherited : ∃ original, embed original = ending
  · obtain ⟨original, rfl⟩ := inherited
    have same : (q1217ActualEffectiveCutPairs M lowest selection candidate).filter (fun pair => embed original ∈ pair) =
        ((initialLinkReplacementBottomPairs M lowest candidate).filter (fun pair => original ∈ pair)).image
          (Sym2.map embed) := by
      ext pair
      simp only [q1217ActualEffectiveCutPairs, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨old, member, equal⟩, incident⟩
        refine ⟨old, ⟨member, ?_⟩, equal⟩
        rw [← equal] at incident
        obtain ⟨other, onPair, sameEnd⟩ := Sym2.mem_map.mp incident
        exact embed.injective sameEnd ▸ onPair
      · rintro ⟨old, ⟨member, incident⟩, equal⟩
        refine ⟨⟨old, member, equal⟩, ?_⟩
        rw [← equal]
        exact Sym2.mem_map.mpr ⟨original, incident, rfl⟩
    rw [same, Finset.card_image_of_injective _ (Sym2.map.injective embed.injective)]
    exact q1217_effective_bottom_degree_le_two M lowest candidate original
  · have empty : (q1217ActualEffectiveCutPairs M lowest selection candidate).filter (fun pair => ending ∈ pair) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro pair member
      obtain ⟨paired, incident⟩ := Finset.mem_filter.mp member
      obtain ⟨old, _, equal⟩ := Finset.mem_image.mp paired
      rw [← equal] at incident
      obtain ⟨original, _, sameEnd⟩ := Sym2.mem_map.mp incident
      exact inherited ⟨original, sameEnd⟩
    rw [empty, Finset.card_empty]
    exact Nat.zero_le _

end Boltzmann.HardSphere
