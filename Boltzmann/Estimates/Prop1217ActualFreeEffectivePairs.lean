module

public import Boltzmann.Estimates.Prop1217ActualInheritedFreeBottom

/-!
# Original effective OWN pair identities internal to the actual free output

Retain exactly those OWN pairs whose two original bottom lines reach the
descendant-closed cut region. Map their endpoints through the constructed
native free-bottom embedding. Its endpoint reader is injective and keeps
the exact original physical phase pair. This is a restriction of OWN pair
identities, not a change to the molecule's raw Link carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The actual internal OWN identities: both literal original endpoints
reach the same descendant-closed region. -/
abbrev q1217ActualFreeEffectiveEdge (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :=
  {edge : InitialLinkReplacementEdge M candidate //
    ∀ ending ∈ initialLinkReplacementBottomEndpoints M lowest candidate edge,
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)}

/-- The SAME retained OWN identity has its constructed native free pair. -/
noncomputable def q1217ActualFreeEffectiveEndpoints (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    Sym2 (generalCutOutputData M.data M.wellFormed A true).incidence.BottomEnd :=
  Sym2.map (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed)
    ((initialLinkReplacementBottomEndpoints M lowest candidate edge.val).pmap Subtype.mk edge.property)

/-- Different retained OWN pairs still have different actual free endpoint pairs. -/
theorem q1217_actual_free_effective_endpoints_injective (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Function.Injective (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate) := by
  intro first second same
  unfold q1217ActualFreeEffectiveEndpoints at same
  have tagged := Sym2.map.injective
    (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed).injective same
  have original := congrArg (Sym2.map (fun ending : {ending : M.data.incidence.BottomEnd //
    M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)} => ending.val)) tagged
  simp only [Sym2.pmap_subtype_map_subtypeVal] at original
  exact Subtype.ext (initialLinkReplacementBottomEndpoints_injective M lowest candidate original)

/-- Exact physical phase transport on both ends of every internal OWN
pair, using the existing actual free-output reader at those native ends. -/
theorem q1217_actual_free_effective_phase_pair (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (source : Definition73AllEdgePhaseConfiguration d M.data.incidence)
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    Sym2.map (fun ending => p1218_actual_output_phase_reader M.data M.wellFormed A true d source ending.val)
      (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge) =
        Sym2.map (fun ending => source ending.val)
          (initialLinkReplacementBottomEndpoints M lowest candidate edge.val) := by
  let tagged := (initialLinkReplacementBottomEndpoints M lowest candidate edge.val).pmap Subtype.mk edge.property
  let embed := q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed
  change Sym2.map _ (Sym2.map embed tagged) = _
  calc
    _ = Sym2.map (fun ending : {ending : M.data.incidence.BottomEnd //
          M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)} =>
            source ending.val.val) tagged := by
      rw [Sym2.map_map]
      congr 1
      funext ending
      exact (q1217_actual_reached_bottom_readers M.data M.wellFormed A closed source ending).2.2
    _ = Sym2.map (fun ending => source ending.val) (Sym2.map Subtype.val tagged) := by
      rw [Sym2.map_map]
      rfl
    _ = _ := by rw [Sym2.pmap_subtype_map_subtypeVal]

end Boltzmann.HardSphere
