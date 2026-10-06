module

public import Boltzmann.Estimates.Prop1217ActualInheritedSupportEntry
public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveFactor

/-!
# Actual support charges have canonical native OWN pair geometry

Realize a reached original replacement pair as its original OWN identity
in the native free carrier. The canonical first supported endpoint has
the prescribed entry intactness; both endpoint forms and physical phases
are read exactly. Distinctness follows from the same endpoint embedding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Read the canonical ordered presentation of the same unordered OWN pair. -/
theorem q1217_actual_free_effective_endpoints_mk (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate)
    (first second : {ending : M.data.incidence.BottomEnd //
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)})
    (pair : initialLinkReplacementBottomEndpoints M lowest candidate edge.val =
      Sym2.mk first.val second.val) :
    q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge =
      Sym2.mk (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed first)
        (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed second) := by
  change Sym2.map _ _ = Sym2.map _ (Sym2.mk first second)
  apply congrArg (Sym2.map (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed))
  apply Sym2.map.injective Subtype.val_injective
  simpa only [Sym2.pmap_subtype_map_subtypeVal, Sym2.map_mk] using pair

/-- A literal reached original pair constructs its native OWN identity. -/
theorem q1217_exists_actual_reached_pair_identity (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (first second : {ending : M.data.incidence.BottomEnd //
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)})
    (paired : Sym2.mk first.val second.val ∈ initialLinkReplacementBottomPairs M lowest candidate) :
    ∃ edge : q1217ActualFreeEffectiveEdge M lowest A candidate,
      initialLinkReplacementBottomEndpoints M lowest candidate edge.val = Sym2.mk first.val second.val ∧
      q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge =
        Sym2.mk (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed first)
          (q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed second) := by
  obtain ⟨pair, member, equal⟩ := Finset.mem_image.mp paired
  let original : InitialLinkReplacementEdge M candidate := ⟨pair, member⟩
  have ends : initialLinkReplacementBottomEndpoints M lowest candidate original =
      Sym2.mk first.val second.val := equal
  have both : ∀ ending ∈ initialLinkReplacementBottomEndpoints M lowest candidate original,
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val) := by
    rw [ends]
    intro ending incident
    rcases Sym2.mem_iff.mp incident with same | same
    · exact same ▸ first.property
    · exact same ▸ second.property
  let edge : q1217ActualFreeEffectiveEdge M lowest A candidate := ⟨original, both⟩
  exact ⟨edge, ends, q1217_actual_free_effective_endpoints_mk M lowest A closed candidate edge first second ends⟩

/-- A reached original support charge has both canonical nonempty native
endpoints, distinctness, first ENTRY intactness, its OWN identity, and the
exact original physical distance. These are structural conclusions. -/
theorem q1217_actual_reached_support_pair_geometry
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (R : M.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper M R gamma K)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (p : M.data.incidence.Line) (retained : p ∈ q1217HalfNoneRetained sel)
    (first second : M.data.incidence.BottomEnd)
    (firstNonempty : M.data.incidence.edgeForm first.val ≠ .emptyEnd)
    (secondNonempty : M.data.incidence.edgeForm second.val ≠ .emptyEnd)
    (distinct : first ≠ second)
    (paired : Sym2.mk first second ∈ initialLinkReplacementBottomPairs M lowest candidate)
    (supported : M.data.incidence.lineOfEdge first.val = p ∨ M.data.incidence.LinesConnectedVia
      (proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
        sel.lineSet none sel.zetaU) p (M.data.incidence.lineOfEdge first.val))
    (secondReached : M.data.incidence.LineIntersectsAtomSet
      (R.atomsThinIcc (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU)
      (M.data.incidence.lineOfEdge second.val))
    {d : ℕ} (D : M.data.incidence.SplittingData d) :
    let Y := proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed M.data R empty ordered sel.zetaU
    let free := generalCutOutputData M.data M.wellFormed A true
    let atoms := generalCutOutputAtomEquiv M.data M.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement M.data M.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let embed := q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed
    let firstNative := embed ⟨first, q1217_half_supported_line_reaches_band R sel p retained _ supported⟩
    let secondNative := embed ⟨second, secondReached⟩
    let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
    firstNative ≠ secondNative ∧ free.incidence.edgeForm firstNative.val ≠ .emptyEnd ∧
      free.incidence.edgeForm secondNative.val ≠ .emptyEnd ∧
      free.incidence.SegmentIntact entry firstNative.val ∧
      dist (nativeD.x firstNative.val) (nativeD.x secondNative.val) = dist (D.x first.val) (D.x second.val) ∧
      ∃ edge : q1217ActualFreeEffectiveEdge M lowest A candidate,
        initialLinkReplacementBottomEndpoints M lowest candidate edge.val = Sym2.mk first second ∧
        q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge = Sym2.mk firstNative secondNative := by
  intro Y A closed free atoms nativeY view entry embed firstNative secondNative nativeD
  have firstRead := q1217_actual_reached_bottom_readers M.data M.wellFormed A closed
    (fun e => (D.x e, D.v e)) ⟨first, q1217_half_supported_line_reaches_band R sel p retained _ supported⟩
  have secondRead := q1217_actual_reached_bottom_readers M.data M.wellFormed A closed
    (fun e => (D.x e, D.v e)) ⟨second, secondReached⟩
  refine ⟨(fun same => distinct (congrArg Subtype.val (embed.injective same))),
    firstRead.2.1 ▸ firstNonempty, secondRead.2.1 ▸ secondNonempty, ?_, ?_, ?_⟩
  · exact q1217_actual_inherited_support_entry M lowest R empty ordered sel p retained first supported
  · have firstX : nativeD.x firstNative.val = D.x first.val := congrArg Prod.fst firstRead.2.2
    have secondX : nativeD.x secondNative.val = D.x second.val := congrArg Prod.fst secondRead.2.2
    rw [firstX, secondX]
  · exact q1217_exists_actual_reached_pair_identity M lowest A closed candidate
      ⟨first, q1217_half_supported_line_reaches_band R sel p retained _ supported⟩ ⟨second, secondReached⟩ paired

end Boltzmann.HardSphere
