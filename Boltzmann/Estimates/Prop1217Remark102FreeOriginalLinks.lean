module

public import Boltzmann.Estimates.Prop1217Remark102FreeReplayCount
public import Boltzmann.Molecule.ActualCutClassReflection

/-!
# Native OWN links are the original OWN links at literal source ports

Reflect actual free-output ov-segments through component restriction and
the actual general cut. Reached bottom ends retain their original identity.
The native internal replacement pairs therefore read the original OWN
relation. No source-link hypothesis or change to D.initialLink is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutInheritedEnds
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath

private theorem port_to_original_bottom (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (ending : {ending : data.incidence.BottomEnd //
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)}) :
    let free := generalCutOutputData data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let native := q1217ActualReachedBottomEmbedding data wf A closed ending
    ∀ p : free.incidence.Port,
      free.incidence.SameMaximalOvSegment (free.incidence.portEdge p) native.val →
      data.incidence.SameMaximalOvSegment (data.incidence.portEdge (ports p).val) ending.val.val := by
  intro free ports native p same
  let R := generalCutOutputRealization data wf A true
  have portRead : (R.edgeEquiv.symm (free.incidence.portEdge p)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).portEdge (ports p).val := by
    change (R.edgeEquiv.symm (free.incidence.portEdge p)).val = (R.portEquiv.symm p).edge.val
    apply congrArg Subtype.val
    apply R.edgeEquiv.injective
    rw [Equiv.apply_symm_apply, ← R.portEdge_map]
    simp only [Equiv.apply_symm_apply]
    rfl
  have bottomRead : (R.edgeEquiv.symm native.val).val =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val).val := by
    have decoded : (R.bottomEndEquiv.symm native).val =
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val :=
      congrArg Subtype.val (R.bottomEndEquiv.symm_apply_apply _)
    have mapped := R.bottomEndEquiv_edge (R.bottomEndEquiv.symm native)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    exact congrArg Subtype.val decoded
  have raw := R.sameMaximalOvSegment_reflect same
  rw [portRead, bottomRead] at raw
  have classes := ActualCutClassReflection.originalClass_eq_of_same
    wf.linePathWellFormed wf.parentAcyclic A raw
  rw [ActualCutClassReflection.originalClass_port] at classes
  change data.incidence.maximalOvSegmentOf _ =
    ActualCutClassReflection.originalClass wf.linePathWellFormed wf.parentAcyclic A
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A
        (Sum.inl (generalCutEndUntouched wf.linePathWellFormed A
          ⟨ending.val.val, ((data.incidence.isBottomEnd_iff _).mp ending.val.property).1⟩))) at classes
  rw [ActualCutClassReflection.originalClass_named] at classes
  exact (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)

/-- Literal native internal OWN links reflect to the SAME original OWN
relation, on the exact decoded original ports, with no raw-link degree premise. -/
theorem q1217_actual_free_remark102_original_links (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    let free := generalCutOutputData M.data M.wellFormed A true
    let ports := generalCutOutputPortEquiv M.data M.wellFormed A true
    ∀ p q : free.incidence.Port,
      q1217Remark102Links free.incidence (q1217ActualFreeEffectivePairs M lowest A closed candidate)
        (free.incidence.portEdge p) (free.incidence.portEdge q) →
      q1217Remark102Links M.data.incidence (initialLinkReplacementBottomPairs M lowest candidate)
        (M.data.incidence.portEdge (ports p).val) (M.data.incidence.portEdge (ports q).val) := by
  intro free ports p q linked
  obtain ⟨first, second, paired, pSame, qSame⟩ := linked
  obtain ⟨edge, _, pairEq⟩ := Finset.mem_image.mp paired
  let tagged := (initialLinkReplacementBottomEndpoints M lowest candidate edge.val).pmap Subtype.mk edge.property
  let embed := q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed
  have taggedEq : Sym2.map embed tagged = Sym2.mk first second := pairEq
  obtain ⟨a, b, named⟩ : ∃ a b, tagged = Sym2.mk a b := by
    induction tagged using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  have originalEq := Sym2.pmap_subtype_map_subtypeVal
    (initialLinkReplacementBottomEndpoints M lowest candidate edge.val) edge.property
  change Sym2.map Subtype.val tagged = _ at originalEq
  rw [named, Sym2.map_mk] at originalEq taggedEq
  have member : Sym2.mk a.val b.val ∈ initialLinkReplacementBottomPairs M lowest candidate := by
    rw [originalEq]
    exact Finset.mem_image.mpr ⟨edge.val.val, edge.val.property, rfl⟩
  rcases Sym2.eq_iff.mp taggedEq with ⟨one, two⟩ | ⟨one, two⟩
  · rw [← one] at pSame
    rw [← two] at qSame
    exact ⟨a.val, b.val, member,
      port_to_original_bottom M.data M.wellFormed A closed a p pSame,
      port_to_original_bottom M.data M.wellFormed A closed b q qSame⟩
  · rw [← two] at pSame
    rw [← one] at qSame
    exact ⟨b.val, a.val, by rwa [Sym2.eq_swap],
      port_to_original_bottom M.data M.wellFormed A closed b p pSame,
      port_to_original_bottom M.data M.wellFormed A closed a q qSame⟩

end Boltzmann.HardSphere
