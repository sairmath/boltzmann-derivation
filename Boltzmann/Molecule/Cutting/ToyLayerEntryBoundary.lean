module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryWalks
public import Boltzmann.Molecule.LayerTraversalGapBoundary

/-!
# A direct entry when a line has no middle atom

The existing consecutive-layer-block theorem exposes the original bond
between the lower and top atom blocks. A line occurring without an upper
atom does not satisfy this theorem's upper-incidence input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- The connection slab is the disjoint lower layer and open middle slab,
with the original atom identities and half-open endpoint convention. -/
theorem toyConnectionAtoms_eq_middle_union_lower (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1) :
    data.toyConnectionAtoms lower upper =
      data.toyMiddleAtoms lower upper ∪ data.atomsAt lower := by
  ext atom
  simp only [mem_toyConnectionAtoms, mem_toyMiddleAtoms, mem_atomsAt, Finset.mem_union]
  constructor
  · intro h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl ⟨hlt, h.2⟩
    · exact Or.inr (Subtype.ext heq.symm)
  · rintro (h | h)
    · exact ⟨h.1.le, h.2⟩
    · rw [h]; exact ⟨le_rfl, horder⟩

private theorem toy_terminal_mem {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    walk.terminalAtom ∈ walk.atoms := by
  induction walk with
  | finish => simp [RawIncidence.LineTraversal.terminalAtom]
  | step _ _ rest ih => exact List.mem_cons_of_mem _ ih

/-- Absence of middle atoms turns lower and upper incidence on one line
into a literal bond from the selected top layer to the selected lower layer.
The bond owner and both endpoint layers are proved from source traversals. -/
theorem toy_direct_top_lower_bond_of_no_middle_atoms (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (line : M.Line)
    (hnoMiddle : ∀ atom ∈ data.toyMiddleAtoms lower upper, ¬ M.AtomOnLine atom line)
    (bottom : M.AtomIn (data.atomsAt lower)) (hbottom : M.AtomOnLine bottom.1 line)
    (top : M.AtomIn (data.toyUpperAtoms lower upper)) (htop : M.AtomOnLine top.1 line) :
    ∃ entry : M.BondEdge, M.lineOfEdge entry.1 = line ∧
      data.atomLayer (orientation.parentAtom entry) = upper ∧
      data.atomLayer (orientation.childAtom entry) = lower := by
  have htopLayer : data.atomLayer top.1 = upper := by
    have ht := (data.mem_toyUpperAtoms _ _ _).mp top.2
    apply Subtype.ext
    by_contra hne
    exact hnoMiddle top.1 ((data.mem_toyMiddleAtoms _ _ _).mpr ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩) htop
  have hbottomLayer := (data.mem_atomsAt _ _).mp bottom.2
  rcases hpath.formsPath line with hempty | ⟨_, _, start, whole, _, _, hwhole⟩
  · have hf := (M.mem_atomsOnLine line bottom.1).mpr hbottom
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty.1] at hf
    exact False.elim (Finset.notMem_empty _ hf)
  · have howner := hpath.lineEnds.lineOfEdge_bottomEndOf line
    have hbottomWalk : bottom.1 ∈ whole.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line whole hwhole
        ((M.mem_atomsOnLine line bottom.1).mpr hbottom))
    have htopWalk : top.1 ∈ whole.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line whole hwhole
        ((M.mem_atomsOnLine line top.1).mpr htop))
    have hbottomNonempty : whole.atoms.filter
        (fun atom => decide (data.atomLayer atom = lower)) ≠ [] := by
      intro heq
      have hmem : bottom.1 ∈ whole.atoms.filter (fun atom => decide (data.atomLayer atom = lower)) := by
        simp only [List.mem_filter, hbottomWalk, hbottomLayer, decide_true, and_self]
      rw [heq] at hmem
      exact List.not_mem_nil hmem
    have htopNonempty : whole.atoms.filter
        (fun atom => decide (data.atomLayer atom = upper)) ≠ [] := by
      intro heq
      have hmem : top.1 ∈ whole.atoms.filter (fun atom => decide (data.atomLayer atom = upper)) := by
        simp only [List.mem_filter, htopWalk, htopLayer, decide_true, and_self]
      rw [heq] at hmem
      exact List.not_mem_nil hmem
    obtain ⟨before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
        lowerWalk, upperWalk, _, hlowAtoms, huppAtoms, hlowEdges, _, hvia, _, _⟩ :=
      whole.exists_layerGapSubtraversals data hdata.parentLayersMonotone lower upper horder
        hbottomNonempty htopNonempty
        (fun atom hatom hbetween => hnoMiddle atom
          ((data.mem_toyMiddleAtoms _ _ _).mpr hbetween)
          (whole.atomOnLine_of_mem_atoms howner hatom))
    have hbridgeWalk : bridge ∈ whole.edges := by
      have hmem := lowerWalk.top_mem_edges
      rw [hlowEdges] at hmem
      exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
    have hupperMem := upperWalk.current_mem_atoms
    rw [huppAtoms] at hupperMem
    have hlowerMem := toy_terminal_mem lowerWalk
    rw [hlowAtoms] at hlowerMem
    have hupperLayer : data.atomLayer upperStart = upper :=
      of_decide_eq_true (List.mem_filter.mp hupperMem).2
    have hlowerLayer : data.atomLayer lowerWalk.terminalAtom = lower :=
      of_decide_eq_true (List.mem_filter.mp hlowerMem).2
    exact ⟨⟨bridge, hvia.1⟩, whole.lineOfEdge_eq_of_mem_edges howner hbridgeWalk,
      (orientation.eq_parentAtom_of_parentVia hvia) ▸ hupperLayer,
      (orientation.eq_childAtom_of_parentVia hvia) ▸ hlowerLayer⟩

end
end Boltzmann.Molecule.LayerData
