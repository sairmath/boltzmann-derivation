module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLiveOrder
public import Boltzmann.Molecule.Cutting.Prop122

/-!
# The degree bound during a frozen lower focus

In the dual of Definition 13.6(3), the initial live focus stays fixed while
its atoms are cut. Once its anchor has been removed, a lowest surviving
focus atom has an already removed child on its original live path. The
corresponding segment is broken in the current whole state, so the atom
has degree at most three.

The path is read in the initial state and the degree in the current state.
No equality with a recomputed live focus or an ambient ancestor set is
asserted. This local bound does not produce a complete sweep or cleanup.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- After the anchor has been cut, every lowest remaining atom of its
original live focus meets a broken segment and has degree at most three.
The initial live path itself supplies the carrier information; neither a
new no-reverse premise nor a current-to-initial state inclusion is needed
for this bound. -/
theorem p1218_phase_lowest_degree_le_three
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U0 : M.proposition1217UD} {n m : M.Atom} {T : Finset M.Atom}
    (hn : n ∉ T)
    (lowest : M.IsLowestIn
      ((M.proposition1218StageTwoLiveFocus U0.state U0.lower n) ∩ T) m) :
    M.degreeIn T m ≤ 3 := by
  classical
  obtain ⟨hmFocus, hmT⟩ := Finset.mem_inter.mp lowest.1
  have path := (Finset.mem_filter.mp hmFocus).2
  rcases Relation.ReflTransGen.cases_tail path with equal | ⟨c, initialPath, edge⟩
  · exact False.elim (hn (equal ▸ hmT))
  · have hcNot : c ∉ T := by
      intro hcT
      have hcFocus : c ∈ M.proposition1218StageTwoLiveFocus U0.state U0.lower n :=
        Finset.mem_filter.mpr ⟨edge.1, initialPath⟩
      exact lowest.2 c (Finset.mem_inter.mpr ⟨hcFocus, hcT⟩)
        (p1218_precedes_of_liveUp (Relation.TransGen.single edge))
    obtain ⟨e, _, _, hmBottom, hcTop⟩ := edge.2.2
    obtain ⟨p, hpAtom, _, hpEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hmBottom
    refine M.degreeIn_le_three_of_broken hpath htop hbottom hpAtom ?_
    intro intact
    apply hcNot
    apply intact
    obtain ⟨q, hqAtom, _, hqEdge⟩ := M.exists_port_of_edgeAtAtomOnSide hcTop
    refine (M.mem_segmentAtoms _ _).mpr ⟨q, hqAtom, ?_⟩
    rw [hpEdge, hqEdge]
    exact M.sameMaximalOvSegment_refl e

end Boltzmann.Molecule.RawIncidence
