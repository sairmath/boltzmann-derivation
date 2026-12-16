module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorUDGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUpperTwoCount

/-!
# The original upper M2 source set survives the same cleanup exactly

Its two original bottom ports still have their original bond forms.
Therefore both full ov-segments and their distinct original lower witnesses
survive. Conversely, any survivor witness was already an original witness.
This preserves the actual source set of atom identities, not a substitute
count or direct-bond selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Exact survivor upper bond forms preserve the literal original
upper-M2 source set, including its two distinct lower ov-neighbors. -/
theorem p1218_survivor_sourceUpperTwo_eq
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (S : Finset M.Atom) (inside : S ⊆ U.state) (keep : U.upper ⊆ S)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p) :
    M.proposition1218SourceUpperTwoConnections (U.retain S inside) =
      M.proposition1218SourceUpperTwoConnections U := by
  classical
  let V := U.retain S inside
  ext n
  constructor
  · intro member
    obtain ⟨upper, e, f, lines, b, lowerB, c, lowerC, different,
      eIntact, fIntact, ne, be, nf, cf⟩ := (Finset.mem_filter.mp member).2
    have oldUpper : n ∈ U.upper := (Finset.mem_inter.mp upper).1
    exact Finset.mem_filter.mpr ⟨oldUpper, oldUpper, e, f, lines,
      b, (Finset.mem_inter.mp lowerB).1, c, (Finset.mem_inter.mp lowerC).1,
      different, eIntact.mono inside, fIntact.mono inside, ne, be, nf, cf⟩
  · intro member
    have old := (Finset.mem_filter.mp member).2
    obtain ⟨upper, p, pBottom, q, qBottom, lines, pLive, qLive⟩ :=
      (proposition1218_sourceUpperTwoConnection_iff path noTwo U noReverse n).mp old
    have retainedUpper : n ∈ V.upper := Finset.mem_inter.mpr ⟨upper, keep upper⟩
    have survives (r : M.Port) (bottom : r ∈ M.bottomPortsAt n)
        (live : M.proposition1218PortToLower U r) : M.proposition1218PortToLower V r := by
      obtain ⟨oldIntact, b, lower, sees⟩ := live
      have owner := ((M.mem_bottomPortsAt n r).mp bottom).1
      have original : M.portForm U.state r = .bond :=
        (M.portForm_of_intact oldIntact).trans (M.edgeForm_eq_bond_of_seesAtom path sees)
      have current : M.portForm S r = .bond := (forms r (owner.symm ▸ keep upper)).trans original
      have intact : M.SegmentIntact S (M.portEdge r) := by
        by_contra broken
        rcases M.portForm_of_broken broken with fixed | free
        · rw [current] at fixed
          cases fixed
        · rw [current] at free
          cases free
      exact ⟨intact, b, Finset.mem_inter.mpr ⟨lower,
        intact (M.mem_segmentAtoms_of_seesAtom sees)⟩, sees⟩
    have source := proposition1218_sourceUpperTwoConnection_of_general noTwo
      (show M.proposition1218UpperTwoConnection V n from
        ⟨retainedUpper, p, pBottom, q, qBottom, lines,
          survives p pBottom pLive, survives q qBottom qLive⟩)
    exact Finset.mem_filter.mpr ⟨retainedUpper, source⟩

end Boltzmann.Molecule.RawIncidence
