module

public import Boltzmann.Molecule.Section15RootPaddingRank
public import Boltzmann.Molecule.Section15RootPaddingTime
public import Boltzmann.Molecule.AllParticleLineLifespanCoverage

/-!
# The actual exceptional top-layer clause after root padding

Source: arXiv:2408.07818v3, Definition 3.20(4), (5.96)--(5.97).
The carrier is the original component disjoint-unioned with precisely the
missing empty root spectators. Its top atom set and occurring-line set
are the complete actual carriers. Empty lines are proved to be root lines
from original port incidence, not from a particle-count surrogate.

The final theorem retains the paper's original 3 Lambda and 2 Gamma
constants and its particle-or-recollision violation. It is a top-layer
theorem, not membership in the complete multi-layer truncation class;
the earlier-layer splice and the physical reduction remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical RawIncidence MoleculeData

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
  (noLinks : M.data.incidence.linkCount = 0)

local notation "padded" => section15RootPadding M ell H noLinks
local notation "spectators" => section15RootSpectators ell (H \ M.labels.labelSet)

/-- Every padded atom is in the literal unique physical layer. -/
theorem section15RootPadding_atomsAt_top :
    (padded).data.layers.atomsAt (padded).data.layers.bounds.top = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  apply (padded).data.layers.mem_atomsAt _ atom |>.mpr
  apply Subtype.ext
  exact section15RootPadding_atomLayer M ell H noLinks atom

/-- Every original component line and every added spectator occurs at top. -/
theorem section15RootPadding_linesOccurringAt_top :
    (padded).data.layers.linesOccurringAt (padded).data.layers.bounds.top = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro line
  apply (padded).data.layers.mem_linesOccurringAt _ line |>.mpr
  have start : (padded).data.layers.startLayer line = (padded).data.layers.bounds.top :=
    Subtype.ext (section15RootPadding_startLayer M ell H noLinks line)
  have coverage := (padded).data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi
    rfl line
  rw [start] at coverage
  exact ⟨by rw [start], coverage⟩

/-- Adding atom-free root spectators does not change the atom component count. -/
theorem section15RootPadding_bondComponentNumber :
    (padded).data.incidence.bondComponentNumber Finset.univ =
      M.data.incidence.bondComponentNumber Finset.univ := by
  have rank := section15RootPadding_recollision M ell H noLinks
  have atoms := Fintype.card_congr (section15RootPaddingAtomEquiv M ell H noLinks)
  have bonds := Fintype.card_congr (section15RootPaddingBondEquiv M ell H noLinks)
  simp only [recollisionNumber, bondNumberWithin, bondsWithin, Finset.mem_univ,
    and_self, Finset.filter_true, Finset.card_univ] at rank
  omega

/-- All original C atoms stay C; the spectator summand has no atoms. -/
theorem section15RootPadding_allC (allC : M.data.IsCMolecule) :
    (padded).data.IsCMolecule := by
  intro atom
  obtain ⟨original, rfl⟩ := (section15RootPaddingAtomEquiv M ell H noLinks).surjective atom
  exact (disjointUnion_atomKind_inl M.data.incidence (spectators).data.incidence original).trans
    (allC original)

/-- A core line retains its actual original incident atom and port. -/
theorem section15RootPaddingLine_intersects
    (everyLine : ∀ line, M.data.incidence.LineIntersectsAtomSet Finset.univ line)
    (line : M.data.incidence.Line) :
    (padded).data.incidence.LineIntersectsAtomSet Finset.univ
      (section15RootPaddingLine M ell H noLinks line) := by
  obtain ⟨atom, _member, port, atAtom, onLine⟩ := everyLine line
  refine ⟨section15RootPaddingAtomEquiv M ell H noLinks atom, Finset.mem_univ _,
    inlPort M.data.incidence (spectators).data.incidence port, ?_, ?_⟩
  · exact (section15RootPadding_original_port M ell H noLinks port).1.trans
      (congrArg (section15RootPaddingAtomEquiv M ell H noLinks) atAtom)
  · exact congrArg (padded).data.incidence.lineOfEdge
      (section15RootPadding_original_port M ell H noLinks port).2.1 |>.trans
        ((section15RootPadding_original_edge M ell H noLinks
          (M.data.incidence.portEdge port)).2.trans
            (congrArg (section15RootPaddingLine M ell H noLinks) onLine))

/-- Only the explicitly added missing roots can be induced empty lines. -/
theorem section15RootPadding_inducedEmpty_root
    (everyLine : ∀ line, M.data.incidence.LineIntersectsAtomSet Finset.univ line)
    (line : (padded).data.incidence.Line)
    (empty : (padded).data.IsInducedEmptyLineAt (padded).data.layers.bounds.top line) :
    (padded).data.layers.IsRootLine line := by
  obtain ⟨source, rfl⟩ :=
    (disjointUnionLineEquiv M.data.incidence (spectators).data.incidence).surjective line
  cases source with
  | inl line =>
      have absent := empty.2
      rw [section15RootPadding_atomsAt_top] at absent
      exact False.elim (absent
        (section15RootPaddingLine_intersects M ell H noLinks everyLine line))
  | inr line =>
      apply (section15RootPadding_root_iff M ell H noLinks _).mpr
      have named := (spectators).labels.mem_labelSet _ |>.mpr ⟨line, rfl⟩
      rw [section15RootSpectators_labelSet] at named
      change LabeledMolecule.disjointUnionLabeling _ _
        (section15RootPadding_labels_disjoint M ell H noLinks) (inrLine _ _ line) ∈ H
      rw [LabeledMolecule.disjointUnionLabeling_inr]
      exact (Finset.mem_sdiff.mp named).1

/-- The original connected component plus empty root spectators satisfies
the actual top connectivity predicate, including its empty-line condition. -/
theorem section15RootPadding_top_connected
    (connected : M.data.incidence.bondComponentNumber Finset.univ ≤ 1)
    (everyLine : ∀ line, M.data.incidence.LineIntersectsAtomSet Finset.univ line) :
    (padded).data.TopLayerConnectedApartFromEmptyRootLines := by
  constructor
  · rw [section15RootPadding_atomsAt_top, section15RootPadding_bondComponentNumber]
    exact connected
  · exact section15RootPadding_inducedEmpty_root M ell H noLinks everyLine

/-- Definition 3.20(4)'s complete top clause for the literal padded source.
The badness is that of the ORIGINAL component; root padding cannot remove it. -/
theorem section15RootPadding_truncationTopClause
    (parameters : Definition320Parameters)
    (connected : M.data.incidence.bondComponentNumber Finset.univ ≤ 1)
    (everyLine : ∀ line, M.data.incidence.LineIntersectsAtomSet Finset.univ line)
    (allC : M.data.IsCMolecule)
    (rootBound : H.card ≤ parameters.clusterCap parameters.ell)
    (particles : M.data.incidence.particleLineNumber ≤ 2 * parameters.clusterCap parameters.ell)
    (rank : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ≤
      (2 * parameters.recollisionCap : ℕ))
    (bad : parameters.clusterCap parameters.ell < M.data.incidence.particleLineNumber ∨
      (parameters.recollisionCap : ℤ) <
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    Definition320TruncationTopClause parameters (padded).data (padded).wellFormed := by
  refine ⟨section15RootPadding_top_connected M ell H noLinks connected everyLine, ?_⟩
  rw [section15RootPadding_atomsAt_top, section15RootPadding_linesOccurringAt_top]
  refine ⟨fun atom _ => section15RootPadding_allC M ell H noLinks allC atom, ?_, ?_, ?_⟩
  · simpa only [particleLineNumber, lineFinset, Finset.card_univ, Identity.card] using
      section15RootPadding_particle_count_le M ell H noLinks _ rootBound particles
  · rw [section15RootPadding_recollision]
    exact rank
  · rcases bad with particlesBad | rankBad
    · left
      have injective := Fintype.card_le_of_injective
        (section15RootPaddingLine M ell H noLinks) (section15RootPaddingLine M ell H noLinks).injective
      simpa only [Finset.card_univ, Identity.card] using particlesBad.trans_le injective
    · right
      rw [section15RootPadding_recollision]
      exact rankBad

end
end Boltzmann.Molecule
