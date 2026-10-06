module

public import Boltzmann.Molecule.Cutting.ToyLayerRoots

/-!
# Actual root descent from the exact layer clauses

The proof descends through the existing Definition 3.20(1d), retaining the
original particle-line identities and every within-layer connection. Empty
canonical initial-link support removes exactly the source's initial-link
alternatives. No connection count is supplied as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

theorem toy_linesConnectedVia_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {first second : M.Line}
    (h : M.LinesConnectedVia A first second) : M.LinesConnectedVia B first second := by
  obtain ⟨a, b, ha, hb, hal, hbl, hsame⟩ := h
  exact ⟨a, b, hAB ha, hAB hb, hal, hbl, M.toy_sameBondComponent_mono hAB hsame⟩

end RawIncidence

namespace LayerData

theorem toy_linesConnectedVia_trans_of_layer_convex {M : RawIncidence}
    (data : LayerData M) (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    {first middle last : M.Line}
    (hfirst : M.LinesConnectedVia A first middle)
    (hlast : M.LinesConnectedVia A middle last) : M.LinesConnectedVia A first last := by
  obtain ⟨a, b, ha, hb, hal, hbl, hab⟩ := hfirst
  obtain ⟨c, d, hc, hd, hcl, hdl, hcd⟩ := hlast
  have hbc := data.toy_sameLine_connected_of_layer_convex hdata hpath A hconvex
    middle ⟨b, hb⟩ ⟨c, hc⟩ hbl hcl
  exact ⟨a, d, ha, hd, hal, hdl,
    Relation.EqvGen.trans _ _ _ hab (Relation.EqvGen.trans _ _ _ hbc hcd)⟩

end LayerData

namespace MoleculeData

attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- Descending a crossing through the exact original clause D reaches two
distinct roots joined within one actual layer. The path from the original
crossing to the first root is retained in the selected convex prefix.
The source's possible return to the original root is not discarded. -/
theorem toy_crossing_descends_to_distinct_roots
    (hclauses : ∀ layer, data.Definition320ClauseDAt hdata layer)
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line)
    (A : Finset data.incidence.Atom)
    (hconvex : ∀ first last middle : data.incidence.Atom, first ∈ A → last ∈ A →
      (data.layers.atomLayer first).1 ≤ (data.layers.atomLayer middle).1 →
      (data.layers.atomLayer middle).1 ≤ (data.layers.atomLayer last).1 → middle ∈ A)
    (current : AtomLayer data.layers.bounds)
    (hinside : ∀ layer : AtomLayer data.layers.bounds, layer.1 ≤ current.1 →
      data.layers.atomsAt layer ⊆ A)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt current) :
    ∃ layer : AtomLayer data.layers.bounds, layer.1 ≤ current.1 ∧
      ∃ first ∈ data.layers.linesCrossingAt layer,
        ∃ second ∈ data.layers.linesCrossingAt layer, first ≠ second ∧
          data.incidence.LinesConnectedVia (data.layers.atomsAt layer) first second ∧
          (line = first ∨ data.incidence.LinesConnectedVia A line first) := by
  generalize hfuel : current.1 = fuel
  induction fuel using Nat.strong_induction_on generalizing current line with
  | _ fuel ih =>
      have hD := hclauses current
      by_cases hbottom : current = data.layers.bounds.bottom
      · rw [Definition320ClauseDAt, ite_eq_left hbottom] at hD
        have hl := hbottom ▸ hline
        rcases hD line hl with ⟨other, ho, hne, hconn⟩ | ⟨linked, hlink, _⟩ | hlink
        · exact ⟨data.layers.bounds.bottom, by have hv := congrArg Subtype.val hbottom; omega, line, hl,
            other, ho, hne.symm, hconn, Or.inl rfl⟩
        · exact False.elim (hnoInitial linked hlink)
        · exact False.elim (hnoInitial line hlink)
      · rw [Definition320ClauseDAt, ite_eq_right hbottom] at hD
        obtain ⟨previous, hprevious, hD⟩ := hD
        have hpcurrent : previous.1 < current.1 := by omega
        have hrecurse (oldLine : data.incidence.Line)
            (hold : oldLine ∈ data.layers.linesCrossingAt previous) :=
          ih previous.1 (by omega) previous
            (fun layer hlo => hinside layer (hlo.trans (Nat.le_of_lt hpcurrent))) oldLine hold rfl
        rcases hD line hline with ⟨other, ho, hne, hconn⟩ | ⟨oldLine, hold, hconn⟩ | hold
        · exact ⟨current, by omega, line, hline, other, ho, hne.symm, hconn, Or.inl rfl⟩
        · obtain ⟨layer, hl, first, hfirst, second, hsecond, hne, hpair, htail⟩ := hrecurse oldLine hold
          refine ⟨layer, by omega, first, hfirst, second, hsecond,
            hne, hpair, Or.inr ?_⟩
          have hhead := data.incidence.toy_linesConnectedVia_mono (hinside current le_rfl) hconn
          rcases htail with heq | htail
          · exact heq ▸ hhead
          · exact data.layers.toy_linesConnectedVia_trans_of_layer_convex
              hdata.layerWellFormed hdata.linePathWellFormed A hconvex hhead htail
        · obtain ⟨layer, hl, first, hfirst, second, hsecond, hne, hpair, htail⟩ := hrecurse line hold
          exact ⟨layer, by omega, first, hfirst,
            second, hsecond, hne, hpair, htail⟩

/-- Empty initial-link support forces each preceding-boundary root to meet
the actual lower slab. An equality-only descent cannot end at an empty line. -/
theorem toy_crossing_intersects_bottom_slab
    (hclauses : ∀ layer, data.Definition320ClauseDAt hdata layer)
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line)
    (previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt previous) :
    data.incidence.LineIntersectsAtomSet
      (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper) line := by
  let A := data.layers.toyConnectionAtoms data.layers.bounds.bottom upper
  have hinside (layer : AtomLayer data.layers.bounds) (hl : layer.1 ≤ previous.1) :
      data.layers.atomsAt layer ⊆ A := by
    intro atom ha
    have heq := (data.layers.mem_atomsAt layer atom).mp ha
    apply (data.layers.mem_toyConnectionAtoms _ _ atom).mpr
    exact ⟨(data.layers.atomLayer atom).lower_le, by rw [heq]; omega⟩
  have hconvex : ∀ first last middle : data.incidence.Atom, first ∈ A → last ∈ A →
      (data.layers.atomLayer first).1 ≤ (data.layers.atomLayer middle).1 →
      (data.layers.atomLayer middle).1 ≤ (data.layers.atomLayer last).1 → middle ∈ A := by
    intro first last middle hf hl hlo hhi
    have hf' := (data.layers.mem_toyConnectionAtoms _ _ first).mp hf
    have hl' := (data.layers.mem_toyConnectionAtoms _ _ last).mp hl
    exact (data.layers.mem_toyConnectionAtoms _ _ middle).mpr
      ⟨hf'.1.trans hlo, hhi.trans_lt hl'.2⟩
  obtain ⟨layer, hl, first, _, second, _, _, hpair, hhead⟩ :=
    data.toy_crossing_descends_to_distinct_roots hdata hclauses hnoInitial A hconvex
      previous hinside line hline
  rcases hhead with heq | hhead
  · have hpairA := data.incidence.toy_linesConnectedVia_mono (hinside layer hl) hpair
    exact heq.symm ▸ hpairA.first_intersects
  · exact hhead.first_intersects

end MoleculeData

end
end Boltzmann.Molecule
