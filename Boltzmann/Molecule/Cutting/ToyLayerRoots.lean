module

public import Boltzmann.Molecule.Cutting.ToyLayerPaths

/-!
# Root-line transport through the actual selected layer interval

The source proof of Proposition 11.24 repeatedly applies Proposition 10.4(7),
which is exactly the existing Definition 3.20(1b). The induction below uses
both quantifier blocks of that existing predicate. A crossing line can pass
through a layer without meeting any atom; in that case it is retained until
a later genuine connection is needed. All generated bond paths stay in the
selected atom carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (hdata : data.WellFormed)

private theorem toy_crossing_root_transport
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (A : Finset data.incidence.Atom)
    (hconvex : ∀ first last middle : data.incidence.Atom, first ∈ A → last ∈ A →
      (data.layers.atomLayer first).1 ≤ (data.layers.atomLayer middle).1 →
      (data.layers.atomLayer middle).1 ≤ (data.layers.atomLayer last).1 → middle ∈ A)
    (current upper : AtomLayer data.layers.bounds) (horder : current.1 ≤ upper.1)
    (hinside : ∀ layer : AtomLayer data.layers.bounds,
      current.1 < layer.1 → layer.1 ≤ upper.1 → data.layers.atomsAt layer ⊆ A)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt current)
    (anchor : data.incidence.AtomIn A) (hanchor : data.incidence.AtomOnLine anchor.1 line) :
    ∃ root ∈ data.layers.linesCrossingAt upper,
      ∃ other : data.incidence.AtomIn A, data.incidence.AtomOnLine other.1 root ∧
        data.incidence.SameBondComponentWithin A anchor other := by
  generalize hfuel : upper.1 - current.1 = fuel
  induction fuel using Nat.strong_induction_on generalizing current line anchor with
  | _ fuel ih =>
      by_cases heq : current.1 = upper.1
      · have hlayer : current = upper := Subtype.ext heq
        exact ⟨line, hlayer ▸ hline, anchor, hanchor, Relation.EqvGen.refl _⟩
      · have hlt : current.1 < upper.1 := lt_of_le_of_ne horder heq
        let next : AtomLayer data.layers.bounds :=
          ⟨current.1 + 1, by apply Finset.mem_Icc.mpr; constructor; exact current.lower_le.trans (Nat.le_succ _); exact (Nat.succ_le_of_lt hlt).trans upper.le_upper⟩
        have hnval : next.1 = current.1 + 1 := rfl
        have hnUpper : next.1 ≤ upper.1 := by dsimp [next]; omega
        have hnextInside := hinside next (by dsimp [next]; omega) hnUpper
        have hoccurs : line ∈ data.layers.linesOccurringAt next := by
          have hcross := (data.layers.lineCrossesAt_iff_endpointIndex line current).mp
            ((data.layers.mem_linesCrossingAt current line).mp hline)
          apply (data.layers.mem_linesOccurringAt next line).mpr
          apply (data.layers.lineOccursAt_iff_endpointIndex line next).mpr
          exact ⟨hcross.1.trans (by dsimp [next]; omega), by simpa [hnval] using hcross.2⟩
        have hrecurse : ∀ (newLine : data.incidence.Line),
            newLine ∈ data.layers.linesCrossingAt next →
            ∀ (newAnchor : data.incidence.AtomIn A), data.incidence.AtomOnLine newAnchor.1 newLine →
            ∃ root ∈ data.layers.linesCrossingAt upper,
              ∃ other : data.incidence.AtomIn A, data.incidence.AtomOnLine other.1 root ∧
                data.incidence.SameBondComponentWithin A newAnchor other := by
          intro newLine hnewLine newAnchor hnewAnchor
          exact ih (upper.1 - next.1) (by rw [← hfuel]; dsimp [next]; omega)
            next hnUpper (fun layer hlo hhi => hinside layer (by dsimp [next] at hlo; omega) hhi)
            newLine hnewLine newAnchor hnewAnchor rfl
        rcases (hclauses next).1 line hoccurs with ⟨newLine, hnewLine, hconnected⟩ | hnextCross
        · obtain ⟨first, second, hfirst, hsecond, hfirstLine, hsecondLine, hsame⟩ := hconnected
          have hfirstA := hnextInside hfirst
          have hsecondA := hnextInside hsecond
          have hlink := data.layers.toy_sameLine_connected_of_layer_convex
            hdata.layerWellFormed hdata.linePathWellFormed A hconvex line anchor
              ⟨first, hfirstA⟩ hanchor hfirstLine
          have hlocal := RawIncidence.toy_sameBondComponent_mono hnextInside hsame
          obtain ⟨root, hroot, other, hother, htail⟩ := hrecurse newLine hnewLine ⟨second, hsecondA⟩ hsecondLine
          exact ⟨root, hroot, other, hother,
            Relation.EqvGen.trans _ _ _ hlink (Relation.EqvGen.trans _ _ _ hlocal htail)⟩
        · exact hrecurse line hnextCross anchor hanchor

/-- Each selected atom reaches an actual root line at the upper boundary,
using the existing layerwise Definition 3.20(1b), original atom incidence and
convexity of the chosen layer interval. -/
theorem toy_interval_root_path
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (A : Finset data.incidence.Atom)
    (hconvex : ∀ first last middle : data.incidence.Atom, first ∈ A → last ∈ A →
      (data.layers.atomLayer first).1 ≤ (data.layers.atomLayer middle).1 →
      (data.layers.atomLayer middle).1 ≤ (data.layers.atomLayer last).1 → middle ∈ A)
    (upper : AtomLayer data.layers.bounds) (atom : data.incidence.AtomIn A)
    (horder : (data.layers.atomLayer atom.1).1 ≤ upper.1)
    (hinside : ∀ layer : AtomLayer data.layers.bounds,
      (data.layers.atomLayer atom.1).1 ≤ layer.1 → layer.1 ≤ upper.1 →
        data.layers.atomsAt layer ⊆ A) :
    ∃ root ∈ data.layers.linesCrossingAt upper,
      ∃ other : data.incidence.AtomIn A, data.incidence.AtomOnLine other.1 root ∧
        data.incidence.SameBondComponentWithin A atom other := by
  let firstLayer := data.layers.atomLayer atom.1
  have hatomLayer : atom.1 ∈ data.layers.atomsAt firstLayer := by
    simp [firstLayer, LayerData.atomsAt]
  have hsubset := hinside firstLayer le_rfl horder
  obtain ⟨line, hline, first, ⟨hfirst, hcomp⟩, hfirstLine⟩ := (hclauses firstLayer).2
    (data.incidence.atomBondComponent (data.layers.atomsAt firstLayer) ⟨atom.1, hatomLayer⟩)
  have hsame : data.incidence.SameBondComponentWithin (data.layers.atomsAt firstLayer)
      ⟨atom.1, hatomLayer⟩ ⟨first, hfirst⟩ := Relation.EqvGen.symm _ _ (Quotient.exact hcomp)
  obtain ⟨root, hroot, other, hother, htail⟩ := data.toy_crossing_root_transport hdata
    hclauses A hconvex firstLayer upper horder
    (fun layer hlo hhi => hinside layer (Nat.le_of_lt hlo) hhi)
    line hline ⟨first, hsubset hfirst⟩ hfirstLine
  exact ⟨root, hroot, other, hother, Relation.EqvGen.trans _ _ _
    (RawIncidence.toy_sameBondComponent_mono hsubset hsame) htail⟩

/-- The actual `MU = M_(lower:upper]` root-line paths needed in the proof
of Proposition 11.24 are derived from the exact original layer clauses. -/
theorem toyUpper_root_path
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower upper : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.toyUpperAtoms lower upper)) :
    ∃ root ∈ data.layers.linesCrossingAt upper,
      ∃ other : data.incidence.AtomIn (data.layers.toyUpperAtoms lower upper),
        data.incidence.AtomOnLine other.1 root ∧
          data.incidence.SameBondComponentWithin (data.layers.toyUpperAtoms lower upper) atom other := by
  have hatom := (data.layers.mem_toyUpperAtoms lower upper atom.1).mp atom.2
  apply data.toy_interval_root_path hdata hclauses _ ?_ upper atom hatom.2 ?_
  · intro first last middle hfirst hlast hlo hhi
    have hf := (data.layers.mem_toyUpperAtoms lower upper first).mp hfirst
    have hl := (data.layers.mem_toyUpperAtoms lower upper last).mp hlast
    exact (data.layers.mem_toyUpperAtoms lower upper middle).mpr ⟨hf.1.trans_le hlo, hhi.trans hl.2⟩
  · intro layer hlo hhi other hother
    have heq : data.layers.atomLayer other = layer := (data.layers.mem_atomsAt layer other).mp hother
    exact (data.layers.mem_toyUpperAtoms lower upper other).mpr
      ⟨by rw [heq]; exact hatom.1.trans_le hlo, by rw [heq]; exact hhi⟩

/-- Proposition 11.24's component bound, with the local root-path premise
fully discharged by the original Definition 3.20(1b). -/
theorem toyUpper_componentNumber_le_crossingCount
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower upper : AtomLayer data.layers.bounds) :
    data.incidence.bondComponentNumber (data.layers.toyUpperAtoms lower upper) ≤
      data.layers.toyCrossingCount upper :=
  data.layers.toyUpper_componentNumber_le_crossingCount_of_paths
    hdata.layerWellFormed hdata.linePathWellFormed hdata.bondOrientation lower upper
    (data.toyUpper_root_path hdata hclauses lower upper)

/-- The middle interval also reaches the exact preceding-boundary root set.
The physical successor equation retains the strict upper endpoint. -/
theorem toyMiddle_root_path
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (atom : data.incidence.AtomIn (data.layers.toyMiddleAtoms lower upper)) :
    ∃ root ∈ data.layers.linesCrossingAt previous,
      ∃ other : data.incidence.AtomIn (data.layers.toyMiddleAtoms lower upper),
        data.incidence.AtomOnLine other.1 root ∧
          data.incidence.SameBondComponentWithin (data.layers.toyMiddleAtoms lower upper) atom other := by
  have hatom := (data.layers.mem_toyMiddleAtoms lower upper atom.1).mp atom.2
  apply data.toy_interval_root_path hdata hclauses _ ?_ previous atom (by omega) ?_
  · intro first last middle hfirst hlast hlo hhi
    have hf := (data.layers.mem_toyMiddleAtoms lower upper first).mp hfirst
    have hl := (data.layers.mem_toyMiddleAtoms lower upper last).mp hlast
    exact (data.layers.mem_toyMiddleAtoms lower upper middle).mpr ⟨hf.1.trans_le hlo, hhi.trans_lt hl.2⟩
  · intro layer hlo hhi other hother
    have heq : data.layers.atomLayer other = layer := (data.layers.mem_atomsAt layer other).mp hother
    exact (data.layers.mem_toyMiddleAtoms lower upper other).mpr
      ⟨by rw [heq]; exact hatom.1.trans_le hlo, by rw [heq]; omega⟩

/-- Every actual middle component, including a cyclic component, meets a
preceding-boundary crossing line. This is derived from the original layer
root clauses and never assumed as a component certificate. -/
theorem toyMiddle_component_crossing
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (component : (data.incidence.inducedBondMultigraph orientation
      (data.layers.toyMiddleAtoms lower upper)).Component) :
    ∃ root ∈ data.layers.linesCrossingAt previous,
      data.layers.LineMeetsToyComponent orientation
        (data.layers.toyMiddleAtoms lower upper) component root := by
  let graph := data.incidence.inducedBondMultigraph orientation (data.layers.toyMiddleAtoms lower upper)
  let atom := graph.componentRepresentative component
  obtain ⟨root, hroot, other, honline, hsame⟩ :=
    data.toyMiddle_root_path hdata hclauses lower previous upper hprevious atom
  refine ⟨root, hroot, other, ?_, honline⟩
  have hcomp := (graph.componentOf_eq_iff atom other).mpr
    ((data.incidence.inducedBondMultigraph_sameComponent_iff orientation _ atom other).mpr hsame)
  exact hcomp.symm.trans (Quotient.out_eq component)

/-- Definition 11.23(3)'s exceptional-component estimate, with the source
root coverage and interval line uniqueness both now proved. -/
theorem toyMiddle_exceptional_card_le_connectedCrossings
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1) :
    (data.layers.toyExceptionalComponents orientation (data.layers.toyMiddleAtoms lower upper)
      (data.layers.linesCrossingAt previous)).card ≤
      (data.layers.toyConnectedCrossings orientation (data.layers.toyMiddleAtoms lower upper)
        (data.layers.linesCrossingAt previous)).card :=
  data.layers.toyMiddle_exceptional_card_le_connectedCrossings_of_paths
    hdata.layerWellFormed hdata.linePathWellFormed orientation lower previous upper
    (fun component _ => data.toyMiddle_component_crossing hdata hclauses orientation
      lower previous upper hprevious component)

/-- The exact line alternative at the top boundary: an incoming crossing
has an actual upper atom, or continues through the upper boundary. The
second alternative is explicitly present in Definition 3.20(1b). -/
theorem toy_crossing_has_upper_atom_or_crosses_upper
    {lower previous upper : AtomLayer data.layers.bounds}
    (hclause : data.Definition320ClauseBAt hdata upper)
    (hprevious : previous.1 + 1 = upper.1) (horder : lower.1 < upper.1)
    {line : data.incidence.Line} (hline : line ∈ data.layers.linesCrossingAt previous) :
    (∃ atom ∈ data.layers.toyUpperAtoms lower upper, data.incidence.AtomOnLine atom line) ∨
      line ∈ data.layers.linesCrossingAt upper := by
  have hcross := (data.layers.lineCrossesAt_iff_endpointIndex line previous).mp
    ((data.layers.mem_linesCrossingAt previous line).mp hline)
  have hoccurs : line ∈ data.layers.linesOccurringAt upper := by
    apply (data.layers.mem_linesOccurringAt upper line).mpr
    apply (data.layers.lineOccursAt_iff_endpointIndex line upper).mpr
    exact ⟨by omega, by omega⟩
  rcases hclause.1 line hoccurs with ⟨root, _, atom, _, hatom, _, honline, _, _⟩ | hroot
  · have heq := (data.layers.mem_atomsAt upper atom).mp hatom
    exact Or.inl ⟨atom, (data.layers.mem_toyUpperAtoms lower upper atom).mpr
      ⟨by rw [heq]; exact horder, by rw [heq]⟩, honline⟩
  · exact Or.inr hroot

/-- The number of counted lines lacking an actual upper atom is bounded by
`s_upper`, not forced to zero by the source layer clauses. This estimate
retains the literal exceptional line identities and the original constant. -/
theorem toy_counted_without_upper_atom_card_le_crossingCount
    {lower previous upper : AtomLayer data.layers.bounds}
    (hclause : data.Definition320ClauseBAt hdata upper)
    (orientation : data.incidence.BondOrientationWellFormed)
    (hprevious : previous.1 + 1 = upper.1) (horder : lower.1 < upper.1) :
    ((data.layers.toyConnectedCrossings orientation (data.layers.toyConnectionAtoms lower upper)
      (data.layers.linesCrossingAt previous)).filter fun line =>
        ¬ ∃ atom ∈ data.layers.toyUpperAtoms lower upper, data.incidence.AtomOnLine atom line).card ≤
      data.layers.toyCrossingCount upper := by
  classical
  apply Finset.card_le_card
  intro line hline
  have hparts := Finset.mem_filter.mp hline
  have hcross := (data.layers.mem_toyConnectedCrossings orientation _ _ line).mp hparts.1
  exact (data.toy_crossing_has_upper_atom_or_crosses_upper hdata hclause
    hprevious horder hcross.1).resolve_left hparts.2

end
end Boltzmann.Molecule.MoleculeData
