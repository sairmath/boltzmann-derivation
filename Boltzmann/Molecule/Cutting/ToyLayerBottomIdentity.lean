module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomTransport
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycle

/-!
# The bottom connection identity from exact source layer clauses

Root descent and ascent use original line identities. If the two ascending
routes return to the same root, the separated-slab cycle theorem supplies
the cycle in that root's actual component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (hdata : data.WellFormed)

private theorem toy_prefix_roots_alternative
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line)
    (orientation : data.incidence.BondOrientationWellFormed)
    (upper : AtomLayer data.layers.bounds)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseDAt hdata layer)
    (hjoin : ∀ current : AtomLayer data.layers.bounds, current.1 < upper.1 →
      ∀ first second : data.incidence.Line, first ≠ second →
        data.incidence.LinesConnectedVia
          (data.layers.toyConnectionAtoms data.layers.bounds.bottom current) first second →
        data.incidence.LinesConnectedVia (data.layers.atomsAt current) first second →
        ∃ component : (data.incidence.inducedBondMultigraph orientation
            (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper)).Component,
          data.layers.LineMeetsToyComponent orientation
            (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper) component first ∧
          0 < ((data.incidence.inducedBondMultigraph orientation
            (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper)).componentSubgraph component).circuitRank)
    (current next : AtomLayer data.layers.bounds) (hnext : current.1 + 1 = next.1)
    (hnextUpper : next.1 ≤ upper.1)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt current) :
    (∃ other ∈ data.layers.linesCrossingAt current, other ≠ line ∧
      data.incidence.LinesConnectedVia
        (data.layers.toyConnectionAtoms data.layers.bounds.bottom next) line other) ∨
    ∃ component : (data.incidence.inducedBondMultigraph orientation
        (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper)).Component,
      data.layers.LineMeetsToyComponent orientation
        (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper) component line ∧
      0 < ((data.incidence.inducedBondMultigraph orientation
        (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper)).componentSubgraph component).circuitRank := by
  generalize hfuel : current.1 = fuel
  induction fuel using Nat.strong_induction_on generalizing current next line with
  | _ fuel ih =>
      have hcurrentNext : current.1 < next.1 := by omega
      have hcurrentUpper : current.1 < upper.1 := hcurrentNext.trans_le hnextUpper
      have hlocalNext := data.layers.toyConnectionAtoms_contains_layer hcurrentNext
      have hlocalUpper := data.layers.toyConnectionAtoms_contains_layer hcurrentUpper
      have hclause := hD current hcurrentUpper
      by_cases hbottom : current = data.layers.bounds.bottom
      · rw [Definition320ClauseDAt, ite_eq_left hbottom] at hclause
        rcases hclause line (hbottom ▸ hline) with ⟨other, ho, hne, hconn⟩ | ⟨linked, hlink, _⟩ | hlink
        · refine Or.inl ⟨other, hbottom.symm ▸ ho, hne, ?_⟩
          exact data.incidence.toy_linesConnectedVia_mono hlocalNext (hbottom.symm ▸ hconn)
        · exact False.elim (hnoInitial linked hlink)
        · exact False.elim (hnoInitial line hlink)
      · rw [Definition320ClauseDAt, ite_eq_right hbottom] at hclause
        obtain ⟨previous, hprevious, hclause⟩ := hclause
        rcases hclause line hline with hother | hold
        · obtain ⟨other, ho, hne, hconn⟩ := hother
          exact Or.inl ⟨other, ho, hne, data.incidence.toy_linesConnectedVia_mono hlocalNext hconn⟩
        · have hold' : ∃ old ∈ data.layers.linesCrossingAt previous,
              line = old ∨ data.incidence.LinesConnectedVia (data.layers.atomsAt current) line old := by
            rcases hold with ⟨old, ho, hconn⟩ | ho
            · exact ⟨old, ho, Or.inr hconn⟩
            · exact ⟨line, ho, Or.inl rfl⟩
          obtain ⟨old, hold, hhead⟩ := hold'
          have hi := ih previous.1 (by omega) previous current hprevious
            (Nat.le_of_lt hcurrentUpper) old hold rfl
          rcases hi with ⟨other, hother, hne, hlow⟩ | hcycle
          · obtain ⟨root, hroot, hup⟩ := data.toy_crossing_ascends_one hdata hprevious
              (hB current hcurrentUpper) hother
            by_cases hrootLine : root = line
            · have hhigh : data.incidence.LinesConnectedVia (data.layers.atomsAt current) old other := by
                rcases hhead with heq | hhead
                · rcases hup with hup | hup
                  · exact False.elim (hne (hup.trans hrootLine |>.trans heq))
                  · have hh : data.incidence.LinesConnectedVia (data.layers.atomsAt current) other old :=
                      (hrootLine.trans heq) ▸ hup
                    exact data.incidence.linesConnectedVia_symm _ hh
                · rcases hup with hup | hup
                  · exact (hup.trans hrootLine).symm ▸ data.incidence.linesConnectedVia_symm _ hhead
                  · exact data.layers.toyLayer_linesConnectedVia_trans
                      hdata.layerWellFormed hdata.linePathWellFormed current
                      (data.incidence.linesConnectedVia_symm _ hhead)
                      (data.incidence.linesConnectedVia_symm _ (hrootLine ▸ hup))
              have hcycle := hjoin current hcurrentUpper old other hne.symm hlow hhigh
              right
              rcases hhead with heq | hhead
              · exact heq.symm ▸ hcycle
              · exact data.layers.toyConnection_cycle_transport hdata.layerWellFormed
                  hdata.linePathWellFormed orientation data.layers.bounds.bottom upper
                  (data.incidence.toy_linesConnectedVia_mono hlocalUpper hhead) hcycle
            · have hlowNext := data.incidence.toy_linesConnectedVia_mono
                (data.layers.toyConnectionAtoms_mono_upper (Nat.le_of_lt hcurrentNext)) hlow
              have hfirst : data.incidence.LinesConnectedVia
                  (data.layers.toyConnectionAtoms data.layers.bounds.bottom next) line other := by
                rcases hhead with heq | hhead
                · exact heq.symm ▸ hlowNext
                · exact data.layers.toyConnection_linesConnectedVia_trans hdata.layerWellFormed
                    hdata.linePathWellFormed data.layers.bounds.bottom next
                    (data.incidence.toy_linesConnectedVia_mono hlocalNext hhead) hlowNext
              refine Or.inl ⟨root, hroot, hrootLine, ?_⟩
              rcases hup with heq | hup
              · exact heq ▸ hfirst
              · exact data.layers.toyConnection_linesConnectedVia_trans hdata.layerWellFormed
                  hdata.linePathWellFormed data.layers.bounds.bottom next hfirst
                  (data.incidence.toy_linesConnectedVia_mono hlocalNext hup)
          · right
            rcases hhead with heq | hhead
            · exact heq.symm ▸ hcycle
            · exact data.layers.toyConnection_cycle_transport hdata.layerWellFormed
                hdata.linePathWellFormed orientation data.layers.bounds.bottom upper
                (data.incidence.toy_linesConnectedVia_mono hlocalUpper hhead) hcycle

/-- The source bottom-prefix connection property follows from the exact B/D
clauses below the chosen upper boundary and absence of initial links. The
cycle case is proved on the literal induced component, including parallel
edge identities; no Proposition 10.4 conclusion is assumed here. -/
theorem toy_crossingConnected_bottom_of_below_clauses
    (orientation : data.incidence.BondOrientationWellFormed)
    (previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseDAt hdata layer)
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt previous) :
    data.layers.ToyCrossingConnected orientation
      (data.layers.toyConnectionAtoms data.layers.bounds.bottom upper)
      (data.layers.linesCrossingAt previous) line := by
  have hjoin (current : AtomLayer data.layers.bounds) (hc : current.1 < upper.1)
      (first second : data.incidence.Line) (hne : first ≠ second)
      (hlow : data.incidence.LinesConnectedVia
        (data.layers.toyConnectionAtoms data.layers.bounds.bottom current) first second)
      (hhigh : data.incidence.LinesConnectedVia (data.layers.atomsAt current) first second) :=
    data.layers.toyConnection_cycle_of_separated_line_connections
      hdata.layerWellFormed hdata.linePathWellFormed orientation current upper hc
      first second hne hlow hhigh
  rcases data.toy_prefix_roots_alternative hdata hnoInitial orientation upper hB hD hjoin
      previous upper hprevious le_rfl line hline with ⟨other, ho, hne, hconn⟩ | ⟨component, hm, hc⟩
  · exact data.layers.toyCrossingConnected_of_linesConnectedVia orientation _ _ ho hne hconn
  · exact ⟨component, hm, Or.inr hc⟩

/-- **Definition 11.23(2), bottom identity.** Every original crossing is
proved connected before taking the cardinality of the existing v-star set.
Only physical layers strictly below the selected upper boundary are used. -/
theorem toyConnectionCount_bottom_eq_of_below_clauses
    (orientation : data.incidence.BondOrientationWellFormed)
    (previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer : AtomLayer data.layers.bounds, layer.1 < upper.1 →
      data.Definition320ClauseDAt hdata layer)
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line) :
    data.layers.toyConnectionCount orientation previous upper data.layers.bounds.bottom =
      data.layers.toyCrossingCount previous :=
  data.layers.toyConnectionCount_bottom_eq orientation previous upper
    (data.toy_crossingConnected_bottom_of_below_clauses hdata orientation
      previous upper hprevious hB hD hnoInitial)

/-- The convenient whole-family clause interface. Empty canonical H0 support
supplies `hnoInitial` through the existing labeled-molecule source theorem. -/
theorem toyConnectionCount_bottom_eq_of_clauses
    (hB : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer, data.Definition320ClauseDAt hdata layer)
    (hnoInitial : ∀ line, ¬ data.LineHasInitialLink hdata line)
    (orientation : data.incidence.BondOrientationWellFormed)
    (previous upper : AtomLayer data.layers.bounds) (hprevious : previous.1 + 1 = upper.1) :
    data.layers.toyConnectionCount orientation previous upper data.layers.bounds.bottom =
      data.layers.toyCrossingCount previous :=
  data.toyConnectionCount_bottom_eq_of_below_clauses hdata orientation previous upper hprevious
    (fun layer _ => hB layer) (fun layer _ => hD layer) hnoInitial

end
end Boltzmann.Molecule.MoleculeData
