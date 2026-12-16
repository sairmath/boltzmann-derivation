module

public import Boltzmann.Molecule.Section10.RegularClosedPrefixCycle
public import Boltzmann.Molecule.InitialGainRepresentative
public import Boltzmann.Molecule.Cutting.ToyLineCycle

/-!
# Actual closed-prefix roots for the author-corrected initial support

This is the original Proposition 10.4(9) descent/ascension argument with
its bottom Clause D support extended to the shared link-or-gain predicate.
All layer order, distinct-root and cycle arguments are unchanged. It is
needed by the actual Proposition 12.9(8) exception producer used in the
Proposition 12.15/12.17 initial branch. No support conclusion or single-root
vanishing is added as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
variable {M : RawIncidence}

private theorem initialGain_closedPrefix_convex (data : LayerData M)
    (upper : AtomLayer data.bounds) :
    ∀ first last middle : M.Atom,
      first ∈ data.regularClosedPrefixAtoms upper →
      last ∈ data.regularClosedPrefixAtoms upper →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 →
      middle ∈ data.regularClosedPrefixAtoms upper := by
  intro _ last middle _ hlast _ hhi
  exact (data.mem_regularClosedPrefixAtoms upper middle).mpr
    (hhi.trans ((data.mem_regularClosedPrefixAtoms upper last).mp hlast))

private theorem initialGain_closedPrefix_connection_trans (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (upper : AtomLayer data.bounds) {first middle last : M.Line}
    (hfirst : M.LinesConnectedVia (data.regularClosedPrefixAtoms upper) first middle)
    (hlast : M.LinesConnectedVia (data.regularClosedPrefixAtoms upper) middle last) :
    M.LinesConnectedVia (data.regularClosedPrefixAtoms upper) first last :=
  data.toy_linesConnectedVia_trans_of_layer_convex hdata hpath _
    (data.initialGain_closedPrefix_convex upper) hfirst hlast

private theorem initialGain_closedPrefix_cycle_transport (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (upper : AtomLayer data.bounds) {first second : M.Line}
    (hconn : M.LinesConnectedVia (data.regularClosedPrefixAtoms upper) first second)
    (hcycle : ∃ component : (M.inducedBondMultigraph orientation
        (data.regularClosedPrefixAtoms upper)).Component,
      data.LineMeetsToyComponent orientation (data.regularClosedPrefixAtoms upper) component second ∧
        0 < ((M.inducedBondMultigraph orientation
          (data.regularClosedPrefixAtoms upper)).componentSubgraph component).circuitRank) :
    ∃ component : (M.inducedBondMultigraph orientation
        (data.regularClosedPrefixAtoms upper)).Component,
      data.LineMeetsToyComponent orientation (data.regularClosedPrefixAtoms upper) component first ∧
        0 < ((M.inducedBondMultigraph orientation
          (data.regularClosedPrefixAtoms upper)).componentSubgraph component).circuitRank := by
  obtain ⟨a, b, ha, hb, hal, hbl, hab⟩ := hconn
  obtain ⟨component, ⟨c, hc, hcl⟩, hcycle⟩ := hcycle
  have hbc := data.toy_sameLine_connected_of_layer_convex hdata hpath _
    (data.initialGain_closedPrefix_convex upper) second ⟨b, hb⟩ c hbl hcl
  have hac := Relation.EqvGen.trans _ _ _ hab hbc
  have hcomp := ((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
    ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hac)
  exact ⟨component, ⟨⟨a, ha⟩, hcomp.trans hc, hal⟩, hcycle⟩

end
end Boltzmann.Molecule.LayerData

namespace Boltzmann.Molecule.InitialGainSet

/-- The original Definition 3.19 support reader with only its terminal
alternative extended to the author's selected original gain ends. -/
def FormsInitialSupportWithin {data : MoleculeData} (gain : InitialGainSet data)
    (wf : data.WellFormed) (atoms : Finset data.incidence.Atom)
    (line : data.incidence.Line) : Prop :=
  ∃ supported : data.incidence.Line,
    (supported = line ∨ data.incidence.LinesConnectedVia atoms line supported) ∧
      gain.LineHasInitialSupport wf supported

end Boltzmann.Molecule.InitialGainSet

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable
variable (data : MoleculeData) (hdata : data.WellFormed) (gain : InitialGainSet data)

private theorem initialGain_closedPrefix_support_transport
    (upper : AtomLayer data.layers.bounds) {first second : data.incidence.Line}
    (hconn : data.incidence.LinesConnectedVia (data.layers.regularClosedPrefixAtoms upper)
      first second)
    (hlink : gain.FormsInitialSupportWithin hdata
      (data.layers.regularClosedPrefixAtoms upper) second) :
    gain.FormsInitialSupportWithin hdata (data.layers.regularClosedPrefixAtoms upper) first := by
  obtain ⟨linked, heq | hlinked, hlink⟩ := hlink
  · exact ⟨linked, Or.inr (heq.symm ▸ hconn), hlink⟩
  · exact ⟨linked, Or.inr (data.layers.initialGain_closedPrefix_connection_trans
      hdata.layerWellFormed hdata.linePathWellFormed upper hconn hlinked), hlink⟩

private theorem initialGain_closedPrefix_roots_alternative
    (orientation : data.incidence.BondOrientationWellFormed)
    (upper : AtomLayer data.layers.bounds)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 ≤ upper.1 →
      data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer : AtomLayer data.layers.bounds, layer.1 ≤ upper.1 →
      gain.Definition320ClauseDAt hdata layer)
    (current : AtomLayer data.layers.bounds) (hcurrentUpper : current.1 ≤ upper.1)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt current) :
    (∃ other ∈ data.layers.linesCrossingAt current, other ≠ line ∧
      data.incidence.LinesConnectedVia
        (data.layers.regularClosedPrefixAtoms current) line other) ∨
    (∃ component : (data.incidence.inducedBondMultigraph orientation
        (data.layers.regularClosedPrefixAtoms upper)).Component,
      data.layers.LineMeetsToyComponent orientation
        (data.layers.regularClosedPrefixAtoms upper) component line ∧
      0 < ((data.incidence.inducedBondMultigraph orientation
        (data.layers.regularClosedPrefixAtoms upper)).componentSubgraph component).circuitRank) ∨
    gain.FormsInitialSupportWithin hdata (data.layers.regularClosedPrefixAtoms upper) line := by
  generalize hfuel : current.1 = fuel
  induction fuel using Nat.strong_induction_on generalizing current line with
  | _ fuel ih =>
      have hlocalCurrent := data.layers.regularClosedPrefixAtoms_contains_layer
        (layer := current) le_rfl
      have hlocalUpper := data.layers.regularClosedPrefixAtoms_contains_layer hcurrentUpper
      have hclause := hD current hcurrentUpper
      by_cases hbottom : current = data.layers.bounds.bottom
      · rw [InitialGainSet.Definition320ClauseDAt, ite_eq_left hbottom] at hclause
        rcases hclause line (hbottom ▸ hline) with ⟨other, ho, hne, hconn⟩ | ⟨linked, hlink, hconn⟩ | hlink
        · exact Or.inl ⟨other, hbottom.symm ▸ ho, hne,
            data.incidence.toy_linesConnectedVia_mono hlocalCurrent (hbottom.symm ▸ hconn)⟩
        · exact Or.inr (Or.inr ⟨linked, Or.inr
            (data.incidence.toy_linesConnectedVia_mono hlocalUpper (hbottom.symm ▸ hconn)), hlink⟩)
        · exact Or.inr (Or.inr
            ⟨line, Or.inl rfl, hlink⟩)
      · rw [InitialGainSet.Definition320ClauseDAt, ite_eq_right hbottom] at hclause
        obtain ⟨previous, hprevious, hclause⟩ := hclause
        rcases hclause line hline with hother | hold
        · obtain ⟨other, ho, hne, hconn⟩ := hother
          exact Or.inl ⟨other, ho, hne,
            data.incidence.toy_linesConnectedVia_mono hlocalCurrent hconn⟩
        · have hold' : ∃ old ∈ data.layers.linesCrossingAt previous,
              line = old ∨ data.incidence.LinesConnectedVia (data.layers.atomsAt current) line old := by
            rcases hold with ⟨old, ho, hconn⟩ | ho
            · exact ⟨old, ho, Or.inr hconn⟩
            · exact ⟨line, ho, Or.inl rfl⟩
          obtain ⟨old, hold, hhead⟩ := hold'
          have hi := ih previous.1 (by omega) previous (by omega) old hold rfl
          rcases hi with ⟨other, hother, hne, hlow⟩ | hcycle | hlink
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
              have hlow' : data.incidence.LinesConnectedVia
                  (data.layers.toyConnectionAtoms data.layers.bounds.bottom current) old other := by
                apply data.incidence.toy_linesConnectedVia_mono (A := data.layers.regularClosedPrefixAtoms previous)
                  ?_ hlow
                intro atom member
                have bound := (data.layers.mem_regularClosedPrefixAtoms _ _).mp member
                exact (data.layers.mem_toyConnectionAtoms _ _ _).mpr
                  ⟨(data.layers.atomLayer atom).lower_le, by omega⟩
              have hcycle := data.layers.regularClosedPrefix_cycle_of_separated_line_connections
                hdata.layerWellFormed hdata.linePathWellFormed orientation current upper hcurrentUpper
                old other hne.symm hlow' hhigh
              right; left
              rcases hhead with heq | hhead
              · exact heq.symm ▸ hcycle
              · exact data.layers.initialGain_closedPrefix_cycle_transport hdata.layerWellFormed
                  hdata.linePathWellFormed orientation upper
                  (data.incidence.toy_linesConnectedVia_mono hlocalUpper hhead) hcycle
            · have hlowCurrent := data.incidence.toy_linesConnectedVia_mono
                (data.layers.regularClosedPrefixAtoms_mono (lower := previous) (upper := current) (by omega)) hlow
              have hfirst : data.incidence.LinesConnectedVia
                  (data.layers.regularClosedPrefixAtoms current) line other := by
                rcases hhead with heq | hhead
                · exact heq.symm ▸ hlowCurrent
                · exact data.layers.initialGain_closedPrefix_connection_trans hdata.layerWellFormed
                    hdata.linePathWellFormed current
                    (data.incidence.toy_linesConnectedVia_mono hlocalCurrent hhead) hlowCurrent
              refine Or.inl ⟨root, hroot, hrootLine, ?_⟩
              rcases hup with heq | hup
              · exact heq ▸ hfirst
              · exact data.layers.initialGain_closedPrefix_connection_trans hdata.layerWellFormed
                  hdata.linePathWellFormed current hfirst
                  (data.incidence.toy_linesConnectedVia_mono hlocalCurrent hup)
          · right; left
            rcases hhead with heq | hhead
            · exact heq.symm ▸ hcycle
            · exact data.layers.initialGain_closedPrefix_cycle_transport hdata.layerWellFormed
                hdata.linePathWellFormed orientation upper
                (data.incidence.toy_linesConnectedVia_mono hlocalUpper hhead) hcycle
          · right; right
            rcases hhead with heq | hhead
            · exact heq.symm ▸ hlink
            · exact data.initialGain_closedPrefix_support_transport hdata gain upper
                (data.incidence.toy_linesConnectedVia_mono hlocalUpper hhead) hlink

/-- Proposition 10.4(9) on the literal closed prefix, derived from the
original B/D clauses with arbitrary initial support, including the top layer. -/
theorem initialGain_regularClosedPrefix_connection_alternative_of_clauses
    (upper : AtomLayer data.layers.bounds)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 ≤ upper.1 →
      data.Definition320ClauseBAt hdata layer)
    (hD : ∀ layer : AtomLayer data.layers.bounds, layer.1 ≤ upper.1 →
      gain.Definition320ClauseDAt hdata layer)
    (line : data.incidence.Line) (hline : line ∈ data.layers.linesCrossingAt upper) :
    (∃ other ∈ data.layers.linesCrossingAt upper, other ≠ line ∧
      data.incidence.LinesConnectedVia (data.layers.regularClosedPrefixAtoms upper) line other) ∨
    data.incidence.LineConnectedToCycleWithin hdata.bondOrientation
      (data.layers.regularClosedPrefixAtoms upper) line ∨
    gain.FormsInitialSupportWithin hdata (data.layers.regularClosedPrefixAtoms upper) line := by
  rcases data.initialGain_closedPrefix_roots_alternative hdata gain hdata.bondOrientation upper
    hB hD upper le_rfl line hline with other | ⟨component, meets, positive⟩ | linked
  · exact Or.inl other
  · exact Or.inr (Or.inl (data.layers.toy_lineConnectedToCycleWithin_of_component_pos
      hdata.bondOrientation _ meets positive))
  · exact Or.inr (Or.inr linked)

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.InitialGainMolecule

/-- The actual corrected source's shared Exact F clauses produce the
mixed-support alternative on every actual closed prefix. -/
theorem exactF_closedPrefix_initialSupport_alternative
    (source : InitialGainMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (upper : AtomLayer source.molecule.data.layers.bounds)
    (line : source.molecule.data.incidence.Line)
    (crossing : line ∈ source.molecule.data.layers.linesCrossingAt upper) :
    (∃ other ∈ source.molecule.data.layers.linesCrossingAt upper, other ≠ line ∧
      source.molecule.data.incidence.LinesConnectedVia
        (source.molecule.data.layers.regularClosedPrefixAtoms upper) line other) ∨
    source.molecule.data.incidence.LineConnectedToCycleWithin source.molecule.wellFormed.bondOrientation
      (source.molecule.data.layers.regularClosedPrefixAtoms upper) line ∨
    source.gain.FormsInitialSupportWithin source.molecule.wellFormed
      (source.molecule.data.layers.regularClosedPrefixAtoms upper) line :=
  source.molecule.data.initialGain_regularClosedPrefix_connection_alternative_of_clauses
    source.molecule.wellFormed source.gain upper
    (fun layer _ => member.2.2.2.2.1 layer)
    (fun layer _ => member.2.2.2.2.2.2 layer) line crossing

end Boltzmann.Molecule.InitialGainMolecule
