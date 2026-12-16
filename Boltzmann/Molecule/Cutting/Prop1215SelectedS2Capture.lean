module

public import Boltzmann.Molecule.Cutting.Prop1215ThreeC
public import Boltzmann.Molecule.Cutting.Prop1213Bounds

/-!
# Selected S2 lines supply capture and partner separation

The original S2 exclusion above the selected lower layer applies to the
literal open middle by the existing admissible eta producer. Consequently
each middle component meeting this selected line satisfies the original
P12.13 Y eligibility conditions. The same exclusion separates crossing-line
partners outside thin-D.

This supplies capture, Y closure and separation for the original partner
consumer. It does not produce endpoints outside thin-D, a crossing bond,
a cleanup run, a cycle/stem route or the complete S3 connection bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2593_selected_middle_exclusion
    {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K)
    (hwf : Rf.WellFormed hbond gamma)
    {zetaD : ThinLayer data.bounds} (lower : sel.zetaD = some zetaD)
    {p : M.Line} (hp : p ∈ c1215S2 sel.upper zetaD) :
    (¬ M.LineConnectedToCycleWithin hbond
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU) p) ∧
    (∀ q ∈ data.linesCrossingAt sel.upper.layerBelow, q ≠ p →
      ¬ M.LinesConnectedVia
        (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU) p q) := by
  classical
  have selected := c1215S2_subset_lineSet sel.upper zetaD hp
  rcases b1213Eta_exists_some sel hwf zetaD lower with empty | eta
  · constructor
    · rintro ⟨a, _, _⟩
      have nonempty :
          (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU).Nonempty :=
        ⟨a.1, a.2⟩
      exact (Finset.nonempty_iff_ne_empty.mp nonempty) empty
    · intro q _ _ connection
      obtain ⟨a, _, ha, _, _, _, _⟩ := connection
      rw [empty] at ha
      exact Finset.notMem_empty a ha
  · obtain ⟨eta, admissible, above, below, middle⟩ := eta
    have excluded := ((c1215mem_S2 sel.upper zetaD p).mp hp).2 eta
      ((c1215mem_aboveSet data.bounds gamma zetaD sel.upper.zetaZero eta).mpr
        ⟨admissible, above, below⟩)
    constructor
    · intro cycle
      apply excluded
      refine (c1215mem_connectedSet sel.upper eta p).mpr ⟨selected, Or.inl ?_⟩
      rw [← middle]
      exact cycle
    · intro q hq distinct connection
      apply excluded
      refine (c1215mem_connectedSet sel.upper eta p).mpr
        ⟨selected, Or.inr ⟨q, hq, distinct, ?_⟩⟩
      rw [← middle]
      exact connection

/-- Original S2 membership and the literal selected Y supply capture,
component closure, and separation of every distinct original crossing-line
partner outside thin-D. No endpoint or target bond is supplied or produced. -/
theorem q1215_selectedS2_capture_and_separation
    {C : M.Opt1Setup} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (hwf : C.refinement.WellFormed C.hbond gamma)
    (lower : sel.zetaD = some C.zetaD)
    (upper : C.zetaU = sel.upper.zetaU)
    (selectedY : C.Ycomp = proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) sel.upper.zetaU)
    {p : M.Line} (hp : p ∈ c1215S2 sel.upper C.zetaD) :
    (∀ a ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.AtomOnLine a p → a ∈ C.Ycomp) ∧
    tc15YComponentClosed M C.refinement C.zetaD C.zetaU C.Ycomp ∧
    (∀ q ∈ C.layers.linesCrossingAt sel.upper.layerBelow, q ≠ p →
      ¬ M.LinesConnectedVia
        (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero \
          C.refinement.atomsAtThin C.zetaD) p q) := by
  classical
  let middle := C.refinement.atomsThinIoo C.zetaD C.zetaU
  have sourceMiddle :
      layerSelectionMiddle C.refinement sel.zetaD sel.upper.zetaU = middle := by
    rw [lower, b1213Middle_some, ← upper]
  have exclusion := c2593_selected_middle_exclusion sel hwf lower hp
  rw [sourceMiddle] at exclusion
  obtain ⟨notCycle, notConnected⟩ := exclusion
  have yIdentity : C.Ycomp = proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) C.zetaU := by
    rw [selectedY, upper]
  have selected := c1215S2_subset_lineSet sel.upper C.zetaD hp
  have crossing : p ∈ C.layers.linesCrossingAt sel.upper.layerBelow :=
    definition1212LineSet_subset C.layers C.refinement sel.upper.layerBelow
      sel.upper.layerOne sel.upper.thinIndex selected
  refine ⟨?_, ?_, ?_⟩
  · intro a ha onLine
    let c : M.BondComponent middle := M.atomBondComponent middle ⟨a, ha⟩
    have self : a ∈ M.componentOfClass middle c :=
      M.b1213mem_componentOfClass_self middle ⟨a, ha⟩
    have eligible : proposition1213IsYComponent C.hbond
        (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
        (M.componentOfClass middle c) := by
      refine ⟨⟨p, selected, ?_⟩, ?_⟩
      · rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨Finset.mem_filter.mpr ⟨crossing, a, self, onLine⟩, ?_⟩
        intro q hq
        by_contra distinct
        obtain ⟨crossingQ, b, hbComponent, onLineQ⟩ := Finset.mem_filter.mp hq
        obtain ⟨hb, component⟩ := (M.mem_componentOfClass middle c b).mp hbComponent
        have sameClass : M.atomBondComponent middle ⟨a, ha⟩ =
            M.atomBondComponent middle ⟨b, hb⟩ := component.symm
        exact notConnected q crossingQ distinct
          ⟨a, b, ha, hb, onLine, onLineQ,
            (M.bondComponentMk_eq_iff middle ⟨a, ha⟩ ⟨b, hb⟩).mp sameClass⟩
      · intro cycle
        apply notCycle
        refine ⟨⟨a, ha⟩, onLine, ?_⟩
        rw [M.b1213ConnectedComponentAtomsAt_eq]
        exact cycle
    rw [yIdentity]
    exact (M.b1213mem_proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) C.zetaU a).mpr ⟨c, eligible, self⟩
  · intro a ha b hb adjacent
    rw [yIdentity] at ha ⊢
    obtain ⟨c, eligible, haComponent⟩ :=
      (M.b1213mem_proposition1213Y C.refinement C.hbond
        (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
        (some C.zetaD) C.zetaU a).mp ha
    refine (M.b1213mem_proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) C.zetaU b).mpr ⟨c, eligible, ?_⟩
    obtain ⟨haMiddle, component⟩ :=
      (M.mem_componentOfClass middle c a).mp haComponent
    refine (M.mem_componentOfClass middle c b).mpr ⟨hb, ?_⟩
    exact ((M.bondComponentMk_eq_iff middle ⟨a, haMiddle⟩ ⟨b, hb⟩).mpr
      (Relation.EqvGen.rel _ _ adjacent)).symm.trans component
  · intro q hq distinct connection
    obtain ⟨a, b, ha, hb, onLine, onLineQ, same⟩ := connection
    have zeroBelow : sel.upper.zetaZero.Lt C.zetaU := by
      rw [upper]
      exact sel.upper.zetaZero_lt
    have inclusion := tc15_sdiff_subset_atomsThinIoo C.refinement
      (zetaD := C.zetaD) (zetaU := C.zetaU) zeroBelow
    exact notConnected q hq distinct
      ⟨a, b, inclusion ha, inclusion hb, onLine, onLineQ,
        M.lemma127_sameBondComponentWithin_mono inclusion same⟩

end Boltzmann.Molecule.RawIncidence
