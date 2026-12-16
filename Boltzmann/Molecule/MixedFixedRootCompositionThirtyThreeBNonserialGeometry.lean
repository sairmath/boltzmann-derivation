module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLeaf
public import Boltzmann.Molecule.OriginalNonserialCCFourBranchNativeDensity

/-!
# The nonserial `{33B}` leaf: geometry, threshold and separated set

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed Case 3 (neither fixed
end serial with the bond), printed pp. 81–82, (9.42)–(9.45), with the lower
gaps of (9.23), and Definition 7.3 (printed pp. 64–65).

* `NonserialGeometry L lwf` records exactly the geometric hypotheses of the
  existing explicit identity
  `OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density`
  for a two-atom C–C leaf: the higher atom `F` carries the fixed top end
  `F.top0`, the lower atom `G` the fixed bottom end `G.bottom1`, and the unique
  bond is `F.bottom1 = G.top0`. Nothing analytic is a field.
* `NonserialGeometry.topEdge`, `NonserialGeometry.bottomEdge` (a genuine bottom
  end), `NonserialGeometry.fixed_cases`, and `NonserialGeometry.chart`, the
  existing ordered fixed-pair chart (first `F.top0`, second `G.bottom1`), with
  `NonserialGeometry.chart_restrict`.
* `nonserialDelta d` and `nonserialThreshold d`: the tolerance and the epsilon
  threshold of that identity, chosen ONCE from the dimension alone by
  `Classical.choose`, before any geometry, epsilon, reference normal or test;
  `0 < nonserialDelta d ≤ 1/2` and `0 < nonserialThreshold d ≤ 1`.
* `NonserialGeometry.Separated g d epsilon`: verbatim the support condition of
  that identity (the clock gap of `F` and `G`, and the velocity gap of any two
  distinct edges at a common atom, are at least `epsilon ^ upsilon d`); it is
  measurable (`NonserialGeometry.measurableSet_separated`) and invariant under
  the common phase translation `stateShift`, clocks kept
  (`NonserialGeometry.stateShift_mem_separated`).

## Nonclaims

No kernel, density, source law, fiber law or estimate is stated here. In
particular the existing identity is NOT asserted for tests charging the
complement of `Separated`, nor for `epsilon` above `nonserialThreshold d`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory Section14RootPhaseShift
open scoped ENNReal

noncomputable section

/-! ## The nonserial geometry -/

/-- The literal geometric hypotheses of the existing explicit identity for the
printed Case 3 of a two-atom C–C `{33B}` leaf: `F.top0` and `G.bottom1` are the
two fixed ends and the unique bond is `F.bottom1 = G.top0`. -/
structure NonserialGeometry (L : MoleculeData) (lwf : L.WellFormed) : Type where
  /-- The higher atom, carrying the fixed top end. -/
  F : L.incidence.Atom
  /-- The lower atom, carrying the fixed bottom end. -/
  G : L.incidence.Atom
  different : F ≠ G
  exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G
  presentations : L.incidence.Definition73AtomBranchPresentationFamily
  bond : L.incidence.Edge
  bondForm : L.incidence.edgeForm bond = .bond
  uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond
  firstBond : (presentations F).bottomEdgeAtSlot 1 = bond
  secondBond : (presentations G).topEdgeAtSlot 0 = bond
  fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
    edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1
  noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd
  hCF : L.incidence.atomKind F = .C
  hCG : L.incidence.atomKind G = .C

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- `F`'s fixed top edge `F.top0`. -/
def topEdge (g : NonserialGeometry L lwf) : L.incidence.Edge :=
  (g.presentations g.F).topEdgeAtSlot 0

/-- `G`'s fixed bottom end `G.bottom1`. -/
def bottomEdge (g : NonserialGeometry L lwf) : L.incidence.BottomEnd :=
  ⟨(g.presentations g.G).bottomEdgeAtSlot 1,
    bottomSlot_isBottomEnd _ 1 ((g.fixed_shape _).mpr (Or.inr rfl))⟩

theorem topEdge_fixed (g : NonserialGeometry L lwf) : g.topEdge ∈ L.incidence.fixedEndEdges :=
  (g.fixed_shape _).mpr (Or.inl rfl)

theorem bottomEdge_fixed (g : NonserialGeometry L lwf) :
    g.bottomEdge.1 ∈ L.incidence.fixedEndEdges :=
  (g.fixed_shape _).mpr (Or.inr rfl)

/-- The two fixed ends are the only fixed ends. -/
theorem fixed_cases (g : NonserialGeometry L lwf) (edge : L.incidence.Edge)
    (fixed : edge ∈ L.incidence.fixedEndEdges) : edge = g.topEdge ∨ edge = g.bottomEdge.1 :=
  (g.fixed_shape edge).mp fixed

/-- The ordered fixed-pair chart of the existing identity: first `F.top0`,
second `G.bottom1`. -/
def chart (g : NonserialGeometry L lwf) (d : ℕ) :
    Definition73FixedPhaseConfiguration d L.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  IncomingOMixedFixedPairVolume.fixedPairChart L lwf g.F g.G g.presentations g.fixed_shape d

theorem chart_restrict (g : NonserialGeometry L lwf) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d L.incidence) :
    g.chart d (definition73RestrictFixedPhase d L.incidence phases) =
      (phases g.topEdge, phases g.bottomEdge.1) :=
  rfl

end NonserialGeometry

/-! ## The dimension-only tolerance and threshold -/

/-- The inverse/Jacobian tolerance of the existing identity, chosen once from
the dimension. -/
def nonserialDelta (d : ℕ) : ℝ :=
  Classical.choose
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)

/-- **The epsilon threshold** of the existing identity, chosen once from the
dimension (after the tolerance `nonserialDelta d`, before everything else). -/
def nonserialThreshold (d : ℕ) : ℝ :=
  Classical.choose (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.2

theorem nonserialDelta_pos (d : ℕ) : 0 < nonserialDelta d :=
  (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).1

theorem nonserialDelta_le_half (d : ℕ) : nonserialDelta d ≤ 1 / 2 :=
  (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.1

theorem nonserialThreshold_pos (d : ℕ) : 0 < nonserialThreshold d :=
  (Classical.choose_spec (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.2).1

theorem nonserialThreshold_le_one (d : ℕ) : nonserialThreshold d ≤ 1 :=
  (Classical.choose_spec (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.2).2.1

/-! ## The separated set of (9.23) -/

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- **The separated set**: verbatim the support condition of the existing
identity (clock gap of `F` and `G`, and velocity gaps of distinct edges at a
common atom, at least `epsilon ^ upsilon d`). -/
def Separated (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  {state | epsilon ^ RawIncidence.upsilon d ≤ |state.2 g.F - state.2 g.G| ∧
    (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
      edge ≠ edge' →
      (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
      (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
      epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)}

theorem measurableSet_separated (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) :
    MeasurableSet (g.Separated d epsilon) := by
  have clocks : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      |state.2 g.F - state.2 g.G|) :=
    (((measurable_pi_apply g.F).comp measurable_snd).sub
      ((measurable_pi_apply g.G).comp measurable_snd)).abs
  have gap : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 g.F - state.2 g.G|} :=
    measurableSet_le measurable_const clocks
  have velocities : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      ∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun atom => MeasurableSet.iInter fun edge =>
      MeasurableSet.iInter fun edge' => ?_
    have difference : Measurable
        (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
          ‖(state.1 edge).2 - (state.1 edge').2‖) :=
      ((((measurable_pi_apply edge).comp measurable_fst).snd).sub
        (((measurable_pi_apply edge').comp measurable_fst).snd)).norm
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const difference
  exact gap.inter velocities

/-- The separated set is invariant under the common phase translation of every
edge, clocks kept. -/
theorem stateShift_mem_separated (g : NonserialGeometry L lwf) {d : ℕ} {epsilon : ℝ}
    (offset : PhasePoint d) (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    stateShift offset state ∈ g.Separated d epsilon ↔ state ∈ g.Separated d epsilon := by
  simp only [Separated, Set.mem_ofPred_eq, stateShift, Prod.snd_add, add_sub_add_right_eq_sub]

end NonserialGeometry

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
