module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Definition 7.3 associated-variable carriers and Proposition 7.5 normalization

This scratch slice formalizes the carrier, domain, product-volume, and epsilon
normalization statements on paper pp. 64--65.  The integrated edge carrier is
the literal set `E_*` of bonds and free ends (empty ends included), while fixed
ends remain a separate parameter carrier.  All coordinate changes below are
actual equivalences; no equality of cardinalities is used as a substitute for
a representation bridge.

The time domain is the strict domain printed in (7.5), on the exact atom
carrier.  Its layer bounds use real subtraction, and its parent inequality is
the oriented parent relation from Definition 3.5.  In particular, this file
does not replace (7.5) by the closed layer intervals used by other support
statements.

The exponent is the literal integer expression
`-(d - 1) * (|E_*| - 2|M|)`.  For a full, well-formed molecule it is reduced to
the particle-line exponent by the proved edge/atom/line incidence identity.
An explicit equivalence between the paper root carrier `H` and the actual root
lines then gives the complete elementary prefactor cancellation used in the
first paragraph of the proof of Proposition 7.5.

No Dirac distribution `Delta_n`, associated operator, input `Q_M`, equation
(7.7), equation (7.8), or change-of-variables identity (7.10)--(7.15) is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Classical
open scoped NNReal

noncomputable section

/-! ## Exact edge, phase, and time carriers -/

/-- Definition 7.3's integrated edge carrier `E_*`: bonds and free ends,
including empty ends and excluding fixed ends. -/
abbrev Definition73StarEdge (M : RawIncidence) :=
  {edge : M.Edge // edge ∈ M.starEdges}

/-- The complementary fixed-end carrier.  These variables are parameters of
the associated operator rather than integration variables. -/
abbrev Definition73FixedEdge (M : RawIncidence) :=
  {edge : M.Edge // edge ∈ M.fixedEndEdges}

/-- The phase variables integrated in (7.6), indexed by the actual `E_*`
carrier. -/
abbrev Definition73StarPhaseConfiguration (d : ℕ) (M : RawIncidence) :=
  Definition73StarEdge M → Boltzmann.PhasePoint d

/-- The fixed-end phase parameters left after integrating the `E_*`
variables. -/
abbrev Definition73FixedPhaseConfiguration (d : ℕ) (M : RawIncidence) :=
  Definition73FixedEdge M → Boltzmann.PhasePoint d

/-- All edge phase variables before splitting integrated and fixed ends. -/
abbrev Definition73AllEdgePhaseConfiguration (d : ℕ) (M : RawIncidence) :=
  M.Edge → Boltzmann.PhasePoint d

/-- Definition 7.3's collision/overlap times, on the exact atom carrier and
with codomain `R_+`. -/
abbrev Definition73AtomTimes (M : RawIncidence) := M.Atom → ℝ≥0

/-- The full tuple of variables integrated in (7.6). -/
abbrev Definition73AssociatedVariables (d : ℕ) (M : RawIncidence) :=
  Definition73StarPhaseConfiguration d M × Definition73AtomTimes M

@[simp]
theorem fintypeCard_definition73StarEdge (M : RawIncidence) :
    Fintype.card (Definition73StarEdge M) = M.starEdges.card := by
  classical
  simpa [Definition73StarEdge] using
    (Fintype.card_coe M.starEdges)

@[simp]
theorem fintypeCard_definition73FixedEdge (M : RawIncidence) :
    Fintype.card (Definition73FixedEdge M) = M.fixedEndEdges.card := by
  classical
  simpa [Definition73FixedEdge] using
    (Fintype.card_coe M.fixedEndEdges)

/-- `dz_{E_*}` is the genuine finite product of one-edge phase volume. -/
theorem definition73StarPhaseConfiguration_volume_eq_pi (d : ℕ)
    (M : RawIncidence) :
    (volume : Measure (Definition73StarPhaseConfiguration d M)) =
      Measure.pi (fun _ : Definition73StarEdge M ↦
        (volume : Measure (Boltzmann.PhasePoint d))) :=
  MeasureTheory.volume_pi

/-! ## The `E_*`/fixed partition and full-molecule specialization -/

/-- An edge is outside `E_*` exactly when it is a fixed nonempty end. -/
@[simp]
theorem RawIncidence.not_mem_starEdges_iff_mem_fixedEndEdges (M : RawIncidence)
    (edge : M.Edge) :
    edge ∉ M.starEdges ↔ edge ∈ M.fixedEndEdges := by
  cases hform : M.edgeForm edge with
  | bond => simp [hform]
  | nonemptyEnd status =>
      cases status <;> simp [hform]
  | emptyEnd => simp [hform]

/-- The star and fixed edges exhaust the exact raw edge carrier. -/
theorem starEdges_union_fixedEndEdges (M : RawIncidence) :
    M.starEdges ∪ M.fixedEndEdges = M.edgeFinset := by
  ext edge
  by_cases hstar : edge ∈ M.starEdges
  · simp [hstar]
  · have hfixed := (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp hstar
    simp [hstar, hfixed]

/-- Integrated star edges and fixed parameter edges are disjoint. -/
theorem disjoint_starEdges_fixedEndEdges (M : RawIncidence) :
    Disjoint M.starEdges M.fixedEndEdges := by
  refine Finset.disjoint_left.mpr ?_
  intro edge hstar hfixed
  exact ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mpr hfixed) hstar

/-- The complement subtype of `E_*` is the literal fixed-end subtype. -/
def definition73NonStarEdgeEquivFixedEdge (M : RawIncidence) :
    {edge : M.Edge // edge ∉ M.starEdges} ≃ Definition73FixedEdge M where
  toFun edge :=
    ⟨edge.1, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge.1).mp edge.2⟩
  invFun edge :=
    ⟨edge.1, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge.1).mpr edge.2⟩
  left_inv edge := by cases edge; rfl
  right_inv edge := by cases edge; rfl

/-- Every edge is represented exactly once as an integrated star edge or a
fixed parameter edge. -/
def definition73EdgeEquivStarSumFixed (M : RawIncidence) :
    M.Edge ≃ Definition73StarEdge M ⊕ Definition73FixedEdge M :=
  (Equiv.sumCompl (fun edge : M.Edge ↦ edge ∈ M.starEdges)).symm.trans
    (Equiv.sumCongr (Equiv.refl (Definition73StarEdge M))
      (definition73NonStarEdgeEquivFixedEdge M))

/-- Split all edge phases into the actual integrated and fixed carriers.  The
displayed direction reconstructs all edge variables from these two blocks. -/
def definition73StarFixedPhaseMeasurableEquiv (d : ℕ) (M : RawIncidence) :
    (Definition73StarPhaseConfiguration d M ×
        Definition73FixedPhaseConfiguration d M) ≃ᵐ
      Definition73AllEdgePhaseConfiguration d M :=
  (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Definition73StarEdge M ⊕ Definition73FixedEdge M ↦
        Boltzmann.PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : M.Edge ↦ Boltzmann.PhasePoint d)
      (definition73EdgeEquivStarSumFixed M).symm)

/-- The exact star/fixed phase decomposition has Jacobian one for product
Lebesgue volume. -/
theorem measurePreserving_definition73StarFixedPhaseMeasurableEquiv
    (d : ℕ) (M : RawIncidence) :
    MeasurePreserving (definition73StarFixedPhaseMeasurableEquiv d M)
      ((volume : Measure (Definition73StarPhaseConfiguration d M)).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (Definition73AllEdgePhaseConfiguration d M)) := by
  have hsplit :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Definition73StarEdge M ⊕ Definition73FixedEdge M ↦
        Boltzmann.PhasePoint d)
  have hreindex := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : M.Edge ↦ Boltzmann.PhasePoint d)
    (definition73EdgeEquivStarSumFixed M).symm
  exact hreindex.comp hsplit

/-- Fullness makes the literal star-edge finset equal to all edges. -/
theorem RawIncidence.IsFull.starEdges_eq_edgeFinset {M : RawIncidence}
    (hfull : M.IsFull) : M.starEdges = M.edgeFinset := by
  ext edge
  constructor
  · intro _
    exact M.mem_edgeFinset edge
  · intro _
    by_contra hstar
    have hfixed : edge ∈ M.fixedEndEdges :=
      (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp hstar
    have hnoFixed := (M.isFull_iff_no_fixedEnd).mp hfull edge
    exact hnoFixed ((M.mem_fixedEndEdges edge).mp hfixed)

/-- Literal `E_* = E` spelling used in Proposition 7.5. -/
theorem RawIncidence.IsFull.starEdges_eq_univ {M : RawIncidence}
    (hfull : M.IsFull) : M.starEdges = Finset.univ := by
  simpa [RawIncidence.edgeFinset] using hfull.starEdges_eq_edgeFinset

/-- For a full molecule, `E_*` and the complete edge carrier are genuinely
equivalent, not merely equinumerous. -/
def definition73FullStarEdgeEquiv {M : RawIncidence} (hfull : M.IsFull) :
    Definition73StarEdge M ≃ M.Edge where
  toFun edge := edge.1
  invFun edge := ⟨edge, by rw [hfull.starEdges_eq_edgeFinset]; simp⟩
  left_inv edge := by cases edge; rfl
  right_inv _ := rfl

/-- The cardinal consequence of the full carrier equivalence.  It is recorded
after, not in place of, the equivalence itself. -/
theorem fintypeCard_definition73StarEdge_of_full {M : RawIncidence}
    (hfull : M.IsFull) :
    Fintype.card (Definition73StarEdge M) = M.edgeCount := by
  rw [fintypeCard_definition73StarEdge, hfull.starEdges_eq_univ]
  exact M.card_edgeFinset

/-- Full-molecule star variables are measurably equivalent to all edge
variables through the actual carrier equivalence. -/
def definition73FullStarPhaseMeasurableEquiv {M : RawIncidence}
    (hfull : M.IsFull) (d : ℕ) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      Definition73AllEdgePhaseConfiguration d M :=
  MeasurableEquiv.piCongrLeft
    (fun _ : M.Edge ↦ Boltzmann.PhasePoint d)
    (definition73FullStarEdgeEquiv hfull)

/-- The full-molecule carrier replacement preserves the exact product phase
volume. -/
theorem measurePreserving_definition73FullStarPhaseMeasurableEquiv
    {M : RawIncidence} (hfull : M.IsFull) (d : ℕ) :
    MeasurePreserving (definition73FullStarPhaseMeasurableEquiv hfull d) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : M.Edge ↦ Boltzmann.PhasePoint d)
    (definition73FullStarEdgeEquiv hfull)

/-! ## Literal Euclidean phase coordinates -/

/-- One phase point is measurably equivalent to its two literal `Fin d -> R`
coordinate blocks. -/
def definition73PhaseCoordinatesMeasurableEquiv (d : ℕ) :
    Boltzmann.PhasePoint d ≃ᵐ Boltzmann.PhaseCoordinates d :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

@[simp]
theorem definition73PhaseCoordinatesMeasurableEquiv_apply (d : ℕ)
    (z : Boltzmann.PhasePoint d) :
    definition73PhaseCoordinatesMeasurableEquiv d z =
      Boltzmann.phaseCoordinates d z :=
  rfl

/-- The explicit one-edge coordinate equivalence introduces no Lebesgue
normalization. -/
theorem measurePreserving_definition73PhaseCoordinatesMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving (definition73PhaseCoordinatesMeasurableEquiv d) := by
  exact MeasurePreserving.prod
    (PiLp.volume_preserving_ofLp (Fin d))
    (PiLp.volume_preserving_ofLp (Fin d))

/-- Apply the literal Euclidean phase chart independently on every actual
star edge. -/
def definition73StarPhaseCoordinatesMeasurableEquiv (d : ℕ)
    (M : RawIncidence) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      (Definition73StarEdge M → Boltzmann.PhaseCoordinates d) :=
  MeasurableEquiv.piCongrRight fun _ ↦
    definition73PhaseCoordinatesMeasurableEquiv d

/-- The finite `E_*` Euclidean chart preserves product volume, including the
empty-carrier case. -/
theorem measurePreserving_definition73StarPhaseCoordinatesMeasurableEquiv
    (d : ℕ) (M : RawIncidence) :
    MeasurePreserving
      (definition73StarPhaseCoordinatesMeasurableEquiv d M) := by
  exact MeasureTheory.volume_preserving_pi fun _ : Definition73StarEdge M ↦
    measurePreserving_definition73PhaseCoordinatesMeasurableEquiv d

/-! ## The strict time domain (7.5) -/

/-- The strict associated domain (7.5).  Layer subtraction is in `R`, and the
second conjunct orders each child event strictly before its parent event. -/
def definition73AssociatedTimeDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    Set (Definition73AtomTimes M) :=
  {times |
    (∀ atom,
      (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
          (times atom : ℝ) ∧
        (times atom : ℝ) <
          ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child, M.Parent parent child → times child < times parent}

/-- Membership in (7.5) gives the two strict layer inequalities for every
actual atom. -/
theorem definition73AssociatedTimeDomain_layer_bounds
    {M : RawIncidence} {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73AtomTimes M}
    (htimes : times ∈ definition73AssociatedTimeDomain layers tau)
    (atom : M.Atom) :
    (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
        (times atom : ℝ) ∧
      (times atom : ℝ) <
        ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) :=
  htimes.1 atom

/-- Membership in (7.5) gives child time strictly below parent time. -/
theorem definition73AssociatedTimeDomain_child_lt_parent
    {M : RawIncidence} {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73AtomTimes M}
    (htimes : times ∈ definition73AssociatedTimeDomain layers tau)
    {parent child : M.Atom} (hparent : M.Parent parent child) :
    times child < times parent :=
  htimes.2 parent child hparent

/-- There are only finitely many strict coordinate inequalities in (7.5), so
the literal time domain is open in the finite product of `R_+`. -/
theorem isOpen_definition73AssociatedTimeDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    IsOpen (definition73AssociatedTimeDomain layers tau) := by
  unfold definition73AssociatedTimeDomain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun atom ↦ ?_).inter ?_
  · exact (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  · refine isOpen_iInter_of_finite fun parent ↦
      isOpen_iInter_of_finite fun child ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    exact isOpen_lt (continuous_apply child) (continuous_apply parent)

/-- Hence the exact strict domain used by `1_D` is Borel measurable. -/
theorem measurableSet_definition73AssociatedTimeDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    MeasurableSet (definition73AssociatedTimeDomain layers tau) :=
  (isOpen_definition73AssociatedTimeDomain layers tau).measurableSet

/-- Immediate parent inequalities propagate along the actual strict
descendant relation from Definition 3.5. -/
theorem definition73AssociatedTimeDomain_time_lt_of_precedes
    {M : RawIncidence} {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73AtomTimes M}
    (htimes : times ∈ definition73AssociatedTimeDomain layers tau)
    {lower upper : M.Atom} (hprecedes : M.Precedes lower upper) :
    times lower < times upper := by
  induction hprecedes using Relation.TransGen.trans_induction_on with
  | single hparent =>
      exact htimes.2 _ _ hparent
  | trans _ _ ih₁ ih₂ =>
      exact ih₂.trans ih₁

/-! ## Integer exponent and Proposition 7.5 prefactor algebra -/

/-- The literal integer exponent in (7.6).  In particular the edge/atom
difference is formed in `Z`, not by truncated natural subtraction. -/
def definition73AssociatedEpsilonExponent (d : ℕ)
    (M : RawIncidence) : ℤ :=
  -((d - 1 : ℕ) : ℤ) *
    ((M.starEdges.card : ℤ) - 2 * (M.atomNumber : ℤ))

/-- The corresponding literal scalar prefactor from (7.6). -/
def definition73AssociatedEpsilonFactor (d : ℕ) (M : RawIncidence)
    (epsilon : ℝ) : ℝ :=
  epsilon ^ definition73AssociatedEpsilonExponent d M

/-- The incidence theorem gives `|E| - 2|M| = |M|_p` in integers, with no
natural-number truncation. -/
theorem definition73_edge_sub_two_atoms_eq_particleLines
    (data : MoleculeData) (hwell : data.WellFormed) :
    (Fintype.card data.incidence.Edge : ℤ) -
        2 * (data.incidence.atomNumber : ℤ) =
      (data.incidence.particleLineNumber : ℤ) := by
  have hcount := data.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    hwell.linePathWellFormed hwell.atomsHaveTwoTopPorts
      hwell.atomsHaveTwoBottomPorts
  have hcountZ : (Fintype.card data.incidence.Edge : ℤ) =
      2 * (Fintype.card data.incidence.Atom : ℤ) +
        (Fintype.card data.incidence.Line : ℤ) := by
    exact_mod_cast hcount
  simp only [RawIncidence.atomNumber, RawIncidence.particleLineNumber,
    RawIncidence.atomFinset, RawIncidence.lineFinset, Finset.card_univ]
  omega

/-- For a full well-formed molecule, the exact `E_*` difference in (7.6) is
the number of particle lines. -/
theorem definition73_full_starEdges_sub_two_atoms_eq_particleLines
    (data : MoleculeData) (hwell : data.WellFormed)
    (hfull : data.IsFull) :
    (data.incidence.starEdges.card : ℤ) -
        2 * (data.incidence.atomNumber : ℤ) =
      (data.incidence.particleLineNumber : ℤ) := by
  rw [hfull.starEdges_eq_edgeFinset]
  simp only [RawIncidence.edgeFinset, Finset.card_univ]
  exact definition73_edge_sub_two_atoms_eq_particleLines data hwell

/-- Thus the Definition 7.3 exponent becomes the particle-line exponent in
the full case, exactly as in proof part 1 of Proposition 7.5. -/
theorem definition73AssociatedEpsilonExponent_eq_particleLines_of_full
    (d : ℕ) (data : MoleculeData) (hwell : data.WellFormed)
    (hfull : data.IsFull) :
    definition73AssociatedEpsilonExponent d data.incidence =
      -((d - 1 : ℕ) : ℤ) *
        (data.incidence.particleLineNumber : ℤ) := by
  unfold definition73AssociatedEpsilonExponent
  rw [definition73_full_starEdges_sub_two_atoms_eq_particleLines
    data hwell hfull]

/-- An explicit identification of the paper carrier `H` with actual root
lines supplies the required root-cardinality bridge. -/
theorem definition75_rootCarrier_card_eq_rootLineNumber
    (data : MoleculeData) {H : Type*} [Fintype H]
    (rootEquiv : H ≃ RootLine data.layers) :
    Fintype.card H = data.layers.rootLineNumber := by
  calc
    Fintype.card H = Fintype.card (RootLine data.layers) :=
      Fintype.card_congr rootEquiv
    _ = data.layers.rootLineNumber := fintypeCard_rootLine data.layers

/-- The right-hand carrier is likewise the actual non-root subtype, not a
bare number chosen to make the exponent work. -/
theorem definition75_nonrootCarrier_card_eq_nonrootLineNumber
    (data : MoleculeData) :
    Fintype.card (NonrootLine data.layers) =
      data.layers.nonrootLineNumber :=
  fintypeCard_nonrootLine data.layers

/-- Complete elementary epsilon cancellation in Proposition 7.5: after the
full-molecule identity and an explicit `H <-> r(M)` carrier equivalence, the
root factor cancels precisely the root-line part of `|M|_p`, leaving the
actual non-root carrier exponent. -/
theorem proposition75_full_epsilon_prefactor_algebra
    (d : ℕ) (data : MoleculeData) (hwell : data.WellFormed)
    (hfull : data.IsFull) {H : Type*} [Fintype H]
    (rootEquiv : H ≃ RootLine data.layers)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    epsilon ^
          (((d - 1 : ℕ) : ℤ) * (Fintype.card H : ℤ)) *
        definition73AssociatedEpsilonFactor d data.incidence epsilon =
      epsilon ^
        (-((d - 1 : ℕ) : ℤ) *
          (Fintype.card (NonrootLine data.layers) : ℤ)) := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full
    d data hwell hfull, ← zpow_add₀ hepsilon.ne']
  congr 1
  rw [definition75_rootCarrier_card_eq_rootLineNumber data rootEquiv,
    definition75_nonrootCarrier_card_eq_nonrootLineNumber data]
  have hpartition := data.layers.rootLineNumber_add_nonrootLineNumber
  rw [← hpartition]
  push_cast
  ring

/-! ## Bottom-end, line, root, and non-root product coordinates -/

/-- Phase coordinates indexed by the literal bottom ends from (7.8). -/
abbrev Definition73BottomEndPhaseConfiguration (d : ℕ)
    (M : RawIncidence) := M.BottomEnd → Boltzmann.PhasePoint d

/-- Phase coordinates indexed by all particle lines. -/
abbrev Definition73LinePhaseConfiguration (d : ℕ) (M : RawIncidence) :=
  M.Line → Boltzmann.PhasePoint d

/-- The source bijection between lines and bottom ends lifts to an exact
measurable coordinate equivalence. -/
def definition73BottomEndToLinePhaseMeasurableEquiv {M : RawIncidence}
    (hends : M.LineEndWellFormed) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      Definition73LinePhaseConfiguration d M :=
  MeasurableEquiv.piCongrLeft
    (fun _ : M.Line ↦ Boltzmann.PhasePoint d)
    hends.lineEquivBottomEnd.symm

/-- Bottom-end to line reindexing preserves the exact product phase volume. -/
theorem measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv
    {M : RawIncidence} (hends : M.LineEndWellFormed) (d : ℕ) :
    MeasurePreserving
      (definition73BottomEndToLinePhaseMeasurableEquiv hends d) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : M.Line ↦ Boltzmann.PhasePoint d)
    hends.lineEquivBottomEnd.symm

/-- Split all actual particle-line phases into root and non-root carriers. -/
def definition73LineRootNonrootPhaseMeasurableEquiv
    (data : MoleculeData) (d : ℕ) :
    Definition73LinePhaseConfiguration d data.incidence ≃ᵐ
      (MoleculeRootConfiguration d data ×
        MoleculeNonrootConfiguration d data) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : data.incidence.Line ↦ Boltzmann.PhasePoint d)
    data.layers.IsRootLine

/-- The root/non-root split is a genuine finite product-volume equivalence. -/
theorem measurePreserving_definition73LineRootNonrootPhaseMeasurableEquiv
    (data : MoleculeData) (d : ℕ) :
    MeasurePreserving
      (definition73LineRootNonrootPhaseMeasurableEquiv data d)
      (volume : Measure
        (Definition73LinePhaseConfiguration d data.incidence))
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) := by
  exact MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : data.incidence.Line ↦ Boltzmann.PhasePoint d)
    data.layers.IsRootLine

/-- Bottom-end variables therefore split, through actual source bijections,
into the root and non-root particle-line phase blocks. -/
def definition73BottomEndRootNonrootPhaseMeasurableEquiv
    (data : MoleculeData) (hends : data.incidence.LineEndWellFormed)
    (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d data.incidence ≃ᵐ
      (MoleculeRootConfiguration d data ×
        MoleculeNonrootConfiguration d data) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv hends d).trans
    (definition73LineRootNonrootPhaseMeasurableEquiv data d)

/-- The complete bottom-end/root/non-root bridge has Jacobian one. -/
theorem measurePreserving_definition73BottomEndRootNonrootPhaseMeasurableEquiv
    (data : MoleculeData) (hends : data.incidence.LineEndWellFormed)
    (d : ℕ) :
    MeasurePreserving
      (definition73BottomEndRootNonrootPhaseMeasurableEquiv data hends d)
      (volume : Measure
        (Definition73BottomEndPhaseConfiguration d data.incidence))
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) := by
  exact (measurePreserving_definition73LineRootNonrootPhaseMeasurableEquiv
    data d).comp
      (measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv
        hends d)

end

end Boltzmann.Molecule
