module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalORestBudget
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Retain the original Choice1 head through a genuine current free cut

The reader below keeps the SAME original two head atoms. A nonempty head
edge is read at one of its actual head ports, transported through the two
literal original-port decoders. An empty head edge uses the existing exact
original-empty equivalence. Signed head clocks use the literal atom decoder.
Their equality is proved on the original regular-contact source, including
every empty coordinate, rather than assumed as a recursive readback law.

The budget consumer takes a real final Three step of a complete tally.
Completeness proves that its final state is its singleton piece; the
existing fixed Three pullback then constructs the CURRENT co-singleton
geometry. The C/O producer from the preceding module pays that step with
an arbitrary measurable weight of the original head, full inherited clock
and velocity caps, and the exact free epsilon factor. The cut order is not
identified with the original atom schedule.

This is one necessary current-source recursion step. It does not transport
an entire shortened tally, produce a C-Two or co-pair 33A source law, or
claim a normalized budget for the whole normal continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualDeletedFreeCutEdges ActualNativeFreeSpine ActualNativeKeptFreeReadback
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_free_port_phase
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (port : (generalCutOutputData data wf S true).incidence.Port) :
    (freeReader data wf S d state).1
        ((generalCutOutputData data wf S true).incidence.portEdge port) =
      state.1 (data.incidence.portEdge
        (generalCutOutputPortEquiv data wf S true port).val) := by
  let realization := generalCutOutputRealization data wf S true
  have mapped := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at mapped
  have decoded := (congrArg (fun edge => (realization.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (realization.edgeEquiv.symm_apply_apply
      (realization.portEquiv.symm port).edge))
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (realization.edgeEquiv.symm
      ((generalCutOutputData data wf S true).incidence.portEdge port)).val = _
  rw [decoded]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic S d
    state.1 diagonal (generalCutOutputPortEquiv data wf S true port).val

private theorem actual_free_empty_phase
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (generalCutOutputData data wf S true).incidence.Edge //
      (generalCutOutputData data wf S true).incidence.edgeForm edge = .emptyEnd}) :
    (freeReader data wf S d state).1 edge.val =
      state.1 (freeCutEmptyOriginalEquiv data wf S edge).val := by
  let star : Definition73StarEdge (generalCutOutputData data wf S true).incidence :=
    ⟨edge.val, (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr edge.property))⟩
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (generalCutOutputStarSumEquiv data wf S (Sum.inl star)).val =
      state.1 (generalCutOutputOriginalStarSumEquiv data wf S (Sum.inl star)).val
  exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic S d state.1 _

private def retained_port
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf S true).incidence.Port :=
  (generalCutOutputPortEquiv data wf S true).symm
    ⟨(generalCutOutputPortEquiv data wf A true port).val,
      decide_eq_true (inside (of_decide_eq_true
        (generalCutOutputPortEquiv data wf A true port).property))⟩

private theorem retained_port_decode
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputPortEquiv data wf S true
      (retained_port data wf A S inside port)).val =
        (generalCutOutputPortEquiv data wf A true port).val :=
  congrArg Subtype.val ((generalCutOutputPortEquiv data wf S true).apply_symm_apply _)

private def retained_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (atom : (generalCutOutputData data wf A true).incidence.Atom) :
    (generalCutOutputData data wf S true).incidence.Atom :=
  (generalCutOutputAtomEquiv data wf S true).symm
    ⟨(generalCutOutputAtomEquiv data wf A true atom).val,
      decide_eq_true (inside (of_decide_eq_true
        (generalCutOutputAtomEquiv data wf A true atom).property))⟩

private theorem retained_atom_decode
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (atom : (generalCutOutputData data wf A true).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf S true
      (retained_atom data wf A S inside atom)).val =
        (generalCutOutputAtomEquiv data wf A true atom).val :=
  congrArg Subtype.val ((generalCutOutputAtomEquiv data wf S true).apply_symm_apply _)

private def incident_port
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge)
    (nonempty : (generalCutOutputData data wf A true).incidence.edgeForm edge ≠ .emptyEnd) :
    (generalCutOutputData data wf A true).incidence.Port :=
  Classical.choose (((generalCutOutputData data wf A true).incidence.edge_ne_emptyEnd_iff_exists_port
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed edge).mp nonempty)

private theorem incident_port_edge
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge)
    (nonempty : (generalCutOutputData data wf A true).incidence.edgeForm edge ≠ .emptyEnd) :
    (generalCutOutputData data wf A true).incidence.portEdge
      (incident_port data wf A edge nonempty) = edge :=
  Classical.choose_spec (((generalCutOutputData data wf A true).incidence.edge_ne_emptyEnd_iff_exists_port
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed edge).mp nonempty)

private def retained_edge
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (edge : (generalCutOutputData data wf A true).incidence.Edge) :
    (generalCutOutputData data wf S true).incidence.Edge :=
  if empty : (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd then
    ((freeCutEmptyOriginalEquiv data wf S).symm
      (freeCutEmptyOriginalEquiv data wf A ⟨edge, empty⟩)).val
  else
    (generalCutOutputData data wf S true).incidence.portEdge
      (retained_port data wf A S inside (incident_port data wf A edge empty))

private def retained_head_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf S true).incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf A true).incidence :=
  (fun edge => state.1 (retained_edge data wf A S inside edge),
    fun atom => state.2 (retained_atom data wf A S inside atom))

private theorem measurable_retained_head_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) (d : ℕ) :
    Measurable (retained_head_reader data wf A S inside d) := by
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr fun edge =>
      (measurable_pi_apply (retained_edge data wf A S inside edge)).comp measurable_fst
  · exact measurable_pi_iff.mpr fun atom =>
      (measurable_pi_apply (retained_atom data wf A S inside atom)).comp measurable_snd

private theorem retained_head_reader_of_regular
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) {d : ℕ}
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom : data.incidence.Atom,
      state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    retained_head_reader data wf A S inside d (freeReader data wf S d state) =
      freeReader data wf A d state := by
  have headDiagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed A d p epsilon state contact
  have currentDiagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed S d p epsilon state contact
  apply Prod.ext
  · funext edge
    by_cases empty : (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd
    · let headEmpty : {edge : (generalCutOutputData data wf A true).incidence.Edge //
          (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd} :=
        ⟨edge, empty⟩
      let currentEmpty := (freeCutEmptyOriginalEquiv data wf S).symm
        (freeCutEmptyOriginalEquiv data wf A headEmpty)
      change (freeReader data wf S d state).1 (retained_edge data wf A S inside edge) = _
      rw [retained_edge, dite_eq_left empty]
      have first := actual_free_empty_phase data wf S state currentEmpty
      have second := actual_free_empty_phase data wf A state headEmpty
      rw [(freeCutEmptyOriginalEquiv data wf S).apply_symm_apply] at first
      exact first.trans second.symm
    · let port := incident_port data wf A edge empty
      change (freeReader data wf S d state).1 (retained_edge data wf A S inside edge) = _
      rw [retained_edge, dite_eq_right empty]
      have first := actual_free_port_phase data wf S state currentDiagonal
        (retained_port data wf A S inside port)
      rw [retained_port_decode] at first
      have second := actual_free_port_phase data wf A state headDiagonal port
      have incident : (generalCutOutputData data wf A true).incidence.portEdge port = edge :=
        incident_port_edge data wf A edge empty
      rw [incident] at second
      exact first.trans second.symm
  · funext atom
    change (freeReader data wf S d state).2 (retained_atom data wf A S inside atom) =
      (freeReader data wf A d state).2 atom
    change state.2 (generalCutOutputAtomEquiv data wf S true
      (retained_atom data wf A S inside atom)).val =
        state.2 (generalCutOutputAtomEquiv data wf A true atom).val
    rw [retained_atom_decode]

/-- The SAME original two-atom head factors through every actual current
free output retaining its atoms. The produced measurable reader keeps all
head edges, empty spectators and signed clocks on the original true source.
No recursive source law or head-readback compatibility is an input. -/
theorem q1217_actual_choice_one_current_head_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (n n' : data.incidence.Atom) (S : Finset data.incidence.Atom)
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ S) (d : ℕ) :
    ∃ read : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S true).incidence →
        Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf {n, n'} true).incidence,
      Measurable read ∧ ∀ epsilon : ℝ,
        ∀ᵐ state : Definition73AllEdgeRealAssociatedVariables d data.incidence
          ∂actualSource data wf d epsilon,
          read (freeReader data wf S d state) = freeReader data wf {n, n'} d state := by
  refine ⟨retained_head_reader data wf {n, n'} S inside d,
    measurable_retained_head_reader data wf {n, n'} S inside d, ?_⟩
  intro epsilon
  filter_upwards [(canonicalSchedule wf).ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed (canonicalFamily wf) epsilon] with state contact
  exact retained_head_reader_of_regular data wf {n, n'} S inside
    (canonicalFamily wf) epsilon state contact

private theorem final_three_geometry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (S : Finset data.incidence.Atom)
    (site : data.incidence.Atom) (last : (S, {site}) ∈ T.steps.getLast?)
    (three : data.incidence.PieceIsThree S {site}) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  have remaining := T.toproposition1217Run.remaining_of_getLast last
  change data.incidence.proposition1217Remaining T.start T.steps = S \ {site} at remaining
  rw [T.complete] at remaining
  have member := List.mem_of_mem_getLast? last
  have subset : ({site} : Finset data.incidence.Atom) ⊆ S := T.piece_subset _ member
  have same : S = {site} := by
    apply Finset.Subset.antisymm
    · intro atom belongs
      by_contra outside
      have survives : atom ∈ S \ {site} := Finset.mem_sdiff.mpr ⟨belongs, outside⟩
      rw [← remaining] at survives
      exact Finset.notMem_empty atom survives
    · exact subset
  have raw : data.incidence.PieceIsThree {site} {site} := same ▸ three
  let fixed := generalCutOutputData data wf (Finset.univ.erase site) false
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false
  let atom := atoms.symm ⟨site, by simp⟩
  have decoded : (atoms atom).val = site := congrArg Subtype.val (atoms.apply_symm_apply _)
  have whole : (Finset.univ : Finset fixed.incidence.Atom) = {atom} := by
    ext other
    constructor
    · intro _member
      apply Finset.mem_singleton.mpr
      apply atoms.injective
      apply Subtype.ext
      have old : (atoms other).val = site := by
        simpa using (of_decide_eq_false (atoms other).property)
      exact old.trans decoded.symm
    · intro _member
      exact Finset.mem_univ other
  have pull := section14_fixed_three_pullback data wf regular {site} {site}
    (Finset.Subset.refl _)
  dsimp only at pull
  have compl : ({site} : Finset data.incidence.Atom)ᶜ = Finset.univ.erase site := by
    ext other
    simp
  rw [compl] at pull
  have native := pull atom (by rw [decoded]; simp) (by rw [decoded]; exact raw)
  have allSelected : (Finset.univ.filter (fun other : fixed.incidence.Atom =>
      (atoms other).val ∈ ({site} : Finset data.incidence.Atom))) = Finset.univ := by
    ext other
    have old : (atoms other).val = site := by
      simpa using (of_decide_eq_false (atoms other).property)
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, old, and_self]
  change fixed.incidence.PieceIsThree
    (Finset.univ.filter (fun other : fixed.incidence.Atom =>
      (atoms other).val ∈ ({site} : Finset data.incidence.Atom))) {atom} at native
  rw [allSelected, ← whole] at native
  exact native

/-- A real final Three of the SAME complete Choice1 tally produces the
current native geometry and pays one normal factor with arbitrary original
head weight. Full original/free clock-cap tests and exact normalization
remain in the bound. This covers this final Three, not Two/33A or a whole tail. -/
theorem q1217_actual_choice_one_final_three_current_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (last : (S, {site}) ∈ T.steps.getLast?)
    (tailMember : (S, {site}) ∈ T.steps.tail)
    (three : data.incidence.PieceIsThree S {site})
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L) :
    let free := generalCutOutputData data wf (Finset.univ.erase site) true
    let headData := generalCutOutputData data wf {n, n'} true
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ ∧
    ∃ read : Definition73AllEdgeRealAssociatedVariables d free.incidence →
        Definition73AllEdgeRealAssociatedVariables d headData.incidence,
      Measurable read ∧
      (∀ᵐ state : Definition73AllEdgeRealAssociatedVariables d data.incidence
        ∂actualSource data wf d epsilon,
        read (freeReader data wf (Finset.univ.erase site) d state) =
          freeReader data wf {n, n'} d state) ∧
      ∀ W : Definition73AllEdgeRealAssociatedVariables d headData.incidence → ℝ≥0∞,
        Measurable W →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ original, W (freeReader data wf {n, n'} d original) *
            q1217ActualClockCapUnit data d tau L original ∂actualSource data wf d epsilon) ≤
          (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
            collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
            (∫⁻ state, W (read state) * q1217ActualClockCapUnit free d tau L state
              ∂actualSource free (generalCutOutputData_wellFormed data wf
                (Finset.univ.erase site) true) d epsilon)) := by
  intro free headData
  have split : T.steps = (Finset.univ, {n, n'}) :: T.steps.tail := by
    cases recorded : T.steps with
    | nil => simp only [recorded, List.head?_nil, reduceCtorEq] at head
    | cons sa rest =>
        have same : sa = (Finset.univ, {n, n'}) := by
          simpa only [recorded, List.head?_cons, Option.some.injEq] using head
        simp only [List.tail_cons, same]
  have apart := q1217_run_pairwise_disjoint T.toproposition1217Run
  rw [split] at apart
  have disjoint : Disjoint ({n, n'} : Finset data.incidence.Atom) {site} :=
    (List.pairwise_cons.mp apart).1 _ tailMember
  have inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site := by
    intro atom member
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro same
    exact (Finset.disjoint_left.mp disjoint member) (by rw [same]; simp)
  have shape := final_three_geometry data wf regular T S site last three
  obtain ⟨read, measurableRead, readback⟩ :=
    q1217_actual_choice_one_current_head_reader data wf n n'
      (Finset.univ.erase site) inside d
  refine ⟨shape, read, measurableRead, readback epsilon, ?_⟩
  intro W measurableW
  have budget := q1217_actual_normal_singleton_retained_head_budget data wf site full shape
    dimension positive tau L nonnegative (W ∘ read) (measurableW.comp measurableRead)
  have same :
      (∫⁻ original, (W ∘ read) (freeReader data wf (Finset.univ.erase site) d original) *
        q1217ActualClockCapUnit data d tau L original ∂actualSource data wf d epsilon) =
      (∫⁻ original, W (freeReader data wf {n, n'} d original) *
        q1217ActualClockCapUnit data d tau L original ∂actualSource data wf d epsilon) := by
    apply lintegral_congr_ae
    filter_upwards [readback epsilon] with original reads
    simp only [Function.comp_apply, reads]
  rw [same] at budget
  exact budget

end

end Boltzmann.HardSphere
