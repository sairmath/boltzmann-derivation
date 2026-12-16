module

public import Boltzmann.Molecule.Definition73EdgeTimeCells
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.Definition73ODeletionTimeCells
public import Boltzmann.Molecule.LineTraversalAtomOrder
public import Boltzmann.Molecule.LineTraversalEndFibers
public import Boltzmann.Molecule.ODeletionRawIncidenceConstruction
public import Boltzmann.Molecule.ExactDefinition320TError

/-!
# Forward raw O insertion at an actual common edge contact

The input edges share an original incoming-convention time cell. This
produces their distinct-line and finite no-return qualifications; no creation
certificate, target regularity, or residual estimate is an input. The raw
construction keeps every old edge as its lower half, adds the two upper
halves, and adds one O atom with its four incidences. In particular particle
line identities, links, labels, lifespans and root sentinels are unchanged.

The new clock is the original contact clock. Upper endpoint strictness is
used for forward strict parent order, separately from the weaker cell
condition sufficient for finite no-return. This file does not identify
these factory hypotheses with the actual BODY/AL-prime event and does not
assert equation (5.85).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualContactOInsertion

open Classical Set
open scoped NNReal

noncomputable section

section Qualification

variable {M : RawIncidence} {layers : LayerData M} {tau : PositiveLayerWidth}
  {times : Definition73RealAtomTimes M} {edges : Fin 2 → M.Edge} {q : ℝ≥0}

/-- The finite no-return condition excludes a new parent cycle. Its
quantifiers include both cross-strand endpoint combinations. -/
def FiniteInsertable (edges : Fin 2 → M.Edge) : Prop :=
  ∀ lower upper : M.Atom,
    (∃ i, M.EdgeAtAtomOnSide lower .top (edges i)) →
    (∃ i, M.EdgeAtAtomOnSide upper .bottom (edges i)) →
    ¬ Relation.ReflTransGen M.Parent lower upper

/-- Existing cells have a strict lower boundary and a weak upper boundary.
Those original inequalities already exclude every forbidden return path. -/
theorem finiteInsertable_of_common_cells
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i)) :
    FiniteInsertable edges := by
  intro lower upper lowerIncident upperIncident path
  obtain ⟨first, lowerAt⟩ := lowerIncident
  obtain ⟨second, upperAt⟩ := upperIncident
  have ordered : times lower < times upper :=
    ((cells first).1 lower lowerAt).trans_le ((cells second).2 upper upperAt)
  change M.IsAncestor lower upper at path
  rcases (M.isAncestor_iff_eq_or_precedes lower upper).mp path with equal | precedes
  · exact (ne_of_lt ordered) (congrArg times equal).symm
  · exact (not_lt_of_gt ordered)
      (definition73RealAssociatedTimeDomain_time_lt_of_precedes domain precedes)

/-- An actual reduction also produces the same qualification on its local
clock, without requiring an absolute layer-window hypothesis. -/
theorem finiteInsertable_of_actual_common_cells
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : HardSphere.RawTrajectory d N} {width : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma width)
    (selected : Fin 2 → data.incidence.Edge) (query : ℝ≥0)
    (cells : ∀ i, query ∈ definition73EdgeTimeCell
      (fun atom => (reduction.events.eventTime atom : ℝ)) (selected i)) :
    FiniteInsertable selected := by
  intro lower upper lowerIncident upperIncident path
  obtain ⟨first, lowerAt⟩ := lowerIncident
  obtain ⟨second, upperAt⟩ := upperIncident
  have ordered : (reduction.events.eventTime lower : ℝ) <
      (reduction.events.eventTime upper : ℝ) :=
    ((cells first).1 lower lowerAt).trans_le ((cells second).2 upper upperAt)
  change data.incidence.IsAncestor lower upper at path
  rcases (data.incidence.isAncestor_iff_eq_or_precedes lower upper).mp path with equal | precedes
  · exact (ne_of_lt ordered) (congrArg (fun atom =>
      (reduction.events.eventTime atom : ℝ)) equal).symm
  · have reverse : (reduction.events.eventTime upper : ℝ) <
        (reduction.events.eventTime lower : ℝ) :=
      NNReal.coe_lt_coe.mpr (reduction.eventTime_lt_of_precedes precedes)
    exact (not_lt_of_gt ordered) reverse

/-- Distinct raw edges meeting at one query must lie on different lines.
The original path uniqueness supplies this creation qualification. -/
theorem lines_ne_of_distinct_common_cells
    (path : M.LinePathWellFormed)
    (order : ∀ parent child, M.Parent parent child → times child < times parent)
    (different : edges 0 ≠ edges 1)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i)) :
    M.lineOfEdge (edges 0) ≠ M.lineOfEdge (edges 1) := by
  intro sameLine
  obtain ⟨chosen, _property, unique⟩ :=
    path.existsUnique_edge_mem_definition73EdgeTimeCell times order
      (M.lineOfEdge (edges 0)) q
  have first := unique (edges 0) ⟨rfl, cells 0⟩
  have second := unique (edges 1) ⟨sameLine.symm, cells 1⟩
  exact different (first.trans second.symm)

end Qualification

variable (source : MoleculeData) (edges : Fin 2 → source.incidence.Edge)

/-- Original atoms and one fresh O identity. -/
abbrev AtomCarrier := source.incidence.Atom ⊕ Unit

/-- Every original edge survives as a lower half; two upper halves are new. -/
abbrev EdgeCarrier := source.incidence.Edge ⊕ Fin 2

/-- Old incidences and the four new bottom/top incidences of the O atom. -/
abbrev PortCarrier := source.incidence.Port ⊕ (Fin 2 × Bool)

private def names (kind : CarrierKind) (α : Type*) [Fintype α] :
    α ≃ Identity kind (Fintype.card α) :=
  (Fintype.equivFin α).trans Identity.equivFin.symm

def atomNames := names .atom (AtomCarrier source)
def edgeNames := names .edge (EdgeCarrier source)
def portNames := names .port (PortCarrier source)

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have allTwo : ∀ j : Fin 2, j = 0 ∨ j = 1 :=
    Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  exact allTwo i

/-- The original edge read at an old bottom port is its upper half. -/
def upperLift (edge : source.incidence.Edge) : EdgeCarrier source :=
  if edge = edges 0 then Sum.inr 0
  else if edge = edges 1 then Sum.inr 1 else Sum.inl edge

private theorem upperLift_eq_old_iff (edge old : source.incidence.Edge) :
    upperLift source edges edge = Sum.inl old ↔
      edge = old ∧ edge ≠ edges 0 ∧ edge ≠ edges 1 := by
  unfold upperLift
  by_cases first : edge = edges 0
  · rw [ite_eq_left first]
    constructor
    · intro equal; exact False.elim (Sum.inr_ne_inl equal)
    · rintro ⟨_, absent, _⟩; exact False.elim (absent first)
  · rw [ite_eq_right first]
    by_cases second : edge = edges 1
    · rw [ite_eq_left second]
      constructor
      · intro equal; exact False.elim (Sum.inr_ne_inl equal)
      · rintro ⟨_, _, absent⟩; exact False.elim (absent second)
    · rw [ite_eq_right second]
      constructor
      · intro equal; exact ⟨Sum.inl.inj equal, first, second⟩
      · rintro ⟨equal, _, _⟩; exact congrArg Sum.inl equal

private theorem upperLift_eq_new_iff (different : edges 0 ≠ edges 1)
    (edge : source.incidence.Edge) (i : Fin 2) :
    upperLift source edges edge = Sum.inr i ↔ edge = edges i := by
  unfold upperLift
  fin_cases i
  · by_cases first : edge = edges 0
    · rw [ite_eq_left first]
      exact ⟨fun _ => first, fun _ => rfl⟩
    · rw [ite_eq_right first]
      by_cases second : edge = edges 1
      · rw [ite_eq_left second]
        constructor
        · intro equal
          have unequal : (1 : Fin 2) ≠ 0 := by decide
          exact False.elim (unequal (Sum.inr.inj equal))
        · intro equal; exact False.elim (first equal)
      · rw [ite_eq_right second]
        exact ⟨fun equal => False.elim (Sum.inl_ne_inr equal),
          fun equal => False.elim (first equal)⟩
  · by_cases first : edge = edges 0
    · rw [ite_eq_left first]
      constructor
      · intro equal
        have unequal : (0 : Fin 2) ≠ 1 := by decide
        exact False.elim (unequal (Sum.inr.inj equal))
      · intro equal; exact False.elim (different (first.symm.trans equal))
    · rw [ite_eq_right first]
      by_cases second : edge = edges 1
      · rw [ite_eq_left second]
        exact ⟨fun _ => second, fun _ => rfl⟩
      · rw [ite_eq_right second]
        exact ⟨fun equal => False.elim (Sum.inl_ne_inr equal),
          fun equal => False.elim (second equal)⟩

private def atomKind : AtomCarrier source → AtomKind
  | Sum.inl atom => source.incidence.atomKind atom
  | Sum.inr _ => .O

private def edgeForm : EdgeCarrier source → EdgeForm
  | Sum.inl edge =>
      if edge = edges 0 ∨ edge = edges 1 then
        if ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top edge then
          .bond else .nonemptyEnd .free
      else source.incidence.edgeForm edge
  | Sum.inr i =>
      if ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) then
        .bond else .nonemptyEnd .free

private def portAtom : PortCarrier source → AtomCarrier source
  | Sum.inl port => Sum.inl (source.incidence.portAtom port)
  | Sum.inr _ => Sum.inr ()

private def portSide : PortCarrier source → Side
  | Sum.inl port => source.incidence.portSide port
  | Sum.inr (_, false) => .bottom
  | Sum.inr (_, true) => .top

private def portEdge : PortCarrier source → EdgeCarrier source
  | Sum.inl port =>
      match source.incidence.portSide port with
      | .bottom => upperLift source edges (source.incidence.portEdge port)
      | .top => Sum.inl (source.incidence.portEdge port)
  | Sum.inr (i, false) => Sum.inl (edges i)
  | Sum.inr (i, true) => Sum.inr i

private def lineOfEdge : EdgeCarrier source → source.incidence.Line
  | Sum.inl edge => source.incidence.lineOfEdge edge
  | Sum.inr i => source.incidence.lineOfEdge (edges i)

/-- The actual forward incidence, before proving its line-path certificate.
No supplied target or surgery certificate occurs in this definition. -/
def raw : RawIncidence where
  atomCount := Fintype.card (AtomCarrier source)
  edgeCount := Fintype.card (EdgeCarrier source)
  portCount := Fintype.card (PortCarrier source)
  lineCount := source.incidence.lineCount
  linkCount := source.incidence.linkCount
  atomKind atom := atomKind source ((atomNames source).symm atom)
  edgeForm edge := edgeForm source edges ((edgeNames source).symm edge)
  portAtom port := atomNames source (portAtom source ((portNames source).symm port))
  portSide port := portSide source ((portNames source).symm port)
  portEdge port := edgeNames source (portEdge source edges ((portNames source).symm port))
  lineOfEdge edge := lineOfEdge source edges ((edgeNames source).symm edge)

def oldAtom (atom : source.incidence.Atom) : (raw source edges).Atom :=
  atomNames source (Sum.inl atom)

def insertedAtom : (raw source edges).Atom := atomNames source (Sum.inr ())

def lowerEdge (edge : source.incidence.Edge) : (raw source edges).Edge :=
  edgeNames source (Sum.inl edge)

def upperEdge (i : Fin 2) : (raw source edges).Edge := edgeNames source (Sum.inr i)

@[simp] theorem insertedAtom_kind :
    (raw source edges).atomKind (insertedAtom source edges) = .O := by
  simp [raw, insertedAtom, atomKind]

@[simp] theorem oldAtom_kind (atom : source.incidence.Atom) :
    (raw source edges).atomKind (oldAtom source edges atom) = source.incidence.atomKind atom := by
  simp [raw, oldAtom, atomKind]

@[simp] theorem atomCount : (raw source edges).atomCount = source.incidence.atomCount + 1 := by
  simp [raw, AtomCarrier, Fintype.card_sum, Identity.card]

@[simp] theorem edgeCount : (raw source edges).edgeCount = source.incidence.edgeCount + 2 := by
  simp [raw, EdgeCarrier, Fintype.card_sum, Identity.card]

@[simp] theorem portCount : (raw source edges).portCount = source.incidence.portCount + 4 := by
  simp [raw, PortCarrier, Fintype.card_sum, Fintype.card_prod, Identity.card]

@[simp] theorem lowerEdge_owner (edge : source.incidence.Edge) :
    (raw source edges).lineOfEdge (lowerEdge source edges edge) =
      source.incidence.lineOfEdge edge := by
  simp [raw, lowerEdge, lineOfEdge]

@[simp] theorem upperEdge_owner (i : Fin 2) :
    (raw source edges).lineOfEdge (upperEdge source edges i) =
      source.incidence.lineOfEdge (edges i) := by
  simp [raw, upperEdge, lineOfEdge]

/-- The actual inverse edge reader collapses exactly the new upper half
onto its original selected edge. It preserves all other old edge identities. -/
def collapseEdge : (raw source edges).Edge → source.incidence.Edge := fun edge =>
  match (edgeNames source).symm edge with
  | Sum.inl old => old
  | Sum.inr i => edges i

@[simp] theorem collapseEdge_lower (edge : source.incidence.Edge) :
    collapseEdge source edges (lowerEdge source edges edge) = edge := by
  simp [collapseEdge, lowerEdge]

@[simp] theorem collapseEdge_upper (i : Fin 2) :
    collapseEdge source edges (upperEdge source edges i) = edges i := by
  simp [collapseEdge, upperEdge]

theorem collapseEdge_surjective : Function.Surjective (collapseEdge source edges) := by
  intro edge
  exact ⟨lowerEdge source edges edge, collapseEdge_lower source edges edge⟩

/-- The original particle line of every expanded edge is read literally,
including both halves of either selected strand. -/
theorem collapseEdge_owner (edge : (raw source edges).Edge) :
    source.incidence.lineOfEdge (collapseEdge source edges edge) =
      (raw source edges).lineOfEdge edge := by
  obtain ⟨edge, rfl⟩ := (edgeNames source).surjective edge
  cases edge <;> simp [collapseEdge, raw, lineOfEdge]

/-- Every original port is retained, with its original atom and side. -/
def oldPort (port : source.incidence.Port) : (raw source edges).Port :=
  portNames source (Sum.inl port)

@[simp] theorem oldPort_atom (port : source.incidence.Port) :
    (raw source edges).portAtom (oldPort source edges port) =
      oldAtom source edges (source.incidence.portAtom port) := by
  simp [raw, oldPort, oldAtom, portAtom]

@[simp] theorem oldPort_side (port : source.incidence.Port) :
    (raw source edges).portSide (oldPort source edges port) =
      source.incidence.portSide port := by
  simp [raw, oldPort, portSide]

private theorem collapseCarrier_upperLift (edge : source.incidence.Edge) :
    collapseEdge source edges (edgeNames source (upperLift source edges edge)) = edge := by
  simp only [collapseEdge, Equiv.symm_apply_apply]
  unfold upperLift
  by_cases first : edge = edges 0
  · rw [ite_eq_left first]; exact first.symm
  · rw [ite_eq_right first]
    by_cases second : edge = edges 1
    · rw [ite_eq_left second]; exact second.symm
    · rw [ite_eq_right second]

/-- Remote old ports of a selected strand point to its correct half; after
collapse they read precisely the same original edge as before insertion. -/
theorem oldPort_edge_readback (port : source.incidence.Port) :
    collapseEdge source edges ((raw source edges).portEdge (oldPort source edges port)) =
      source.incidence.portEdge port := by
  cases side : source.incidence.portSide port with
  | bottom =>
      simpa only [raw, oldPort, Equiv.symm_apply_apply, portEdge, side, collapseEdge] using
        collapseCarrier_upperLift source edges (source.incidence.portEdge port)
  | top => simp [raw, oldPort, portEdge, side, collapseEdge]

/-- No original port belongs to the newly inserted O atom. -/
theorem oldPort_retained (port : source.incidence.Port) :
    (raw source edges).portAtom (oldPort source edges port) ≠ insertedAtom source edges := by
  rw [oldPort_atom]
  intro equal
  exact Sum.inl_ne_inr ((atomNames source).injective equal)

private theorem incidence_iff (atom : AtomCarrier source) (side : Side)
    (edge : EdgeCarrier source) :
    (raw source edges).EdgeAtAtomOnSide (atomNames source atom) side (edgeNames source edge) ↔
      ∃ port : PortCarrier source,
        portAtom source port = atom ∧ portSide source port = side ∧
          portEdge source edges port = edge := by
  rw [(raw source edges).edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    refine ⟨(portNames source).symm port, ?_, onSide, ?_⟩
    · exact (atomNames source).injective atAtom
    · exact (edgeNames source).injective atEdge
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    refine ⟨portNames source port, ?_, ?_, ?_⟩
    · simpa only [raw, Equiv.symm_apply_apply] using congrArg (atomNames source) atAtom
    · simpa only [raw, Equiv.symm_apply_apply] using onSide
    · simpa only [raw, Equiv.symm_apply_apply] using congrArg (edgeNames source) atEdge

private theorem old_top_incidence (atom : source.incidence.Atom)
    (edge : EdgeCarrier source) :
    (raw source edges).EdgeAtAtomOnSide (oldAtom source edges atom) .top
        (edgeNames source edge) ↔
      ∃ old, edge = Sum.inl old ∧ source.incidence.EdgeAtAtomOnSide atom .top old := by
  rw [oldAtom, incidence_iff]
  constructor
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    cases port with
    | inl port =>
        have atomEq := Sum.inl.inj atAtom
        change source.incidence.portSide port = .top at onSide
        change (match source.incidence.portSide port with
          | .bottom => upperLift source edges (source.incidence.portEdge port)
          | .top => Sum.inl (source.incidence.portEdge port)) = edge at atEdge
        rw [onSide] at atEdge
        refine ⟨source.incidence.portEdge port, atEdge.symm, ?_⟩
        exact (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port, atomEq, onSide, rfl⟩
    | inr port =>
        change Sum.inr () = Sum.inl atom at atAtom
        exact False.elim (Sum.inr_ne_inl atAtom)
  · rintro ⟨old, rfl, incident⟩
    obtain ⟨port, atAtom, onSide, atEdge⟩ :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    refine ⟨Sum.inl port, ?_, onSide, ?_⟩
    · exact congrArg Sum.inl atAtom
    · simp only [portEdge, onSide, atEdge]

private theorem old_bottom_incidence (atom : source.incidence.Atom)
    (edge : EdgeCarrier source) :
    (raw source edges).EdgeAtAtomOnSide (oldAtom source edges atom) .bottom
        (edgeNames source edge) ↔
      ∃ old, edge = upperLift source edges old ∧
        source.incidence.EdgeAtAtomOnSide atom .bottom old := by
  rw [oldAtom, incidence_iff]
  constructor
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    cases port with
    | inl port =>
        have atomEq := Sum.inl.inj atAtom
        change source.incidence.portSide port = .bottom at onSide
        change (match source.incidence.portSide port with
          | .bottom => upperLift source edges (source.incidence.portEdge port)
          | .top => Sum.inl (source.incidence.portEdge port)) = edge at atEdge
        rw [onSide] at atEdge
        refine ⟨source.incidence.portEdge port, atEdge.symm, ?_⟩
        exact (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port, atomEq, onSide, rfl⟩
    | inr port =>
        change Sum.inr () = Sum.inl atom at atAtom
        exact False.elim (Sum.inr_ne_inl atAtom)
  · rintro ⟨old, rfl, incident⟩
    obtain ⟨port, atAtom, onSide, atEdge⟩ :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    refine ⟨Sum.inl port, ?_, onSide, ?_⟩
    · exact congrArg Sum.inl atAtom
    · simp only [portEdge, onSide, atEdge]

private theorem inserted_bottom_incidence (edge : EdgeCarrier source) :
    (raw source edges).EdgeAtAtomOnSide (insertedAtom source edges) .bottom
        (edgeNames source edge) ↔ ∃ i, edge = Sum.inl (edges i) := by
  rw [insertedAtom, incidence_iff]
  constructor
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    cases port with
    | inl port =>
        change Sum.inl (source.incidence.portAtom port) = Sum.inr () at atAtom
        exact False.elim (Sum.inl_ne_inr atAtom)
    | inr port =>
        obtain ⟨i, side⟩ := port
        cases side with
        | false => exact ⟨i, atEdge.symm⟩
        | true => cases onSide
  · rintro ⟨i, rfl⟩
    exact ⟨Sum.inr (i, false), rfl, rfl, rfl⟩

private theorem inserted_top_incidence (edge : EdgeCarrier source) :
    (raw source edges).EdgeAtAtomOnSide (insertedAtom source edges) .top
        (edgeNames source edge) ↔ ∃ i, edge = Sum.inr i := by
  rw [insertedAtom, incidence_iff]
  constructor
  · rintro ⟨port, atAtom, onSide, atEdge⟩
    cases port with
    | inl port =>
        change Sum.inl (source.incidence.portAtom port) = Sum.inr () at atAtom
        exact False.elim (Sum.inl_ne_inr atAtom)
    | inr port =>
        obtain ⟨i, side⟩ := port
        cases side with
        | false => cases onSide
        | true => exact ⟨i, atEdge.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Sum.inr (i, true), rfl, rfl, rfl⟩

@[simp] theorem lowerEdge_ne_upperEdge (edge : source.incidence.Edge) (i : Fin 2) :
    lowerEdge source edges edge ≠ upperEdge source edges i := by
  intro equal
  exact Sum.inl_ne_inr ((edgeNames source).injective equal)

@[simp] theorem lowerEdge_eq_lowerEdge_iff (first second : source.incidence.Edge) :
    lowerEdge source edges first = lowerEdge source edges second ↔ first = second := by
  constructor
  · intro equal
    exact Sum.inl.inj ((edgeNames source).injective equal)
  · exact congrArg (lowerEdge source edges)

@[simp] theorem upperEdge_eq_upperEdge_iff (first second : Fin 2) :
    upperEdge source edges first = upperEdge source edges second ↔ first = second := by
  constructor
  · intro equal
    exact Sum.inr.inj ((edgeNames source).injective equal)
  · exact congrArg (upperEdge source edges)

private theorem inserted_serial (i : Fin 2) :
    (raw source edges).SerialAt (insertedAtom source edges)
      (lowerEdge source edges (edges i)) (upperEdge source edges i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (inserted_bottom_incidence source edges (Sum.inl (edges i))).mpr ⟨i, rfl⟩
  · exact (inserted_top_incidence source edges (Sum.inr i)).mpr ⟨i, rfl⟩
  · simp only [lowerEdge_owner, upperEdge_owner]

/-- The new atom's actual four-edge surgery site. Distinct-line input here
is subsequently produced from the original common cells, not supplied as
an arbitrary target certificate. -/
def site (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) : ODeletionSite (raw source edges) where
  atom := insertedAtom source edges
  isO := insertedAtom_kind source edges
  first := ⟨lowerEdge source edges (edges 0), upperEdge source edges 0,
    inserted_serial source edges 0⟩
  second := ⟨lowerEdge source edges (edges 1), upperEdge source edges 1,
    inserted_serial source edges 1⟩
  bottom_edges edge := by
    let named := (edgeNames source).symm edge
    have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
    rw [← namedEdge, inserted_bottom_incidence]
    constructor
    · rintro ⟨i, equal⟩
      fin_cases i
      · exact Or.inl (congrArg (edgeNames source) equal)
      · exact Or.inr (congrArg (edgeNames source) equal)
    · rintro (equal | equal)
      · exact ⟨0, (edgeNames source).injective equal⟩
      · exact ⟨1, (edgeNames source).injective equal⟩
  top_edges edge := by
    let named := (edgeNames source).symm edge
    have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
    rw [← namedEdge, inserted_top_incidence]
    constructor
    · rintro ⟨i, equal⟩
      fin_cases i
      · exact Or.inl (congrArg (edgeNames source) equal)
      · exact Or.inr (congrArg (edgeNames source) equal)
    · rintro (equal | equal)
      · exact ⟨0, (edgeNames source).injective equal⟩
      · exact ⟨1, (edgeNames source).injective equal⟩
  four_edges := by
    have different : edges 0 ≠ edges 1 := fun equal =>
      differentLines (congrArg source.incidence.lineOfEdge equal)
    simp [different, Ne.symm (lowerEdge_ne_upperEdge source edges (edges 1) 0)]
  distinct_lines := by
    intro equal
    exact differentLines ((lowerEdge_owner source edges (edges 0)).symm.trans
      (equal.trans (lowerEdge_owner source edges (edges 1))))

/-- The actual common-cell input produces the site's two-strand
qualification from source path uniqueness. -/
def siteOfCommonCells (path : source.incidence.LinePathWellFormed)
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (order : ∀ parent child, source.incidence.Parent parent child → times child < times parent)
    (different : edges 0 ≠ edges 1)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i)) :
    ODeletionSite (raw source edges) :=
  site source edges (lines_ne_of_distinct_common_cells path order different cells)

private theorem selected_lower_form (i : Fin 2) :
    (raw source edges).edgeForm (lowerEdge source edges (edges i)) =
      if ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i) then
        .bond else .nonemptyEnd .free := by
  fin_cases i <;> simp [raw, lowerEdge, edgeForm]

private theorem selected_upper_form (i : Fin 2) :
    (raw source edges).edgeForm (upperEdge source edges i) =
      if ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) then
        .bond else .nonemptyEnd .free := by
  simp [raw, upperEdge, edgeForm]

/-- Both actual new strands have one of the four printed splice patterns. -/
theorem site_spliceAdmissible
    (differentLines : source.incidence.lineOfEdge (edges 0) ≠
      source.incidence.lineOfEdge (edges 1)) :
    (site source edges differentLines).SpliceAdmissible := by
  have strand (i : Fin 2) : ∃ result, OSpliceEdgeForms
      ((raw source edges).edgeForm (lowerEdge source edges (edges i)))
      ((raw source edges).edgeForm (upperEdge source edges i)) result := by
    rw [selected_lower_form, selected_upper_form]
    by_cases lower : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i)
    · by_cases upper : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i)
      · exact ⟨.bond, by simpa only [ite_eq_left lower, ite_eq_left upper] using OSpliceEdgeForms.bondBond⟩
      · exact ⟨.nonemptyEnd .free,
          by simpa only [ite_eq_left lower, ite_eq_right upper] using OSpliceEdgeForms.bondFree⟩
    · by_cases upper : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i)
      · exact ⟨.nonemptyEnd .free,
          by simpa only [ite_eq_right lower, ite_eq_left upper] using OSpliceEdgeForms.freeBond⟩
      · exact ⟨.emptyEnd, by simpa only [ite_eq_right lower, ite_eq_right upper] using OSpliceEdgeForms.freeFree⟩
  exact ⟨strand 0, strand 1⟩

/-- Every retained-to-retained parent step is an original parent step. -/
theorem parent_old_old {parent child : source.incidence.Atom}
    (step : (raw source edges).Parent
      (oldAtom source edges parent) (oldAtom source edges child)) :
    source.incidence.Parent parent child := by
  obtain ⟨edge, bond, bottom, top⟩ := step
  let named := (edgeNames source).symm edge
  have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
  rw [← namedEdge] at bottom top bond
  obtain ⟨first, firstEq, firstAt⟩ := (old_bottom_incidence source edges parent named).mp bottom
  obtain ⟨second, secondEq, secondAt⟩ := (old_top_incidence source edges child named).mp top
  have lifts : upperLift source edges first = Sum.inl second := firstEq.symm.trans secondEq
  obtain ⟨same, notFirst, notSecond⟩ := (upperLift_eq_old_iff source edges first second).mp lifts
  subst first
  have originalBond : source.incidence.edgeForm second = .bond := by
    simpa only [raw, secondEq, Equiv.symm_apply_apply, edgeForm,
      notFirst, notSecond, or_self, ite_false] using bond
  exact ⟨second, originalBond, firstAt, secondAt⟩

/-- A parent above the new O is an upper endpoint of a selected original edge. -/
theorem parent_old_inserted (different : edges 0 ≠ edges 1)
    {parent : source.incidence.Atom}
    (step : (raw source edges).Parent
      (oldAtom source edges parent) (insertedAtom source edges)) :
    ∃ i, source.incidence.EdgeAtAtomOnSide parent .bottom (edges i) := by
  obtain ⟨edge, _bond, bottom, top⟩ := step
  let named := (edgeNames source).symm edge
  have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
  rw [← namedEdge] at bottom top
  obtain ⟨old, oldEq, oldAt⟩ := (old_bottom_incidence source edges parent named).mp bottom
  obtain ⟨i, newEq⟩ := (inserted_top_incidence source edges named).mp top
  have equal : old = edges i := (upperLift_eq_new_iff source edges different old i).mp
    (oldEq.symm.trans newEq)
  exact ⟨i, equal ▸ oldAt⟩

/-- A child below the new O is a lower endpoint of a selected original edge. -/
theorem parent_inserted_old {child : source.incidence.Atom}
    (step : (raw source edges).Parent
      (insertedAtom source edges) (oldAtom source edges child)) :
    ∃ i, source.incidence.EdgeAtAtomOnSide child .top (edges i) := by
  obtain ⟨edge, _bond, bottom, top⟩ := step
  let named := (edgeNames source).symm edge
  have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
  rw [← namedEdge] at bottom top
  obtain ⟨i, newEq⟩ := (inserted_bottom_incidence source edges named).mp bottom
  obtain ⟨old, oldEq, oldAt⟩ := (old_top_incidence source edges child named).mp top
  have equal : old = edges i := Sum.inl.inj (oldEq.symm.trans newEq)
  exact ⟨i, equal ▸ oldAt⟩

theorem not_parent_inserted_inserted :
    ¬ (raw source edges).Parent (insertedAtom source edges) (insertedAtom source edges) := by
  rintro ⟨edge, _bond, bottom, top⟩
  let named := (edgeNames source).symm edge
  have namedEdge : edgeNames source named = edge := (edgeNames source).apply_symm_apply edge
  rw [← namedEdge] at bottom top
  obtain ⟨i, lowerEq⟩ := (inserted_bottom_incidence source edges named).mp bottom
  obtain ⟨j, upperEq⟩ := (inserted_top_incidence source edges named).mp top
  exact Sum.inl_ne_inr (lowerEq.symm.trans upperEq)

/-- Literal old clocks and the original new-contact clock. -/
def extendedTimes (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0) :
    Definition73RealAtomTimes (raw source edges) := fun atom =>
  match (atomNames source).symm atom with
  | Sum.inl old => times old
  | Sum.inr _ => (q : ℝ)

@[simp] theorem extendedTimes_old (times : Definition73RealAtomTimes source.incidence)
    (q : ℝ≥0) (atom : source.incidence.Atom) :
    extendedTimes source edges times q (oldAtom source edges atom) = times atom := by
  simp [extendedTimes, oldAtom]

@[simp] theorem extendedTimes_inserted (times : Definition73RealAtomTimes source.incidence)
    (q : ℝ≥0) :
    extendedTimes source edges times q (insertedAtom source edges) = (q : ℝ) := by
  simp [extendedTimes, insertedAtom]

/-- Original full edge phases, copied onto both halves of a selected edge.
This is a concrete state extension, not a target regularity assumption. -/
def extendedPhases {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d) :
    (raw source edges).Edge → Boltzmann.PhasePoint d :=
  phases ∘ collapseEdge source edges

@[simp] theorem extendedPhases_lower {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d) (edge : source.incidence.Edge) :
    extendedPhases source edges phases (lowerEdge source edges edge) = phases edge := by
  simp [extendedPhases]

@[simp] theorem extendedPhases_upper {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d) (i : Fin 2) :
    extendedPhases source edges phases (upperEdge source edges i) = phases (edges i) := by
  simp [extendedPhases]

/-- Every retained old atom reads exactly its original phase at every old
port. Thus insertion does not change any original local contact equation. -/
theorem extendedPhases_oldPort {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d) (port : source.incidence.Port) :
    extendedPhases source edges phases ((raw source edges).portEdge (oldPort source edges port)) =
      phases (source.incidence.portEdge port) := by
  rw [extendedPhases, Function.comp_apply, oldPort_edge_readback]

/-- The strict upper cell condition is used only here, for the new parent
steps. Existing common cells alone suffice for the finite no-return theorem. -/
theorem extendedTimes_strict_parent
    (different : edges 0 ≠ edges 1)
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (order : ∀ parent child, source.incidence.Parent parent child → times child < times parent)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
    (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < times atom) :
    ∀ parent child, (raw source edges).Parent parent child →
      extendedTimes source edges times q child < extendedTimes source edges times q parent := by
  intro parent child step
  obtain ⟨parent, rfl⟩ := (atomNames source).surjective parent
  obtain ⟨child, rfl⟩ := (atomNames source).surjective child
  simp only [extendedTimes, Equiv.symm_apply_apply]
  cases parent with
  | inl parent =>
      cases child with
      | inl child => exact order parent child (parent_old_old source edges step)
      | inr child =>
          cases child
          obtain ⟨i, incident⟩ := parent_old_inserted source edges different step
          exact upperStrict i parent incident
  | inr parent =>
      cases parent
      cases child with
      | inl child =>
          obtain ⟨i, incident⟩ := parent_inserted_old source edges step
          exact (cells i).1 child incident
      | inr child =>
          cases child
          exact False.elim (not_parent_inserted_inserted source edges step)

/-- Endpoint avoidance upgrades precisely the weak upper inequalities of
the original cell; unrelated atom clocks are not hypotheses here. -/
theorem upperStrict_of_cells_of_ne
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
    (separated : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) ≠ times atom) :
    ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < times atom := by
  intro i atom incident
  exact lt_of_le_of_ne ((cells i).2 atom incident) (separated i atom incident)

/-- Injectivity uses the stronger all-old-clock separation only when it is
actually needed for a subsequent actual reduction decoder. -/
theorem extendedTimes_injective
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (injective : Function.Injective times)
    (separated : ∀ atom, (q : ℝ) ≠ times atom) :
    Function.Injective (extendedTimes source edges times q) := by
  intro first second equal
  obtain ⟨first, rfl⟩ := (atomNames source).surjective first
  obtain ⟨second, rfl⟩ := (atomNames source).surjective second
  simp only [extendedTimes, Equiv.symm_apply_apply] at equal
  apply congrArg (atomNames source)
  cases first with
  | inl first =>
      cases second with
      | inl second => exact congrArg Sum.inl (injective equal)
      | inr second =>
          cases second
          exact False.elim (separated first equal.symm)
  | inr first =>
      cases first
      cases second with
      | inl second => exact False.elim (separated second equal)
      | inr second => cases second; rfl

/-- The actual forward strict clocks rule out cycles of the constructed raw
incidence. Target acyclicity is a conclusion, not a constructor premise. -/
theorem parentAcyclic_of_common_strict_cells
    (different : edges 0 ≠ edges 1)
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (order : ∀ parent child, source.incidence.Parent parent child → times child < times parent)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
    (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < times atom) :
    (raw source edges).ParentAcyclic := by
  have ordered := extendedTimes_strict_parent source edges different times q order cells upperStrict
  have pathOrder : ∀ {parent child : (raw source edges).Atom},
      Relation.TransGen (raw source edges).Parent parent child →
        extendedTimes source edges times q child < extendedTimes source edges times q parent := by
    intro parent child path
    induction path using Relation.TransGen.trans_induction_on with
    | single step => exact ordered _ _ step
    | trans _ _ first second => exact second.trans first
  intro atom cycle
  exact (lt_irrefl (extendedTimes source edges times q atom)) (pathOrder cycle)

private theorem noLink (linkFree : source.incidence.linkCount = 0)
    (link : (raw source edges).Link) : False := by
  have bound := link.val.isLt
  change link.val.val < source.incidence.linkCount at bound
  omega

/-- The actual full-Q branch has no initial links. The nominal zero link
carrier is eliminated, while all original lifespans are copied literally. -/
def data (linkFree : source.incidence.linkCount = 0) : MoleculeData where
  incidence := raw source edges
  layers := {
    bounds := source.layers.bounds
    atomLayer := fun atom => match (atomNames source).symm atom with
      | Sum.inl old => source.layers.atomLayer old
      | Sum.inr _ => source.layers.bounds.top
    startLayer := source.layers.startLayer
    finishLayer := source.layers.finishLayer }
  links := { linkEnds := fun link => (noLink source edges linkFree link).elim }

@[simp] theorem rootLine_iff (linkFree : source.incidence.linkCount = 0)
    (line : source.incidence.Line) :
    (data source edges linkFree).layers.IsRootLine line ↔ source.layers.IsRootLine line := Iff.rfl

/-- Copy the original physical labels on the literally unchanged line
carrier; this does not require a target well-formedness certificate. -/
def labeling (labels : LineLabeling source.incidence ℕ) :
    LineLabeling (raw source edges) ℕ where
  toEmbedding := labels.toEmbedding

@[simp] theorem labeling_apply (labels : LineLabeling source.incidence ℕ)
    (line : source.incidence.Line) : labeling source edges labels line = labels line := rfl

@[simp] theorem rootLabelSet (linkFree : source.incidence.linkCount = 0)
    (labels : LineLabeling source.incidence ℕ) :
    (labeling source edges labels).rootLabelSet (data source edges linkFree).layers =
      labels.rootLabelSet source.layers := rfl

/-- Forward membership in the entire original strict domain. Both original
layer bounds and every retained clock are used unchanged. -/
theorem extendedTimes_mem_wholeD
    (linkFree : source.incidence.linkCount = 0)
    (different : edges 0 ≠ edges 1)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (domain : times ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
    (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < times atom)
    (newWindow : (((source.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < ((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ)) :
    extendedTimes source edges times q ∈
      definition73RealAssociatedTimeDomain (data source edges linkFree).layers tau := by
  constructor
  · intro atom
    obtain ⟨atom, rfl⟩ := (atomNames source).surjective atom
    cases atom with
    | inl atom => simpa only [data, extendedTimes, Equiv.symm_apply_apply] using domain.1 atom
    | inr atom => simpa only [data, extendedTimes, Equiv.symm_apply_apply] using newWindow
  · exact extendedTimes_strict_parent source edges different times q domain.2 cells upperStrict


private theorem edges_injective (different : edges 0 ≠ edges 1) :
    Function.Injective edges := by
  intro first second equal
  fin_cases first <;> fin_cases second
  · rfl
  · exact False.elim (different equal)
  · exact False.elim (different equal.symm)
  · rfl

private theorem oldPort_injective : Function.Injective (oldPort source edges) := by
  intro first second equal
  exact Sum.inl.inj ((portNames source).injective equal)

private def newPort (i : Fin 2) (side : Bool) : (raw source edges).Port :=
  portNames source (Sum.inr (i, side))

private def namedAtom (atom : AtomCarrier source) : (raw source edges).Atom :=
  atomNames source atom

private def namedEdge (edge : EdgeCarrier source) : (raw source edges).Edge :=
  edgeNames source edge

private def namedPort (port : PortCarrier source) : (raw source edges).Port :=
  portNames source port

private theorem named_port_old_image (port : PortCarrier source)
    (fiber : Finset source.incidence.Port) :
    namedPort source edges port ∈ fiber.image (oldPort source edges) ↔
      ∃ old ∈ fiber, Sum.inl old = port := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨old, member, equal⟩
    exact ⟨old, member, (portNames source).injective equal⟩
  · rintro ⟨old, member, equal⟩
    exact ⟨old, member, congrArg (portNames source) equal⟩

private theorem named_port_new_image (port : PortCarrier source) (bit : Bool) :
    namedPort source edges port ∈ (Finset.univ : Finset (Fin 2)).image
        (fun i => newPort source edges i bit) ↔
      ∃ i : Fin 2, Sum.inr (i, bit) = port := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, equal⟩
    exact ⟨i, (portNames source).injective equal⟩
  · rintro ⟨i, equal⟩
    exact ⟨i, Finset.mem_univ i, congrArg (portNames source) equal⟩

private theorem named_port_singleton (port : PortCarrier source) (i : Fin 2) (bit : Bool) :
    namedPort source edges port ∈ ({newPort source edges i bit} : Finset (raw source edges).Port) ↔
      port = Sum.inr (i, bit) := by
  rw [Finset.mem_singleton]
  constructor
  · intro equal
    change portNames source port = portNames source (Sum.inr (i, bit)) at equal
    exact (portNames source).injective equal
  · intro equal
    change portNames source port = portNames source (Sum.inr (i, bit))
    exact congrArg (portNames source) equal

private theorem named_port_atom_side (port : PortCarrier source)
    (atom : AtomCarrier source) (side : Side) :
    namedPort source edges port ∈ (raw source edges).portsAtAtomOnSide
        (namedAtom source edges atom) side ↔
      portAtom source port = atom ∧ portSide source port = side := by
  rw [RawIncidence.mem_portsAtAtomOnSide]
  change (atomNames source) (portAtom source ((portNames source).symm
      (portNames source port))) = atomNames source atom ∧
    portSide source ((portNames source).symm (portNames source port)) = side ↔ _
  rw [Equiv.symm_apply_apply, (atomNames source).apply_eq_iff_eq]

private theorem named_port_edge_side (port : PortCarrier source)
    (edge : EdgeCarrier source) (side : Side) :
    namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
        (namedEdge source edges edge) side ↔
      portEdge source edges port = edge ∧ portSide source port = side := by
  rw [RawIncidence.mem_portsOfEdgeOnSide]
  change (edgeNames source) (portEdge source edges ((portNames source).symm
      (portNames source port))) = edgeNames source edge ∧
    portSide source ((portNames source).symm (portNames source port)) = side ↔ _
  rw [Equiv.symm_apply_apply, (edgeNames source).apply_eq_iff_eq]

private theorem old_side_fiber (atom : source.incidence.Atom) (side : Side) :
    (raw source edges).portsAtAtomOnSide (oldAtom source edges atom) side =
      (source.incidence.portsAtAtomOnSide atom side).image (oldPort source edges) := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsAtAtomOnSide
      (namedAtom source edges (Sum.inl atom)) side ↔
    namedPort source edges port ∈
      (source.incidence.portsAtAtomOnSide atom side).image (oldPort source edges)
  rw [named_port_atom_side, named_port_old_image]
  cases port with
  | inl port =>
      dsimp only [portAtom, portSide]
      simp
  | inr port =>
      dsimp only [portAtom]
      simp

private theorem inserted_side_fiber (side : Side) :
    (raw source edges).portsAtAtomOnSide (insertedAtom source edges) side =
      (Finset.univ : Finset (Fin 2)).image
        (fun i => newPort source edges i (decide (side = .top))) := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsAtAtomOnSide
      (namedAtom source edges (Sum.inr ())) side ↔
    namedPort source edges port ∈ (Finset.univ : Finset (Fin 2)).image
      (fun i => newPort source edges i (decide (side = .top)))
  rw [named_port_atom_side, named_port_new_image]
  cases port with
  | inl port =>
      dsimp only [portAtom]
      simp
  | inr port =>
      obtain ⟨i, bit⟩ := port
      cases side <;> cases bit <;> dsimp only [portAtom, portSide] <;> simp

/-- The old valences survive, and the new atom has exactly two actual ports
on each side. -/
theorem atom_valences (wellFormed : source.WellFormed) :
    (raw source edges).AtomsHaveTwoTopPorts ∧
      (raw source edges).AtomsHaveTwoBottomPorts := by
  have sideCard (atom : (raw source edges).Atom) (side : Side) :
      ((raw source edges).portsAtAtomOnSide atom side).card = 2 := by
    obtain ⟨atom, rfl⟩ := (atomNames source).surjective atom
    cases atom with
    | inl atom =>
        change ((raw source edges).portsAtAtomOnSide (oldAtom source edges atom) side).card = 2
        rw [old_side_fiber, Finset.card_image_of_injective _ (oldPort_injective source edges)]
        cases side
        · exact wellFormed.atomsHaveTwoBottomPorts atom
        · exact wellFormed.atomsHaveTwoTopPorts atom
    | inr atom =>
        cases atom
        change ((raw source edges).portsAtAtomOnSide (insertedAtom source edges) side).card = 2
        rw [inserted_side_fiber, Finset.card_image_of_injective]
        · simp
        · intro first second equal
          exact congrArg Prod.fst (Sum.inr.inj ((portNames source).injective equal))
  exact ⟨fun atom => sideCard atom .top, fun atom => sideCard atom .bottom⟩

private theorem side_card_le_one (path : source.incidence.LinePathWellFormed)
    (edge : source.incidence.Edge) (side : Side) :
    (source.incidence.portsOfEdgeOnSide edge side).card ≤ 1 := by
  cases form : source.incidence.edgeForm edge with
  | bond =>
      cases side
      · exact (path.bondOrientation.bottomPort_card edge form).le
      · exact (path.bondOrientation.topPort_card edge form).le
  | nonemptyEnd status =>
      calc
        _ ≤ (source.incidence.portsOfEdge edge).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := path.nonemptyEndArity edge status form
  | emptyEnd =>
      calc
        _ ≤ (source.incidence.portsOfEdge edge).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 0 := path.emptyEndArity edge form
        _ ≤ 1 := Nat.zero_le _

private theorem side_card_of_incidence (path : source.incidence.LinePathWellFormed)
    (edge : source.incidence.Edge) (side : Side)
    (incident : ∃ atom, source.incidence.EdgeAtAtomOnSide atom side edge) :
    (source.incidence.portsOfEdgeOnSide edge side).card = 1 := by
  obtain ⟨atom, port, member, atEdge⟩ := incident
  have onSide := (source.incidence.mem_portsAtAtomOnSide atom side port).mp member
  have nonempty : (source.incidence.portsOfEdgeOnSide edge side).Nonempty :=
    ⟨port, (source.incidence.mem_portsOfEdgeOnSide edge side port).mpr ⟨atEdge, onSide.2⟩⟩
  have positive := Finset.card_pos.mpr nonempty
  have upper := side_card_le_one source path edge side
  omega

private theorem side_empty_of_no_incidence (edge : source.incidence.Edge) (side : Side)
    (absent : ¬∃ atom, source.incidence.EdgeAtAtomOnSide atom side edge) :
    source.incidence.portsOfEdgeOnSide edge side = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro port member
  obtain ⟨atEdge, onSide⟩ :=
    (source.incidence.mem_portsOfEdgeOnSide edge side port).mp member
  exact absent ⟨source.incidence.portAtom port,
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, onSide, atEdge⟩⟩

private theorem lower_top_fiber (edge : source.incidence.Edge) :
    (raw source edges).portsOfEdgeOnSide (lowerEdge source edges edge) .top =
      (source.incidence.portsOfEdgeOnSide edge .top).image (oldPort source edges) := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
      (namedEdge source edges (Sum.inl edge)) .top ↔
    namedPort source edges port ∈
      (source.incidence.portsOfEdgeOnSide edge .top).image (oldPort source edges)
  rw [named_port_edge_side, named_port_old_image]
  cases port with
  | inl port =>
      dsimp only [portEdge, portSide]
      cases onSide : source.incidence.portSide port <;> simp [onSide]
  | inr port =>
      obtain ⟨i, bit⟩ := port
      cases bit <;> dsimp only [portEdge, portSide] <;> simp

private theorem selected_lower_bottom_fiber (different : edges 0 ≠ edges 1) (i : Fin 2) :
    (raw source edges).portsOfEdgeOnSide (lowerEdge source edges (edges i)) .bottom =
      {newPort source edges i false} := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
      (namedEdge source edges (Sum.inl (edges i))) .bottom ↔
    namedPort source edges port ∈ ({newPort source edges i false} : Finset (raw source edges).Port)
  rw [named_port_edge_side, named_port_singleton]
  cases port with
  | inl port =>
      dsimp only [portEdge, portSide]
      cases onSide : source.incidence.portSide port with
      | bottom =>
          dsimp only
          rw [upperLift_eq_old_iff]
          constructor
          · rintro ⟨⟨read, absentFirst, absentSecond⟩, _⟩
            have absent : source.incidence.portEdge port ≠ edges i := by
              rcases fin_two_cases i with rfl | rfl
              · exact absentFirst
              · exact absentSecond
            exact False.elim (absent read)
          · intro equal
            exact False.elim (Sum.inl_ne_inr equal)
      | top => simp
  | inr port =>
      obtain ⟨j, bit⟩ := port
      cases bit with
      | false =>
          dsimp only [portEdge, portSide]
          simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]
          exact (edges_injective source edges different).eq_iff
      | true =>
          dsimp only [portEdge, portSide]
          simp

private theorem upper_bottom_fiber (different : edges 0 ≠ edges 1) (i : Fin 2) :
    (raw source edges).portsOfEdgeOnSide (upperEdge source edges i) .bottom =
      (source.incidence.portsOfEdgeOnSide (edges i) .bottom).image (oldPort source edges) := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
      (namedEdge source edges (Sum.inr i)) .bottom ↔
    namedPort source edges port ∈
      (source.incidence.portsOfEdgeOnSide (edges i) .bottom).image (oldPort source edges)
  rw [named_port_edge_side, named_port_old_image]
  cases port with
  | inl port =>
      dsimp only [portEdge, portSide]
      cases onSide : source.incidence.portSide port with
      | bottom =>
          dsimp only
          rw [upperLift_eq_new_iff source edges different]
          constructor
          · rintro ⟨read, _⟩
            exact ⟨port, (source.incidence.mem_portsOfEdgeOnSide (edges i) .bottom port).mpr
              ⟨read, onSide⟩, rfl⟩
          · rintro ⟨old, member, equal⟩
            have oldEq : old = port := Sum.inl.inj equal
            subst old
            exact ⟨((source.incidence.mem_portsOfEdgeOnSide (edges i) .bottom port).mp member).1, rfl⟩
      | top => simp [onSide]
  | inr port =>
      obtain ⟨j, bit⟩ := port
      cases bit <;> dsimp only [portEdge, portSide] <;> simp

private theorem upper_top_fiber (i : Fin 2) :
    (raw source edges).portsOfEdgeOnSide (upperEdge source edges i) .top =
      {newPort source edges i true} := by
  ext port
  obtain ⟨port, rfl⟩ := (portNames source).surjective port
  change namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
      (namedEdge source edges (Sum.inr i)) .top ↔
    namedPort source edges port ∈ ({newPort source edges i true} : Finset (raw source edges).Port)
  rw [named_port_edge_side, named_port_singleton]
  cases port with
  | inl port =>
      dsimp only [portEdge, portSide]
      cases source.incidence.portSide port <;> simp
  | inr port =>
      obtain ⟨j, bit⟩ := port
      cases bit <;> dsimp only [portEdge, portSide] <;> simp

private theorem unselected_side_fiber (edge : source.incidence.Edge)
    (first : edge ≠ edges 0) (second : edge ≠ edges 1) (side : Side) :
    (raw source edges).portsOfEdgeOnSide (lowerEdge source edges edge) side =
      (source.incidence.portsOfEdgeOnSide edge side).image (oldPort source edges) := by
  cases side with
  | top => exact lower_top_fiber source edges edge
  | bottom =>
      ext port
      obtain ⟨port, rfl⟩ := (portNames source).surjective port
      change namedPort source edges port ∈ (raw source edges).portsOfEdgeOnSide
          (namedEdge source edges (Sum.inl edge)) .bottom ↔
        namedPort source edges port ∈
          (source.incidence.portsOfEdgeOnSide edge .bottom).image (oldPort source edges)
      rw [named_port_edge_side, named_port_old_image]
      cases port with
      | inl port =>
          dsimp only [portEdge, portSide]
          cases onSide : source.incidence.portSide port with
          | bottom =>
              dsimp only
              rw [upperLift_eq_old_iff]
              constructor
              · rintro ⟨⟨read, _, _⟩, _⟩
                exact ⟨port, (source.incidence.mem_portsOfEdgeOnSide edge .bottom port).mpr
                  ⟨read, onSide⟩, rfl⟩
              · rintro ⟨old, member, equal⟩
                have oldEq : old = port := Sum.inl.inj equal
                subst old
                have read := ((source.incidence.mem_portsOfEdgeOnSide edge .bottom port).mp member).1
                exact ⟨⟨read, fun contrary => first (read.symm.trans contrary),
                  fun contrary => second (read.symm.trans contrary)⟩, rfl⟩
          | top => simp [onSide]
      | inr port =>
          obtain ⟨i, bit⟩ := port
          cases bit with
          | false =>
              dsimp only [portEdge, portSide]
              fin_cases i
              · simp [Ne.symm first]
              · simp [Ne.symm second]
          | true =>
              dsimp only [portEdge, portSide]
              simp

private theorem unselected_form (edge : source.incidence.Edge)
    (first : edge ≠ edges 0) (second : edge ≠ edges 1) :
    (raw source edges).edgeForm (lowerEdge source edges edge) =
      source.incidence.edgeForm edge := by
  simp [raw, lowerEdge, edgeForm, first, second]

private theorem side_sum (M : RawIncidence) (edge : M.Edge) :
    (M.portsOfEdge edge).card =
      (M.portsOfEdgeOnSide edge .bottom).card + (M.portsOfEdgeOnSide edge .top).card := by
  rw [← M.portsOfEdgeOnSide_union edge,
    Finset.card_union_of_disjoint (M.disjoint_portsOfEdgeOnSide_bottom_top edge)]

private def EdgeArity (M : RawIncidence) (edge : M.Edge) : Prop :=
  (∀ side, M.edgeForm edge = .bond → (M.portsOfEdgeOnSide edge side).card = 1) ∧
    (∀ status, M.edgeForm edge = .nonemptyEnd status → (M.portsOfEdge edge).card = 1) ∧
    (M.edgeForm edge = .emptyEnd → (M.portsOfEdge edge).card = 0)

private theorem selected_lower_arity (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (i : Fin 2) :
    EdgeArity (raw source edges) (lowerEdge source edges (edges i)) := by
  have bottomCard :
      ((raw source edges).portsOfEdgeOnSide (lowerEdge source edges (edges i)) .bottom).card = 1 := by
    rw [selected_lower_bottom_fiber source edges different]; simp
  have topCard :
      ((raw source edges).portsOfEdgeOnSide (lowerEdge source edges (edges i)) .top).card =
        (source.incidence.portsOfEdgeOnSide (edges i) .top).card := by
    rw [lower_top_fiber, Finset.card_image_of_injective _ (oldPort_injective source edges)]
  by_cases incident : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i)
  · have form := selected_lower_form source edges i
    rw [ite_eq_left incident] at form
    have topOne := side_card_of_incidence source path _ _ incident
    refine ⟨?_, ?_, ?_⟩
    · intro side _bond; cases side
      · exact bottomCard
      · exact topCard.trans topOne
    · intro status endForm; simp [form] at endForm
    · intro empty; simp [form] at empty
  · have form := selected_lower_form source edges i
    rw [ite_eq_right incident] at form
    have topZero := side_empty_of_no_incidence source _ _ incident
    refine ⟨?_, ?_, ?_⟩
    · intro side bond; simp [form] at bond
    · intro status _endForm
      rw [side_sum, bottomCard, topCard, topZero]; simp
    · intro empty; simp [form] at empty

private theorem selected_upper_arity (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (i : Fin 2) :
    EdgeArity (raw source edges) (upperEdge source edges i) := by
  have topCard :
      ((raw source edges).portsOfEdgeOnSide (upperEdge source edges i) .top).card = 1 := by
    rw [upper_top_fiber]; simp
  have bottomCard :
      ((raw source edges).portsOfEdgeOnSide (upperEdge source edges i) .bottom).card =
        (source.incidence.portsOfEdgeOnSide (edges i) .bottom).card := by
    rw [upper_bottom_fiber source edges different,
      Finset.card_image_of_injective _ (oldPort_injective source edges)]
  by_cases incident : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i)
  · have form := selected_upper_form source edges i
    rw [ite_eq_left incident] at form
    have bottomOne := side_card_of_incidence source path _ _ incident
    refine ⟨?_, ?_, ?_⟩
    · intro side _bond; cases side
      · exact bottomCard.trans bottomOne
      · exact topCard
    · intro status endForm; simp [form] at endForm
    · intro empty; simp [form] at empty
  · have form := selected_upper_form source edges i
    rw [ite_eq_right incident] at form
    have bottomZero := side_empty_of_no_incidence source _ _ incident
    refine ⟨?_, ?_, ?_⟩
    · intro side bond; simp [form] at bond
    · intro status _endForm
      rw [side_sum, bottomCard, topCard, bottomZero]; simp
    · intro empty; simp [form] at empty

/-- Arity of every actual expanded edge is produced from the original path
certificate and the two selected edge identities. -/
theorem edge_arities (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) :
    (raw source edges).BondOrientationWellFormed ∧
      (raw source edges).NonemptyEndsHaveOnePort ∧
      (raw source edges).EmptyEndsHaveNoPorts := by
  have each (edge : (raw source edges).Edge) : EdgeArity (raw source edges) edge := by
    obtain ⟨edge, rfl⟩ := (edgeNames source).surjective edge
    cases edge with
    | inr i =>
        change EdgeArity (raw source edges) (upperEdge source edges i)
        exact selected_upper_arity source edges path different i
    | inl edge =>
        change EdgeArity (raw source edges) (lowerEdge source edges edge)
        by_cases first : edge = edges 0
        · subst edge; exact selected_lower_arity source edges path different 0
        by_cases second : edge = edges 1
        · subst edge; exact selected_lower_arity source edges path different 1
        have form := unselected_form source edges edge first second
        have card (side : Side) :
            ((raw source edges).portsOfEdgeOnSide (lowerEdge source edges edge) side).card =
              (source.incidence.portsOfEdgeOnSide edge side).card := by
          rw [unselected_side_fiber source edges edge first second side,
            Finset.card_image_of_injective _ (oldPort_injective source edges)]
        have total : ((raw source edges).portsOfEdge (lowerEdge source edges edge)).card =
            (source.incidence.portsOfEdge edge).card := by
          rw [side_sum, side_sum, card .bottom, card .top]
        refine ⟨?_, ?_, ?_⟩
        · intro side bond
          rw [card side]
          cases side
          · exact path.bondOrientation.bottomPort_card edge (form.symm.trans bond)
          · exact path.bondOrientation.topPort_card edge (form.symm.trans bond)
        · intro status endForm
          rw [total]; exact path.nonemptyEndArity edge status (form.symm.trans endForm)
        · intro empty
          rw [total]; exact path.emptyEndArity edge (form.symm.trans empty)
  exact ⟨⟨fun edge form => (each edge).1 .bottom form,
    fun edge form => (each edge).1 .top form⟩,
    fun edge status form => (each edge).2.1 status form,
    fun edge form => (each edge).2.2 form⟩


private theorem incidence_exists_iff (M : RawIncidence) (edge : M.Edge) (side : Side) :
    (∃ atom, M.EdgeAtAtomOnSide atom side edge) ↔
      (M.portsOfEdgeOnSide edge side).Nonempty := by
  constructor
  · rintro ⟨atom, port, member, atEdge⟩
    exact ⟨port, (M.mem_portsOfEdgeOnSide edge side port).mpr
      ⟨atEdge, ((M.mem_portsAtAtomOnSide atom side port).mp member).2⟩⟩
  · rintro ⟨port, member⟩
    obtain ⟨atEdge, onSide⟩ := (M.mem_portsOfEdgeOnSide edge side port).mp member
    exact ⟨M.portAtom port,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, onSide, atEdge⟩⟩

private theorem end_iff_opposite_card_zero (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (endArity : M.NonemptyEndsHaveOnePort) (emptyArity : M.EmptyEndsHaveNoPorts)
    (edge : M.Edge) (side opposite : Side) (different : side ≠ opposite) :
    M.IsEndOnSide side edge ↔ (M.portsOfEdgeOnSide edge opposite).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro isEnd port member
    obtain ⟨_, empty | ⟨chosen, chosenMember, chosenSide⟩⟩ :=
      (M.isEndOnSide_iff side edge).mp isEnd
    · have noPorts := M.portsOfEdge_eq_empty_of_emptyEnd emptyArity empty
      have inPorts := ((M.mem_portsOfEdgeOnSide edge opposite port).mp member).1
      have : port ∈ M.portsOfEdge edge := (M.mem_portsOfEdge edge port).mpr inPorts
      simp [noPorts] at this
    · obtain ⟨_, oppositeSide⟩ := (M.mem_portsOfEdgeOnSide edge opposite port).mp member
      have portMember : port ∈ M.portsOfEdge edge :=
        (M.mem_portsOfEdge edge port).mpr
          ((M.mem_portsOfEdgeOnSide edge opposite port).mp member).1
      cases form : M.edgeForm edge with
      | bond =>
          have endForm := ((M.isEndOnSide_iff side edge).mp isEnd).1
          simp [form] at endForm
      | emptyEnd =>
          have noPorts := M.portsOfEdge_eq_empty_of_emptyEnd emptyArity form
          simp [noPorts] at chosenMember
      | nonemptyEnd status =>
          have unique := Finset.card_eq_one_iff_existsUnique.mp (endArity edge status form)
          have equal : chosen = port := unique.unique chosenMember portMember
          exact different (chosenSide.symm.trans ((congrArg M.portSide equal).trans oppositeSide))
  · intro absent
    cases form : M.edgeForm edge with
    | bond =>
        exact False.elim (absent (orientation.portOnSide ⟨edge, form⟩ opposite)
          (orientation.portOnSide_mem ⟨edge, form⟩ opposite))
    | emptyEnd =>
        exact (M.isEndOnSide_iff side edge).mpr ⟨by simp [form], Or.inl form⟩
    | nonemptyEnd status =>
        obtain ⟨port, member, _unique⟩ :=
          Finset.card_eq_one_iff_existsUnique.mp (endArity edge status form)
        have onSide : M.portSide port = side := by
          have atEdge := (M.mem_portsOfEdge edge port).mp member
          have alternatives : M.portSide port = side ∨ M.portSide port = opposite := by
            cases side <;> cases opposite
            all_goals
              first
              | exact False.elim (different rfl)
              | cases M.portSide port <;> simp
          rcases alternatives with same | other
          · exact same
          · exact False.elim (absent port
              ((M.mem_portsOfEdgeOnSide edge opposite port).mpr ⟨atEdge, other⟩))
        exact (M.isEndOnSide_iff side edge).mpr
          ⟨by cases status <;> simp [form], Or.inr ⟨port, member, onSide⟩⟩

/-- The original bottom edge is literally the lower half after insertion. -/
theorem lower_isBottomEnd_iff (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (edge : source.incidence.Edge) :
    (raw source edges).IsBottomEnd (lowerEdge source edges edge) ↔
      source.incidence.IsBottomEnd edge := by
  change (raw source edges).IsEndOnSide .bottom (lowerEdge source edges edge) ↔
    source.incidence.IsEndOnSide .bottom edge
  have arity := edge_arities source edges path different
  rw [end_iff_opposite_card_zero (raw source edges) arity.1 arity.2.1 arity.2.2
      _ .bottom .top (by decide),
    end_iff_opposite_card_zero source.incidence path.bondOrientation
      path.nonemptyEndArity path.emptyEndArity _ .bottom .top (by decide),
    lower_top_fiber, Finset.card_image_of_injective _ (oldPort_injective source edges)]

private theorem not_upper_bottom (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (i : Fin 2) :
    ¬ (raw source edges).IsBottomEnd (upperEdge source edges i) := by
  change ¬ (raw source edges).IsEndOnSide .bottom (upperEdge source edges i)
  have arity := edge_arities source edges path different
  rw [end_iff_opposite_card_zero (raw source edges) arity.1 arity.2.1 arity.2.2
    _ .bottom .top (by decide), upper_top_fiber]
  simp

private theorem upper_isTopEnd_iff (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (i : Fin 2) :
    (raw source edges).IsTopEnd (upperEdge source edges i) ↔
      source.incidence.IsTopEnd (edges i) := by
  change (raw source edges).IsEndOnSide .top (upperEdge source edges i) ↔
    source.incidence.IsEndOnSide .top (edges i)
  have arity := edge_arities source edges path different
  rw [end_iff_opposite_card_zero (raw source edges) arity.1 arity.2.1 arity.2.2
      _ .top .bottom (by decide),
    end_iff_opposite_card_zero source.incidence path.bondOrientation
      path.nonemptyEndArity path.emptyEndArity _ .top .bottom (by decide),
    upper_bottom_fiber source edges different,
    Finset.card_image_of_injective _ (oldPort_injective source edges)]

private theorem not_selected_lower_top (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (i : Fin 2) :
    ¬ (raw source edges).IsTopEnd (lowerEdge source edges (edges i)) := by
  change ¬ (raw source edges).IsEndOnSide .top (lowerEdge source edges (edges i))
  have arity := edge_arities source edges path different
  rw [end_iff_opposite_card_zero (raw source edges) arity.1 arity.2.1 arity.2.2
    _ .top .bottom (by decide), selected_lower_bottom_fiber source edges different]
  simp

private theorem unselected_isTopEnd_iff (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (edge : source.incidence.Edge)
    (first : edge ≠ edges 0) (second : edge ≠ edges 1) :
    (raw source edges).IsTopEnd (lowerEdge source edges edge) ↔
      source.incidence.IsTopEnd edge := by
  change (raw source edges).IsEndOnSide .top (lowerEdge source edges edge) ↔
    source.incidence.IsEndOnSide .top edge
  have arity := edge_arities source edges path different
  rw [end_iff_opposite_card_zero (raw source edges) arity.1 arity.2.1 arity.2.2
      _ .top .bottom (by decide),
    end_iff_opposite_card_zero source.incidence path.bondOrientation
      path.nonemptyEndArity path.emptyEndArity _ .top .bottom (by decide),
    unselected_side_fiber source edges edge first second,
    Finset.card_image_of_injective _ (oldPort_injective source edges)]

def liftedUpper (edge : source.incidence.Edge) : (raw source edges).Edge :=
  edgeNames source (upperLift source edges edge)

private theorem liftedUpper_selected (different : edges 0 ≠ edges 1) (i : Fin 2) :
    liftedUpper source edges (edges i) = upperEdge source edges i := by
  exact congrArg (edgeNames source)
    ((upperLift_eq_new_iff source edges different (edges i) i).mpr rfl)

private theorem liftedUpper_unselected (edge : source.incidence.Edge)
    (first : edge ≠ edges 0) (second : edge ≠ edges 1) :
    liftedUpper source edges edge = lowerEdge source edges edge := by
  simp [liftedUpper, upperLift, lowerEdge, first, second]

@[simp] theorem liftedUpper_owner (edge : source.incidence.Edge) :
    (raw source edges).lineOfEdge (liftedUpper source edges edge) =
      source.incidence.lineOfEdge edge := by
  unfold liftedUpper upperLift
  by_cases first : edge = edges 0
  · rw [ite_eq_left first]
    change (raw source edges).lineOfEdge (upperEdge source edges 0) = _
    exact (upperEdge_owner source edges 0).trans (congrArg source.incidence.lineOfEdge first.symm)
  · rw [ite_eq_right first]
    by_cases second : edge = edges 1
    · rw [ite_eq_left second]
      change (raw source edges).lineOfEdge (upperEdge source edges 1) = _
      exact (upperEdge_owner source edges 1).trans
        (congrArg source.incidence.lineOfEdge second.symm)
    · rw [ite_eq_right second]
      exact lowerEdge_owner source edges edge

@[simp] theorem collapseEdge_liftedUpper (edge : source.incidence.Edge) :
    collapseEdge source edges (liftedUpper source edges edge) = edge := by
  simpa [liftedUpper, collapseEdge] using collapseCarrier_upperLift source edges edge

/-- The original top edge is exactly its upper reader after insertion. -/
theorem liftedUpper_isTopEnd_iff (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (edge : source.incidence.Edge) :
    (raw source edges).IsTopEnd (liftedUpper source edges edge) ↔
      source.incidence.IsTopEnd edge := by
  by_cases first : edge = edges 0
  · subst edge; rw [liftedUpper_selected source edges different]
    exact upper_isTopEnd_iff source edges path different 0
  by_cases second : edge = edges 1
  · subst edge; rw [liftedUpper_selected source edges different]
    exact upper_isTopEnd_iff source edges path different 1
  rw [liftedUpper_unselected source edges edge first second]
  exact unselected_isTopEnd_iff source edges path different edge first second

/-- Actual bottom-end transport retains the original endpoint edge. -/
def bottomEndEquiv (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) :
    source.incidence.BottomEnd ≃ (raw source edges).BottomEnd :=
  Equiv.ofBijective
    (fun endEdge => ⟨lowerEdge source edges endEdge.1,
      (lower_isBottomEnd_iff source edges path different endEdge.1).mpr endEdge.2⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      exact (lowerEdge_eq_lowerEdge_iff source edges _ _).mp (congrArg Subtype.val equal),
    by
      intro endEdge
      obtain ⟨edge, named⟩ := (edgeNames source).surjective endEdge.1
      cases edge with
      | inl edge =>
          have namedLower : lowerEdge source edges edge = endEdge.1 := named
          have expandedBottom : (raw source edges).IsBottomEnd (lowerEdge source edges edge) := by
            rw [namedLower]
            exact endEdge.2
          have bottom := (lower_isBottomEnd_iff source edges path different edge).mp expandedBottom
          exact ⟨⟨edge, bottom⟩, Subtype.ext namedLower⟩
      | inr i =>
          have namedUpper : upperEdge source edges i = endEdge.1 := named
          have expandedBottom : (raw source edges).IsBottomEnd (upperEdge source edges i) := by
            rw [namedUpper]
            exact endEdge.2
          exact False.elim (not_upper_bottom source edges path different i expandedBottom)⟩

/-- Actual top-end transport selects the upper half only at a split edge. -/
def topEndEquiv (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) :
    source.incidence.TopEnd ≃ (raw source edges).TopEnd :=
  Equiv.ofBijective
    (fun endEdge => ⟨liftedUpper source edges endEdge.1,
      (liftedUpper_isTopEnd_iff source edges path different endEdge.1).mpr endEdge.2⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      simpa only [collapseEdge_liftedUpper] using
        congrArg (fun endEdge => collapseEdge source edges endEdge.1) equal,
    by
      intro endEdge
      obtain ⟨edge, named⟩ := (edgeNames source).surjective endEdge.1
      cases edge with
      | inl edge =>
          have namedLower : lowerEdge source edges edge = endEdge.1 := named
          have expandedTop : (raw source edges).IsTopEnd (lowerEdge source edges edge) := by
            rw [namedLower]
            exact endEdge.2
          have first : edge ≠ edges 0 := by
            intro equal
            rw [equal] at expandedTop
            exact not_selected_lower_top source edges path different 0 expandedTop
          have second : edge ≠ edges 1 := by
            intro equal
            rw [equal] at expandedTop
            exact not_selected_lower_top source edges path different 1 expandedTop
          have top := (unselected_isTopEnd_iff source edges path different edge first second).mp expandedTop
          refine ⟨⟨edge, top⟩, Subtype.ext ?_⟩
          exact (liftedUpper_unselected source edges edge first second).trans namedLower
      | inr i =>
          have namedUpper : upperEdge source edges i = endEdge.1 := named
          have expandedTop : (raw source edges).IsTopEnd (upperEdge source edges i) := by
            rw [namedUpper]
            exact endEdge.2
          have top := (upper_isTopEnd_iff source edges path different i).mp expandedTop
          exact ⟨⟨edges i, top⟩,
            Subtype.ext ((liftedUpper_selected source edges different i).trans namedUpper)⟩⟩

private theorem line_ends (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) : (raw source edges).LineEndWellFormed := by
  have bottomUnique (line : source.incidence.Line) :
      ∃! edge, (raw source edges).IsBottomEnd edge ∧
        (raw source edges).lineOfEdge edge = line := by
    obtain ⟨edge, property, unique⟩ := path.lineEnds.existsUnique_bottomEnd line
    refine ⟨lowerEdge source edges edge,
      ⟨(lower_isBottomEnd_iff source edges path different edge).mpr property.1,
        (lowerEdge_owner source edges edge).trans property.2⟩, ?_⟩
    intro candidate candidateProperty
    obtain ⟨old, equal⟩ := (bottomEndEquiv source edges path different).surjective
      ⟨candidate, candidateProperty.1⟩
    have mapped : lowerEdge source edges old.1 = candidate := congrArg Subtype.val equal
    have oldOwner : source.incidence.lineOfEdge old.1 = line := by
      rw [← mapped, lowerEdge_owner] at candidateProperty
      exact candidateProperty.2
    have oldEqual : old.1 = edge := unique old.1 ⟨old.2, oldOwner⟩
    exact mapped.symm.trans (congrArg (lowerEdge source edges) oldEqual)
  have topUnique (line : source.incidence.Line) :
      ∃! edge, (raw source edges).IsTopEnd edge ∧
        (raw source edges).lineOfEdge edge = line := by
    obtain ⟨edge, property, unique⟩ := path.lineEnds.existsUnique_topEnd line
    refine ⟨liftedUpper source edges edge,
      ⟨(liftedUpper_isTopEnd_iff source edges path different edge).mpr property.1,
        (liftedUpper_owner source edges edge).trans property.2⟩, ?_⟩
    intro candidate candidateProperty
    obtain ⟨old, equal⟩ := (topEndEquiv source edges path different).surjective
      ⟨candidate, candidateProperty.1⟩
    have mapped : liftedUpper source edges old.1 = candidate := congrArg Subtype.val equal
    have oldOwner : source.incidence.lineOfEdge old.1 = line := by
      rw [← mapped, liftedUpper_owner] at candidateProperty
      exact candidateProperty.2
    have oldEqual : old.1 = edge := unique old.1 ⟨old.2, oldOwner⟩
    exact mapped.symm.trans (congrArg (liftedUpper source edges) oldEqual)
  exact ⟨fun line => Finset.card_eq_one_iff_existsUnique.mpr
      (by simpa only [RawIncidence.mem_bottomEndsOfLine] using bottomUnique line),
    fun line => Finset.card_eq_one_iff_existsUnique.mpr
      (by simpa only [RawIncidence.mem_topEndsOfLine] using topUnique line)⟩


private theorem old_serial {atom : source.incidence.Atom}
    {incoming outgoing : source.incidence.Edge}
    (serial : source.incidence.SerialAt atom incoming outgoing) :
    (raw source edges).SerialAt (oldAtom source edges atom)
      (liftedUpper source edges incoming) (lowerEdge source edges outgoing) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (old_bottom_incidence source edges atom (upperLift source edges incoming)).mpr
      ⟨incoming, rfl, serial.1⟩
  · exact (old_top_incidence source edges atom (Sum.inl outgoing)).mpr
      ⟨outgoing, rfl, serial.2.1⟩
  · exact (liftedUpper_owner source edges incoming).trans
      (serial.2.2.trans (lowerEdge_owner source edges outgoing).symm)

private theorem selected_lower_parent {child : source.incidence.Atom} (i : Fin 2)
    (incident : source.incidence.EdgeAtAtomOnSide child .top (edges i)) :
    (raw source edges).ParentVia (lowerEdge source edges (edges i))
      (insertedAtom source edges) (oldAtom source edges child) := by
  refine ⟨?_, (inserted_serial source edges i).1, ?_⟩
  · rw [selected_lower_form, ite_eq_left ⟨child, incident⟩]
  · exact (old_top_incidence source edges child (Sum.inl (edges i))).mpr
      ⟨edges i, rfl, incident⟩

private theorem selected_upper_parent (different : edges 0 ≠ edges 1)
    {parent : source.incidence.Atom} (i : Fin 2)
    (incident : source.incidence.EdgeAtAtomOnSide parent .bottom (edges i)) :
    (raw source edges).ParentVia (upperEdge source edges i)
      (oldAtom source edges parent) (insertedAtom source edges) := by
  refine ⟨?_, ?_, (inserted_serial source edges i).2.1⟩
  · rw [selected_upper_form, ite_eq_left ⟨parent, incident⟩]
  · exact (old_bottom_incidence source edges parent (Sum.inr i)).mpr
      ⟨edges i, ((upperLift_eq_new_iff source edges different (edges i) i).mpr rfl).symm,
        incident⟩

private theorem unselected_parent {parent child : source.incidence.Atom}
    {bond : source.incidence.Edge} (first : bond ≠ edges 0) (second : bond ≠ edges 1)
    (parentVia : source.incidence.ParentVia bond parent child) :
    (raw source edges).ParentVia (lowerEdge source edges bond)
      (oldAtom source edges parent) (oldAtom source edges child) := by
  refine ⟨(unselected_form source edges bond first second).trans parentVia.1, ?_, ?_⟩
  · exact (old_bottom_incidence source edges parent (Sum.inl bond)).mpr
      ⟨bond, ((upperLift_eq_old_iff source edges bond bond).mpr ⟨rfl, first, second⟩).symm,
        parentVia.2.1⟩
  · exact (old_top_incidence source edges child (Sum.inl bond)).mpr
      ⟨bond, rfl, parentVia.2.2⟩

private def edgeExpansion (edge : source.incidence.Edge) : List (raw source edges).Edge :=
  if edge = edges 0 then [lowerEdge source edges edge, upperEdge source edges 0]
  else if edge = edges 1 then [lowerEdge source edges edge, upperEdge source edges 1]
  else [lowerEdge source edges edge]

private theorem edgeExpansion_selected (different : edges 0 ≠ edges 1) (i : Fin 2) :
    edgeExpansion source edges (edges i) =
      [lowerEdge source edges (edges i), upperEdge source edges i] := by
  rcases fin_two_cases i with rfl | rfl
  · unfold edgeExpansion
    rw [ite_eq_left rfl]
  · unfold edgeExpansion
    rw [ite_eq_right (Ne.symm different), ite_eq_left rfl]

private theorem edgeExpansion_unselected (edge : source.incidence.Edge)
    (first : edge ≠ edges 0) (second : edge ≠ edges 1) :
    edgeExpansion source edges edge = [lowerEdge source edges edge] := by
  unfold edgeExpansion
  rw [ite_eq_right first, ite_eq_right second]

private theorem expansion_member_collapse (edge : source.incidence.Edge)
    {expanded : (raw source edges).Edge} (member : expanded ∈ edgeExpansion source edges edge) :
    collapseEdge source edges expanded = edge := by
  by_cases first : edge = edges 0
  · simp only [edgeExpansion, ite_eq_left first, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact collapseEdge_lower source edges edge
    · exact (collapseEdge_upper source edges 0).trans first.symm
  by_cases second : edge = edges 1
  · simp only [edgeExpansion, ite_eq_right first, ite_eq_left second, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact collapseEdge_lower source edges edge
    · exact (collapseEdge_upper source edges 1).trans second.symm
  simp only [edgeExpansion, ite_eq_right first, ite_eq_right second, List.mem_singleton] at member
  simpa only [member] using collapseEdge_lower source edges edge

private theorem expansion_member_iff (different : edges 0 ≠ edges 1)
    (edge : source.incidence.Edge) (expanded : (raw source edges).Edge) :
    expanded ∈ edgeExpansion source edges edge ↔ collapseEdge source edges expanded = edge := by
  constructor
  · exact expansion_member_collapse source edges edge
  · intro readback
    obtain ⟨expanded, rfl⟩ := (edgeNames source).surjective expanded
    cases expanded with
    | inl old =>
        change collapseEdge source edges (lowerEdge source edges old) = edge at readback
        rw [collapseEdge_lower] at readback
        change lowerEdge source edges old ∈ edgeExpansion source edges edge
        rw [← readback]
        unfold edgeExpansion
        split_ifs <;> simp
    | inr i =>
        change collapseEdge source edges (upperEdge source edges i) = edge at readback
        rw [collapseEdge_upper] at readback
        change upperEdge source edges i ∈ edgeExpansion source edges edge
        rw [← readback]
        rw [edgeExpansion_selected source edges different i]
        simp

private theorem expansion_nodup (list : List source.incidence.Edge) (nodup : list.Nodup) :
    (list.flatMap (edgeExpansion source edges)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro edge _member
    unfold edgeExpansion
    by_cases first : edge = edges 0
    · rw [ite_eq_left first]; simp
    · rw [ite_eq_right first]
      by_cases second : edge = edges 1
      · rw [ite_eq_left second]; simp
      · rw [ite_eq_right second]; simp
  · exact nodup.imp (fun {first second} different => by
      apply List.disjoint_left.mpr
      intro expanded firstMember secondMember
      exact different ((expansion_member_collapse source edges first firstMember).symm.trans
        (expansion_member_collapse source edges second secondMember)))

private theorem expansion_coverage (different : edges 0 ≠ edges 1)
    (line : source.incidence.Line) (list : List source.incidence.Edge)
    (coverage : list.toFinset = source.incidence.edgesOfLine line) :
    (list.flatMap (edgeExpansion source edges)).toFinset = (raw source edges).edgesOfLine line := by
  ext expanded
  rw [List.mem_toFinset, List.mem_flatMap, RawIncidence.mem_edgesOfLine]
  constructor
  · rintro ⟨old, member, piece⟩
    have owner : source.incidence.lineOfEdge old = line := by
      apply (source.incidence.mem_edgesOfLine line old).mp
      rw [← coverage]
      exact List.mem_toFinset.mpr member
    exact (collapseEdge_owner source edges expanded).symm.trans
      ((congrArg source.incidence.lineOfEdge (expansion_member_collapse source edges old piece)).trans owner)
  · intro owner
    refine ⟨collapseEdge source edges expanded, ?_,
      (expansion_member_iff source edges different _ _).mpr rfl⟩
    apply List.mem_toFinset.mp
    rw [coverage]
    exact (source.incidence.mem_edgesOfLine line _).mpr
      ((collapseEdge_owner source edges expanded).trans owner)

private theorem exists_core_walk (different : edges 0 ≠ edges 1)
    {incoming top : source.incidence.Edge} {start : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming start top) :
    ∃ expanded : (raw source edges).LineTraversal
      (liftedUpper source edges incoming) (oldAtom source edges start)
        (liftedUpper source edges top),
      expanded.edges = liftedUpper source edges incoming ::
        walk.edges.tail.flatMap (edgeExpansion source edges) := by
  induction walk with
  | @finish incoming top atom serial =>
      by_cases first : top = edges 0
      · subst top
        rw [liftedUpper_selected source edges different 0]
        refine ⟨.step (old_serial source edges serial)
          (selected_lower_parent source edges 0 serial.2.1)
          (.finish (inserted_serial source edges 0)), ?_⟩
        simp [edgeExpansion_selected source edges different 0]
      by_cases second : top = edges 1
      · subst top
        rw [liftedUpper_selected source edges different 1]
        refine ⟨.step (old_serial source edges serial)
          (selected_lower_parent source edges 1 serial.2.1)
          (.finish (inserted_serial source edges 1)), ?_⟩
        simp [edgeExpansion_selected source edges different 1]
      rw [liftedUpper_unselected source edges top first second]
      refine ⟨.finish (old_serial source edges serial), ?_⟩
      simp [edgeExpansion_unselected source edges top first second]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have restHead : rest.edges = bond :: rest.edges.tail := by
        cases rest <;> rfl
      by_cases first : bond = edges 0
      · subst bond
        rw [liftedUpper_selected source edges different 0] at ih
        obtain ⟨mapped, mappedEdges⟩ := ih
        refine ⟨.step (old_serial source edges serial)
          (selected_lower_parent source edges 0 parentVia.2.2)
          (.step (inserted_serial source edges 0)
            (selected_upper_parent source edges different 0 parentVia.2.1) mapped), ?_⟩
        simp only [RawIncidence.LineTraversal.edges, List.tail_cons, mappedEdges]
        conv_rhs => rw [restHead, List.flatMap_cons, edgeExpansion_selected source edges different 0]
        simp
      by_cases second : bond = edges 1
      · subst bond
        rw [liftedUpper_selected source edges different 1] at ih
        obtain ⟨mapped, mappedEdges⟩ := ih
        refine ⟨.step (old_serial source edges serial)
          (selected_lower_parent source edges 1 parentVia.2.2)
          (.step (inserted_serial source edges 1)
            (selected_upper_parent source edges different 1 parentVia.2.1) mapped), ?_⟩
        simp only [RawIncidence.LineTraversal.edges, List.tail_cons, mappedEdges]
        conv_rhs => rw [restHead, List.flatMap_cons, edgeExpansion_selected source edges different 1]
        simp
      rw [liftedUpper_unselected source edges bond first second] at ih
      obtain ⟨mapped, mappedEdges⟩ := ih
      refine ⟨.step (old_serial source edges serial)
        (unselected_parent source edges first second parentVia) mapped, ?_⟩
      simp only [RawIncidence.LineTraversal.edges, List.tail_cons, mappedEdges]
      conv_rhs => rw [restHead, List.flatMap_cons,
        edgeExpansion_unselected source edges bond first second]
      simp

private theorem exists_expanded_walk (different : edges 0 ≠ edges 1)
    {incoming top : source.incidence.Edge} {start : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming start top) :
    ∃ (newStart : (raw source edges).Atom)
      (expanded : (raw source edges).LineTraversal
        (lowerEdge source edges incoming) newStart (liftedUpper source edges top)),
      expanded.edges = walk.edges.flatMap (edgeExpansion source edges) := by
  have core := exists_core_walk source edges different walk
  have walkHead : walk.edges = incoming :: walk.edges.tail := by
    cases walk <;> rfl
  by_cases first : incoming = edges 0
  · subst incoming
    rw [liftedUpper_selected source edges different 0] at core
    obtain ⟨mapped, mappedEdges⟩ := core
    refine ⟨insertedAtom source edges,
      .step (inserted_serial source edges 0)
        (selected_upper_parent source edges different 0 walk.edgeAtAtomOnSide_incoming) mapped, ?_⟩
    simp only [RawIncidence.LineTraversal.edges, mappedEdges]
    conv_rhs => rw [walkHead, List.flatMap_cons, edgeExpansion_selected source edges different 0]
    simp
  by_cases second : incoming = edges 1
  · subst incoming
    rw [liftedUpper_selected source edges different 1] at core
    obtain ⟨mapped, mappedEdges⟩ := core
    refine ⟨insertedAtom source edges,
      .step (inserted_serial source edges 1)
        (selected_upper_parent source edges different 1 walk.edgeAtAtomOnSide_incoming) mapped, ?_⟩
    simp only [RawIncidence.LineTraversal.edges, mappedEdges]
    conv_rhs => rw [walkHead, List.flatMap_cons, edgeExpansion_selected source edges different 1]
    simp
  rw [liftedUpper_unselected source edges incoming first second] at core
  obtain ⟨mapped, mappedEdges⟩ := core
  refine ⟨oldAtom source edges start, mapped, ?_⟩
  rw [mappedEdges]
  conv_rhs => rw [walkHead, List.flatMap_cons,
    edgeExpansion_unselected source edges incoming first second]
  simp

private theorem walk_atoms_nodup {M : RawIncidence} (acyclic : M.ParentAcyclic)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) : walk.atoms.Nodup := by
  induction walk with
  | finish serial => simp
  | @step incoming bond top child parent serial parentVia rest ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro member
      have ancestor := rest.isAncestor_start_of_mem_atoms member
      have parentStep : M.Parent parent child := ⟨bond, parentVia⟩
      rcases (M.isAncestor_iff_eq_or_precedes child parent).mp ancestor with equal | precedes
      · exact acyclic.parent_ne parentStep equal
      · exact acyclic.precedes_asymm (M.precedes_of_parent parentStep) precedes


private theorem line_ends_bottom (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (line : source.incidence.Line) :
    ((line_ends source edges path different).bottomEndOf line).1 =
      lowerEdge source edges (path.lineEnds.bottomEndOf line).1 := by
  have ends := line_ends source edges path different
  exact (ends.existsUnique_bottomEnd line).unique
    ⟨(ends.bottomEndOf line).2, ends.lineOfEdge_bottomEndOf line⟩
    ⟨(lower_isBottomEnd_iff source edges path different _).mpr (path.lineEnds.bottomEndOf line).2,
      (lowerEdge_owner source edges (path.lineEnds.bottomEndOf line).1).trans
        (path.lineEnds.lineOfEdge_bottomEndOf line)⟩

private theorem line_ends_top (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (line : source.incidence.Line) :
    ((line_ends source edges path different).topEndOf line).1 =
      liftedUpper source edges (path.lineEnds.topEndOf line).1 := by
  have ends := line_ends source edges path different
  exact (ends.existsUnique_topEnd line).unique
    ⟨(ends.topEndOf line).2, ends.lineOfEdge_topEndOf line⟩
    ⟨(liftedUpper_isTopEnd_iff source edges path different _).mpr (path.lineEnds.topEndOf line).2,
      (liftedUpper_owner source edges (path.lineEnds.topEndOf line).1).trans
        (path.lineEnds.lineOfEdge_topEndOf line)⟩

private theorem lower_ne_empty (edge : source.incidence.Edge)
    (nonempty : source.incidence.edgeForm edge ≠ .emptyEnd) :
    (raw source edges).edgeForm (lowerEdge source edges edge) ≠ .emptyEnd := by
  by_cases first : edge = edges 0
  · subst edge; rw [selected_lower_form]
    split_ifs <;> simp
  by_cases second : edge = edges 1
  · subst edge; rw [selected_lower_form]
    split_ifs <;> simp
  rw [unselected_form source edges edge first second]
  exact nonempty

private theorem liftedUpper_ne_empty (different : edges 0 ≠ edges 1)
    (edge : source.incidence.Edge) (nonempty : source.incidence.edgeForm edge ≠ .emptyEnd) :
    (raw source edges).edgeForm (liftedUpper source edges edge) ≠ .emptyEnd := by
  by_cases first : edge = edges 0
  · subst edge; rw [liftedUpper_selected source edges different 0, selected_upper_form]
    split_ifs <;> simp
  by_cases second : edge = edges 1
  · subst edge; rw [liftedUpper_selected source edges different 1, selected_upper_form]
    split_ifs <;> simp
  rw [liftedUpper_unselected source edges edge first second,
    unselected_form source edges edge first second]
  exact nonempty

private theorem empty_no_incidence (M : RawIncidence) (arity : M.EmptyEndsHaveNoPorts)
    {edge : M.Edge} (empty : M.edgeForm edge = .emptyEnd) (side : Side) :
    ¬∃ atom, M.EdgeAtAtomOnSide atom side edge := by
  rintro ⟨atom, port, _member, atEdge⟩
  have member := (M.mem_portsOfEdge edge port).mpr atEdge
  rw [M.portsOfEdge_eq_empty_of_emptyEnd arity empty] at member
  exact Finset.notMem_empty port member

private def sourceLine (line : (raw source edges).Line) : source.incidence.Line := line

private def PathData (M : RawIncidence) (line : M.Line) (bottom top : M.Edge) : Prop :=
  (M.edgeForm bottom = .emptyEnd ∧ M.edgesOfLine line = {bottom}) ∨
    (M.edgeForm bottom ≠ .emptyEnd ∧ M.edgeForm top ≠ .emptyEnd ∧
      ∃ (start : M.Atom) (walk : M.LineTraversal bottom start top),
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧ walk.edges.toFinset = M.edgesOfLine line)

private theorem formsPath_of_data {M : RawIncidence} (ends : M.LineEndWellFormed)
    (line : M.Line) (bottom top : M.Edge)
    (bottomRead : (ends.bottomEndOf line).1 = bottom)
    (topRead : (ends.topEndOf line).1 = top)
    (content : PathData M line bottom top) : M.FormsOrientedLinePath ends line := by
  change PathData M line (ends.bottomEndOf line).1 (ends.topEndOf line).1
  rw [bottomRead, topRead]
  exact content

private theorem path_data_selected_empty (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (line : (raw source edges).Line) (i : Fin 2)
    (empty : source.incidence.edgeForm (edges i) = .emptyEnd)
    (coverage : [edges i].toFinset = source.incidence.edgesOfLine (sourceLine source edges line)) :
    PathData (raw source edges) line (lowerEdge source edges (edges i))
      (liftedUpper source edges (edges i)) := by
  have noTop := empty_no_incidence source.incidence path.emptyEndArity empty .top
  have noBottom := empty_no_incidence source.incidence path.emptyEndArity empty .bottom
  have lowerForm : (raw source edges).edgeForm (lowerEdge source edges (edges i)) =
      .nonemptyEnd .free := by
    rw [selected_lower_form, ite_eq_right noTop]
  have upperForm : (raw source edges).edgeForm (liftedUpper source edges (edges i)) =
      .nonemptyEnd .free := by
    rw [liftedUpper_selected source edges different i, selected_upper_form, ite_eq_right noBottom]
  have serial : (raw source edges).SerialAt (insertedAtom source edges)
      (lowerEdge source edges (edges i)) (liftedUpper source edges (edges i)) := by
    rw [liftedUpper_selected source edges different i]
    exact inserted_serial source edges i
  unfold PathData
  right
  refine ⟨by rw [lowerForm]; decide, by rw [upperForm]; decide,
    insertedAtom source edges, RawIncidence.LineTraversal.finish serial, ?_, ?_, ?_⟩
  · change [lowerEdge source edges (edges i), liftedUpper source edges (edges i)].Nodup
    rw [liftedUpper_selected source edges different i]
    simp
  · change [insertedAtom source edges].Nodup
    simp
  · have cover := expansion_coverage source edges different
      (sourceLine source edges line) [edges i] coverage
    change ([edges i].flatMap (edgeExpansion source edges)).toFinset =
      (raw source edges).edgesOfLine line at cover
    change [lowerEdge source edges (edges i),
      liftedUpper source edges (edges i)].toFinset = (raw source edges).edgesOfLine line
    rw [liftedUpper_selected source edges different i]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeExpansion_selected source edges different i] using cover

private theorem path_data_empty (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (line : (raw source edges).Line)
    (bottom : source.incidence.Edge) (empty : source.incidence.edgeForm bottom = .emptyEnd)
    (coverage : [bottom].toFinset = source.incidence.edgesOfLine (sourceLine source edges line)) :
    PathData (raw source edges) line (lowerEdge source edges bottom)
      (liftedUpper source edges bottom) := by
  by_cases selected : ∃ i : Fin 2, bottom = edges i
  · obtain ⟨i, equal⟩ := selected
    subst bottom
    exact path_data_selected_empty source edges path different line i empty coverage
  · have first : bottom ≠ edges 0 := fun equal => selected ⟨0, equal⟩
    have second : bottom ≠ edges 1 := fun equal => selected ⟨1, equal⟩
    unfold PathData
    left
    refine ⟨(unselected_form source edges bottom first second).trans empty, ?_⟩
    have cover := expansion_coverage source edges different
      (sourceLine source edges line) [bottom] coverage
    change ([bottom].flatMap (edgeExpansion source edges)).toFinset =
      (raw source edges).edgesOfLine line at cover
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      edgeExpansion_unselected source edges bottom first second,
      List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using cover.symm

private theorem path_data_nonempty (different : edges 0 ≠ edges 1)
    (acyclic : (raw source edges).ParentAcyclic) (line : (raw source edges).Line)
    {bottom top : source.incidence.Edge} {start : source.incidence.Atom}
    (bottomNonempty : source.incidence.edgeForm bottom ≠ .emptyEnd)
    (topNonempty : source.incidence.edgeForm top ≠ .emptyEnd)
    (walk : source.incidence.LineTraversal bottom start top) (nodup : walk.edges.Nodup)
    (coverage : walk.edges.toFinset = source.incidence.edgesOfLine (sourceLine source edges line)) :
    PathData (raw source edges) line (lowerEdge source edges bottom)
      (liftedUpper source edges top) := by
  obtain ⟨newStart, expanded, expandedEdges⟩ := exists_expanded_walk source edges different walk
  unfold PathData
  right
  refine ⟨lower_ne_empty source edges _ bottomNonempty,
    liftedUpper_ne_empty source edges different _ topNonempty, newStart, expanded, ?_,
    walk_atoms_nodup acyclic expanded, ?_⟩
  · rw [expandedEdges]
    exact expansion_nodup source edges walk.edges nodup
  · rw [expandedEdges]
    exact expansion_coverage source edges different (sourceLine source edges line) walk.edges coverage

/-- The complete oriented path certificate of the actual inserted graph,
including a newly nonempty line when a selected source edge was empty. -/
theorem linePathWellFormed (path : source.incidence.LinePathWellFormed)
    (different : edges 0 ≠ edges 1) (acyclic : (raw source edges).ParentAcyclic) :
    (raw source edges).LinePathWellFormed := by
  have arities := edge_arities source edges path different
  refine ⟨arities.1, arities.2.1, arities.2.2, line_ends source edges path different, ?_⟩
  intro line
  apply formsPath_of_data (line_ends source edges path different) line
    (lowerEdge source edges (path.lineEnds.bottomEndOf (sourceLine source edges line)).1)
    (liftedUpper source edges (path.lineEnds.topEndOf (sourceLine source edges line)).1)
    (line_ends_bottom source edges path different (sourceLine source edges line))
    (line_ends_top source edges path different (sourceLine source edges line))
  rcases path.formsPath (sourceLine source edges line) with empty | nonempty
  · have topEq := path.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd
      (sourceLine source edges line) empty.1
    rw [congrArg (liftedUpper source edges) topEq]
    have coverage : [(path.lineEnds.bottomEndOf (sourceLine source edges line)).1].toFinset =
        source.incidence.edgesOfLine (sourceLine source edges line) := by
      simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using empty.2.symm
    exact path_data_empty source edges path different line _ empty.1 coverage
  · obtain ⟨bottomNonempty, topNonempty, start, walk, edgeNodup, _atomNodup, coverage⟩ := nonempty
    exact path_data_nonempty source edges different acyclic line
      bottomNonempty topNonempty walk edgeNodup coverage

private theorem layer_eq_top (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (layer : AtomLayer source.layers.bounds) : layer = source.layers.bounds.top := by
  apply Subtype.ext
  have lower := AtomLayer.lower_le layer
  have upper := AtomLayer.le_upper layer
  change layer.1 = source.layers.bounds.ellHi
  omega

private theorem data_oldAtom_layer (linkFree : source.incidence.linkCount = 0)
    (atom : source.incidence.Atom) :
    (data source edges linkFree).layers.atomLayer (oldAtom source edges atom) =
      source.layers.atomLayer atom := by
  change (match (atomNames source).symm (atomNames source (Sum.inl atom)) with
    | Sum.inl old => source.layers.atomLayer old
    | Sum.inr _ => source.layers.bounds.top) = source.layers.atomLayer atom
  rw [Equiv.symm_apply_apply]

private theorem data_insertedAtom_layer (linkFree : source.incidence.linkCount = 0) :
    (data source edges linkFree).layers.atomLayer (insertedAtom source edges) =
      source.layers.bounds.top := by
  change (match (atomNames source).symm (atomNames source (Sum.inr ())) with
    | Sum.inl old => source.layers.atomLayer old
    | Sum.inr _ => source.layers.bounds.top) = source.layers.bounds.top
  rw [Equiv.symm_apply_apply]

/-- Only the original actual single-layer branch is needed by the caller.
Its copied lifespans contain the new O's original contact layer. -/
theorem wellFormed (sourceWellFormed : source.WellFormed)
    (linkFree : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (different : edges 0 ≠ edges 1)
    (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
    (order : ∀ parent child, source.incidence.Parent parent child → times child < times parent)
    (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
    (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < times atom) : (data source edges linkFree).WellFormed := by
  have acyclic := parentAcyclic_of_common_strict_cells source edges different times q order cells upperStrict
  have valences := atom_valences source edges sourceWellFormed
  have allLayers (atom : (raw source edges).Atom) :
      (data source edges linkFree).layers.atomLayer atom = source.layers.bounds.top := by
    obtain ⟨atom, rfl⟩ := (atomNames source).surjective atom
    cases atom with
    | inl atom =>
        change (data source edges linkFree).layers.atomLayer (oldAtom source edges atom) = _
        exact (data_oldAtom_layer source edges linkFree atom).trans
          (layer_eq_top source singleLayer (source.layers.atomLayer atom))
    | inr freshAtom =>
        cases freshAtom
        change (data source edges linkFree).layers.atomLayer (insertedAtom source edges) = _
        exact data_insertedAtom_layer source edges linkFree
  refine ⟨linePathWellFormed source edges sourceWellFormed.linePathWellFormed different acyclic,
    valences.1, valences.2, acyclic, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro parent child _step
    exact (congrArg Subtype.val ((allLayers child).trans (allLayers parent).symm)).le
  · intro atom line _onLine
    change (source.layers.startLayer line).1 ≤
      ((data source edges linkFree).layers.atomLayer atom).1 ∧
        (source.layers.finishLayer line).Contains ((data source edges linkFree).layers.atomLayer atom)
    rw [allLayers, layer_eq_top source singleLayer (source.layers.startLayer line)]
    constructor
    · exact le_rfl
    · cases finish : source.layers.finishLayer line with
      | physical layer =>
          rw [layer_eq_top source singleLayer layer]
          exact le_rfl
      | rootSentinel => trivial
  · intro first _second _equal
    exact (noLink source edges linkFree first).elim
  · intro link
    exact (noLink source edges linkFree link).elim
  · intro link
    exact (noLink source edges linkFree link).elim


private theorem oldAtom_ne_inserted (atom : source.incidence.Atom) :
    oldAtom source edges atom ≠ insertedAtom source edges := by
  intro equal
  exact Sum.inl_ne_inr ((atomNames source).injective equal)

private def retainedAtoms (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) :
    source.incidence.Atom ≃ RetainedODeletionAtom (site source edges differentLines) :=
  Equiv.ofBijective
    (fun atom => ⟨oldAtom source edges atom, oldAtom_ne_inserted source edges atom⟩)
    ⟨by
      intro first second equal
      exact Sum.inl.inj ((atomNames source).injective (congrArg Subtype.val equal)),
    by
      intro atom
      obtain ⟨named, equal⟩ := (atomNames source).surjective atom.1
      cases named with
      | inl old =>
          have namedOld : oldAtom source edges old = atom.1 := equal
          exact ⟨old, Subtype.ext namedOld⟩
      | inr freshAtom =>
          cases freshAtom
          have namedInserted : insertedAtom source edges = atom.1 := equal
          exact False.elim (atom.2 namedInserted.symm)⟩

private def retainedPorts (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) :
    source.incidence.Port ≃ RetainedODeletionPort (site source edges differentLines) :=
  Equiv.ofBijective
    (fun port => ⟨oldPort source edges port, oldPort_retained source edges port⟩)
    ⟨by
      intro first second equal
      exact oldPort_injective source edges (congrArg Subtype.val equal),
    by
      intro port
      obtain ⟨named, equal⟩ := (portNames source).surjective port.1
      cases named with
      | inl old =>
          have namedOld : oldPort source edges old = port.1 := equal
          exact ⟨old, Subtype.ext namedOld⟩
      | inr fresh =>
          obtain ⟨i, bit⟩ := fresh
          have namedNew : newPort source edges i bit = port.1 := equal
          have atNew : (raw source edges).portAtom port.1 = insertedAtom source edges := by
            rw [← namedNew]
            simp [raw, newPort, portAtom, insertedAtom]
          exact False.elim (port.2 atNew)⟩

private theorem lower_retained_iff (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) (edge : source.incidence.Edge) :
    lowerEdge source edges edge ∉ (site source edges differentLines).removedEdges ↔
      edge ≠ edges 0 ∧ edge ≠ edges 1 := by
  simp [site, ODeletionSite.removedEdges]

private def retainedEdges (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) :
    OldTargetEdge source.incidence (edges 0) (edges 1) ≃
      RetainedODeletionEdge (site source edges differentLines) :=
  Equiv.ofBijective
    (fun edge => ⟨lowerEdge source edges edge.1,
      (lower_retained_iff source edges differentLines edge.1).mpr edge.2⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      exact (lowerEdge_eq_lowerEdge_iff source edges _ _).mp (congrArg Subtype.val equal),
    by
      intro edge
      obtain ⟨named, equal⟩ := (edgeNames source).surjective edge.1
      cases named with
      | inl old =>
          have namedLower : lowerEdge source edges old = edge.1 := equal
          have retained : lowerEdge source edges old ∉ (site source edges differentLines).removedEdges := by
            rw [namedLower]
            exact edge.2
          have notSelected := (lower_retained_iff source edges differentLines old).mp retained
          exact ⟨⟨old, notSelected⟩, Subtype.ext namedLower⟩
      | inr i =>
          have namedUpper : upperEdge source edges i = edge.1 := equal
          exact False.elim (edge.2 (by
            rw [← namedUpper]
            fin_cases i <;> simp [site]))⟩

private theorem collapse_eq_iff (differentLines : source.incidence.lineOfEdge (edges 0) ≠
    source.incidence.lineOfEdge (edges 1)) (first second : (raw source edges).Edge) :
    collapseEdge source edges first = collapseEdge source edges second ↔
      first = second ∨
        (first ∈ (site source edges differentLines).first.edges ∧
          second ∈ (site source edges differentLines).first.edges) ∨
        (first ∈ (site source edges differentLines).second.edges ∧
          second ∈ (site source edges differentLines).second.edges) := by
  have different : edges 0 ≠ edges 1 := fun equal =>
    differentLines (congrArg source.incidence.lineOfEdge equal)
  have strand (i : Fin 2) (expanded : (raw source edges).Edge) :
      collapseEdge source edges expanded = edges i ↔
        expanded ∈ ({lowerEdge source edges (edges i), upperEdge source edges i} :
          Finset (raw source edges).Edge) := by
    have member := (expansion_member_iff source edges different (edges i) expanded).symm
    rw [edgeExpansion_selected source edges different i] at member
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using member
  constructor
  · intro equal
    by_cases firstSelected : collapseEdge source edges first = edges 0
    · exact Or.inr (Or.inl ⟨by simpa [site, OStrandAt.edges] using (strand 0 first).mp firstSelected,
        by simpa [site, OStrandAt.edges] using (strand 0 second).mp (equal.symm.trans firstSelected)⟩)
    by_cases secondSelected : collapseEdge source edges first = edges 1
    · exact Or.inr (Or.inr ⟨by simpa [site, OStrandAt.edges] using (strand 1 first).mp secondSelected,
        by simpa [site, OStrandAt.edges] using (strand 1 second).mp (equal.symm.trans secondSelected)⟩)
    have firstMember := (expansion_member_iff source edges different
      (collapseEdge source edges first) first).mpr rfl
    have secondMember := (expansion_member_iff source edges different
      (collapseEdge source edges first) second).mpr equal.symm
    simp only [edgeExpansion, ite_eq_right firstSelected, ite_eq_right secondSelected, List.mem_singleton]
      at firstMember secondMember
    exact Or.inl (firstMember.trans secondMember.symm)
  · rintro (equal | ⟨firstMember, secondMember⟩ | ⟨firstMember, secondMember⟩)
    · exact congrArg (collapseEdge source edges) equal
    · have firstRead := (strand 0 first).mpr (by simpa [site, OStrandAt.edges] using firstMember)
      have secondRead := (strand 0 second).mpr (by simpa [site, OStrandAt.edges] using secondMember)
      exact firstRead.trans secondRead.symm
    · have firstRead := (strand 1 first).mpr (by simpa [site, OStrandAt.edges] using firstMember)
      have secondRead := (strand 1 second).mpr (by simpa [site, OStrandAt.edges] using secondMember)
      exact firstRead.trans secondRead.symm

private theorem original_splice_form (path : source.incidence.LinePathWellFormed)
    (full : source.IsFull) (i : Fin 2) :
    OSpliceEdgeForms
      ((raw source edges).edgeForm (lowerEdge source edges (edges i)))
      ((raw source edges).edgeForm (upperEdge source edges i))
      (source.incidence.edgeForm (edges i)) := by
  rw [selected_lower_form, selected_upper_form]
  cases form : source.incidence.edgeForm (edges i) with
  | bond =>
      have hasTop : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i) :=
        (incidence_exists_iff source.incidence _ _).mpr
          (Finset.card_pos.mp (by rw [path.bondOrientation.topPort_card _ form]; decide))
      have hasBottom : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) :=
        (incidence_exists_iff source.incidence _ _).mpr
          (Finset.card_pos.mp (by rw [path.bondOrientation.bottomPort_card _ form]; decide))
      simpa only [ite_eq_left hasTop, ite_eq_left hasBottom] using OSpliceEdgeForms.bondBond
  | emptyEnd =>
      have noTop := empty_no_incidence source.incidence path.emptyEndArity form .top
      have noBottom := empty_no_incidence source.incidence path.emptyEndArity form .bottom
      simpa only [ite_eq_right noTop, ite_eq_right noBottom] using OSpliceEdgeForms.freeFree
  | nonemptyEnd status =>
      cases status with
      | fixed =>
          exact False.elim ((source.incidence.isFull_iff_no_fixedEnd).mp full (edges i) form)
      | free =>
          obtain ⟨port, member, unique⟩ :=
            Finset.card_eq_one_iff_existsUnique.mp (path.nonemptyEndArity _ .free form)
          have atEdge := (source.incidence.mem_portsOfEdge (edges i) port).mp member
          cases onSide : source.incidence.portSide port with
          | bottom =>
              have hasBottom : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) :=
                ⟨source.incidence.portAtom port, (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
                  ⟨port, rfl, onSide, atEdge⟩⟩
              have noTop : ¬∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i) := by
                rintro ⟨atom, chosen, chosenMember, chosenEdge⟩
                have same := unique chosen ((source.incidence.mem_portsOfEdge _ chosen).mpr chosenEdge)
                have chosenSide := ((source.incidence.mem_portsAtAtomOnSide atom .top chosen).mp chosenMember).2
                simp [same, onSide] at chosenSide
              simpa only [ite_eq_right noTop, ite_eq_left hasBottom] using OSpliceEdgeForms.freeBond
          | top =>
              have hasTop : ∃ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i) :=
                ⟨source.incidence.portAtom port, (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
                  ⟨port, rfl, onSide, atEdge⟩⟩
              have noBottom : ¬∃ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) := by
                rintro ⟨atom, chosen, chosenMember, chosenEdge⟩
                have same := unique chosen ((source.incidence.mem_portsOfEdge _ chosen).mpr chosenEdge)
                have chosenSide := ((source.incidence.mem_portsAtAtomOnSide atom .bottom chosen).mp chosenMember).2
                simp [same, onSide] at chosenSide
              simpa only [ite_eq_left hasTop, ite_eq_right noBottom] using OSpliceEdgeForms.bondFree

/-- Exact reverse raw surgery has the original M as target, with the true
two-strand quotient and every retained original port. The existing deletion
library then derives maximal ov-segment preservation from these maps. -/
private def reverseRaw (path : source.incidence.LinePathWellFormed)
    (full : source.IsFull) (differentLines : source.incidence.lineOfEdge (edges 0) ≠
      source.incidence.lineOfEdge (edges 1)) :
    ODeletionRawIncidenceAtSiteResult (raw source edges) (site source edges differentLines) where
  target := source.incidence
  firstReplacement := edges 0
  secondReplacement := edges 1
  replacements_ne := fun equal => differentLines (congrArg source.incidence.lineOfEdge equal)
  edgeMap := collapseEdge source edges
  edgeMap_first_lower := collapseEdge_lower source edges (edges 0)
  edgeMap_first_upper := collapseEdge_upper source edges 0
  edgeMap_second_lower := collapseEdge_lower source edges (edges 1)
  edgeMap_second_upper := collapseEdge_upper source edges 1
  edgeMap_surjective := collapseEdge_surjective source edges
  edgeMap_eq_iff := collapse_eq_iff source edges differentLines
  atomEquiv := (retainedAtoms source edges differentLines).symm
  survivingEdgeEquiv := (retainedEdges source edges differentLines).symm
  survivingEdgeEquiv_coe := by
    intro edge
    obtain ⟨old, rfl⟩ := (retainedEdges source edges differentLines).surjective edge
    simp only [Equiv.symm_apply_apply]
    exact (collapseEdge_lower source edges old.1).symm
  portEquiv := (retainedPorts source edges differentLines).symm
  lineEquiv := Equiv.refl _
  linkEquiv := Equiv.refl _
  atomKind_map := by
    intro atom
    obtain ⟨old, rfl⟩ := (retainedAtoms source edges differentLines).surjective atom
    simp only [Equiv.symm_apply_apply]
    exact (oldAtom_kind source edges old).symm
  survivingEdgeForm_map := by
    intro edge
    obtain ⟨old, rfl⟩ := (retainedEdges source edges differentLines).surjective edge
    change source.incidence.edgeForm (collapseEdge source edges (lowerEdge source edges old.1)) =
      (raw source edges).edgeForm (lowerEdge source edges old.1)
    rw [collapseEdge_lower]
    exact (unselected_form source edges old.1 old.2.1 old.2.2).symm
  firstReplacementForm := original_splice_form source edges path full 0
  secondReplacementForm := original_splice_form source edges path full 1
  portAtom_map := by
    intro port
    obtain ⟨old, rfl⟩ := (retainedPorts source edges differentLines).surjective port
    simp only [Equiv.symm_apply_apply]
    apply (retainedAtoms source edges differentLines).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (oldPort_atom source edges old).symm
  portSide_map := by
    intro port
    obtain ⟨old, rfl⟩ := (retainedPorts source edges differentLines).surjective port
    simp only [Equiv.symm_apply_apply]
    exact (oldPort_side source edges old).symm
  portEdge_map := by
    intro port
    obtain ⟨old, rfl⟩ := (retainedPorts source edges differentLines).surjective port
    simp only [Equiv.symm_apply_apply]
    exact (oldPort_edge_readback source edges old).symm
  lineOfEdge_map := collapseEdge_owner source edges


section Factory

variable (sourceWellFormed : source.WellFormed) (full : source.IsFull)
  (linkFree : source.incidence.linkCount = 0)
  (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
  (different : edges 0 ≠ edges 1)
  (times : Definition73RealAtomTimes source.incidence) (q : ℝ≥0)
  (order : ∀ parent child, source.incidence.Parent parent child → times child < times parent)
  (cells : ∀ i, q ∈ definition73EdgeTimeCell times (edges i))
  (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
    (q : ℝ) < times atom)

/-- A genuine forward O-creation from the same original M. Every target
well-formedness field, finite quotient, incidence map and endpoint transport
is produced here. Distinct lines come from the original common cells. -/
def creation : OCreation source (data source edges linkFree) := by
  let differentLines := lines_ne_of_distinct_common_cells
    sourceWellFormed.linePathWellFormed order different cells
  let rawDeletion := reverseRaw source edges sourceWellFormed.linePathWellFormed full differentLines
  let bottom := bottomEndEquiv source edges sourceWellFormed.linePathWellFormed different
  let top := topEndEquiv source edges sourceWellFormed.linePathWellFormed different
  refine {
    sourceWellFormed := wellFormed source edges sourceWellFormed linkFree singleLayer
      different times q order cells upperStrict
    targetWellFormed := sourceWellFormed
    site := site source edges differentLines
    firstReplacement := edges 0
    secondReplacement := edges 1
    replacements_ne := different
    edgeMap := collapseEdge source edges
    edgeMap_first_lower := collapseEdge_lower source edges (edges 0)
    edgeMap_first_upper := collapseEdge_upper source edges 0
    edgeMap_second_lower := collapseEdge_lower source edges (edges 1)
    edgeMap_second_upper := collapseEdge_upper source edges 1
    edgeMap_surjective := collapseEdge_surjective source edges
    edgeMap_eq_iff := collapse_eq_iff source edges differentLines
    atomEquiv := rawDeletion.atomEquiv
    survivingEdgeEquiv := rawDeletion.survivingEdgeEquiv
    survivingEdgeEquiv_coe := rawDeletion.survivingEdgeEquiv_coe
    portEquiv := rawDeletion.portEquiv
    lineEquiv := Equiv.refl _
    linkEquiv := Equiv.refl _
    atomKind_map := rawDeletion.atomKind_map
    survivingEdgeForm_map := rawDeletion.survivingEdgeForm_map
    firstReplacementForm := rawDeletion.firstReplacementForm
    secondReplacementForm := rawDeletion.secondReplacementForm
    portAtom_map := rawDeletion.portAtom_map
    portSide_map := rawDeletion.portSide_map
    portEdge_map := rawDeletion.portEdge_map
    lineOfEdge_map := collapseEdge_owner source edges
    bounds_eq := rfl
    atomLayer_map := ?_
    startLayer_map := ?_
    finishLayer_map := ?_
    bottomEndEquiv := bottom.symm
    bottomEndEquiv_edge := ?_
    topEndEquiv := top.symm
    topEndEquiv_edge := ?_
    linkEnds_map := ?_
    sameMaximalOvSegment_iff := rawDeletion.sameMaximalOvSegment_map_iff
  }
  · intro atom
    obtain ⟨old, rfl⟩ := (retainedAtoms source edges differentLines).surjective atom
    change source.layers.atomLayer
        ((retainedAtoms source edges differentLines).symm
          ((retainedAtoms source edges differentLines) old)) =
      AtomLayer.cast rfl
        ((data source edges linkFree).layers.atomLayer (oldAtom source edges old))
    rw [Equiv.symm_apply_apply, AtomLayer.cast_rfl]
    exact (data_oldAtom_layer source edges linkFree old).symm
  · intro line
    exact (AtomLayer.cast_rfl (source.layers.startLayer line)).symm
  · intro line
    exact (FinishLayer.cast_rfl (source.layers.finishLayer line)).symm
  · intro endEdge
    change (raw source edges).BottomEnd at endEdge
    change (bottom.symm endEdge).1 = collapseEdge source edges endEdge.1
    obtain ⟨old, rfl⟩ := bottom.surjective endEdge
    rw [Equiv.symm_apply_apply]
    change old.1 = collapseEdge source edges (lowerEdge source edges old.1)
    exact (collapseEdge_lower source edges old.1).symm
  · intro endEdge
    change (raw source edges).TopEnd at endEdge
    change (top.symm endEdge).1 = collapseEdge source edges endEdge.1
    obtain ⟨old, rfl⟩ := top.surjective endEdge
    rw [Equiv.symm_apply_apply]
    change old.1 = collapseEdge source edges (liftedUpper source edges old.1)
    exact (collapseEdge_liftedUpper source edges old.1).symm
  · intro link
    exact (noLink source edges linkFree link).elim

@[simp] theorem creation_inserted :
    (creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).site.atom = insertedAtom source edges := rfl

@[simp] theorem creation_first_selected :
    (creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).firstReplacement = edges 0 := rfl

@[simp] theorem creation_second_selected :
    (creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).secondReplacement = edges 1 := rfl

@[simp] theorem creation_line (line : source.incidence.Line) :
    (creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).lineEquiv line = line := rfl

/-- The actual inserted contact clock survives the true creation certificate. -/
theorem creation_clock_readback :
    extendedTimes source edges times q
      (creation source edges sourceWellFormed full linkFree singleLayer different times q
        order cells upperStrict).site.atom = (q : ℝ) := by
  rw [creation_inserted, extendedTimes_inserted]

/-- The same original physical labeling is carried by the actually produced
well-formed expanded molecule. -/
def labeledTarget (labels : LineLabeling source.incidence ℕ) : LabeledMolecule where
  data := data source edges linkFree
  wellFormed := wellFormed source edges sourceWellFormed linkFree singleLayer different
    times q order cells upperStrict
  labels := labeling source edges labels

/-- Actual label-preserving creation into that target; labels are read on
the identical line carrier, including every root. -/
def labeledCreation (labels : LineLabeling source.incidence ℕ) :
    LabeledOCreation ⟨source, sourceWellFormed, labels⟩
      (labeledTarget source edges sourceWellFormed linkFree singleLayer different times q
        order cells upperStrict labels) where
  creation := creation source edges sourceWellFormed full linkFree singleLayer different times q
    order cells upperStrict
  labels_eq := by
    ext line
    rfl

include full in
/-- This is the real Definition 3.20 error family from the original T
representative and the produced O-creation. It allows same-C-cluster
selection; no target-forest or residual-majorant premise occurs. -/
theorem exactTError {parameters : MoleculeData.Definition320TParameters}
    (labels : LineLabeling source.incidence ℕ)
    (sourceIsT : MoleculeData.ExactIsTRepresentative parameters
      ⟨source, sourceWellFormed, labels⟩) :
    MoleculeData.ExactIsTErrorRepresentative parameters
      (labeledTarget source edges sourceWellFormed linkFree singleLayer different times q
        order cells upperStrict labels) :=
  MoleculeData.exactIsTErrorRepresentative_of_creation sourceIsT
    (labeledCreation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict labels)


/-- Every retained atom of the actual certificate reads its original clock. -/
theorem creation_retained_clock
    (atom : RetainedODeletionAtom
      (creation source edges sourceWellFormed full linkFree singleLayer different times q
        order cells upperStrict).site) :
    extendedTimes source edges times q atom.1 =
      times ((creation source edges sourceWellFormed full linkFree singleLayer different times q
        order cells upperStrict).atomEquiv atom) := by
  let differentLines := lines_ne_of_distinct_common_cells
    sourceWellFormed.linePathWellFormed order different cells
  change RetainedODeletionAtom (site source edges differentLines) at atom
  change extendedTimes source edges times q atom.1 =
    times ((retainedAtoms source edges differentLines).symm atom)
  obtain ⟨old, rfl⟩ := (retainedAtoms source edges differentLines).surjective atom
  change extendedTimes source edges times q (oldAtom source edges old) =
    times ((retainedAtoms source edges differentLines).symm
      ((retainedAtoms source edges differentLines) old))
  rw [Equiv.symm_apply_apply, extendedTimes_old]

/-- Bottom phases are read through the true certificate's original-end
bijection, including a selected former empty line. -/
theorem creation_bottom_phase {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d)
    (endEdge : (raw source edges).BottomEnd) :
    extendedPhases source edges phases endEdge.1 =
      phases ((creation source edges sourceWellFormed full linkFree singleLayer different times q
        order cells upperStrict).bottomEndEquiv endEdge).1 := by
  change phases (collapseEdge source edges endEdge.1) =
    phases ((creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).bottomEndEquiv endEdge).1
  exact congrArg phases
    ((creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).bottomEndEquiv_edge endEdge).symm

/-- Top phases use the same original-end reader. In particular the existing
root-output transport consumes this actual certificate directly. -/
theorem creation_top_phase {d : ℕ}
    (phases : source.incidence.Edge → Boltzmann.PhasePoint d)
    (endEdge : (raw source edges).TopEnd) :
    extendedPhases source edges phases endEdge.1 =
      phases ((creation source edges sourceWellFormed full linkFree singleLayer different times q
        order cells upperStrict).topEndEquiv endEdge).1 := by
  change phases (collapseEdge source edges endEdge.1) =
    phases ((creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).topEndEquiv endEdge).1
  exact congrArg phases
    ((creation source edges sourceWellFormed full linkFree singleLayer different times q
      order cells upperStrict).topEndEquiv_edge endEdge).symm

end Factory

end
end Boltzmann.Molecule.ActualContactOInsertion
