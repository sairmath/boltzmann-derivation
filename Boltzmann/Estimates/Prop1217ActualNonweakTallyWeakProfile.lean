module

public import Boltzmann.Estimates.Prop1217ActualGoodEventMeasurability
public import Boltzmann.Molecule.Cutting.Lemma126
public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds

/-!
# Literal weak-event cells for one actual nonweak tally

An atom slot records the original weak-atom event. A port slot records
whether its own atom forms a weak pair with an atom seen by that port.
On mixed C/O incidence a port sees at most one C-atom: comparability of
its O-serial chains forces a different C endpoint to be an O endpoint.
Thus one atom bit and four port bits per atom record every weak atom
and every weak pair, in exactly 32^atomCount encoded cases.

The classifier changes no molecule or physical metadata. A single
reference tally's actual ThirtyThreeB exclusions transfer to its entire
cell after attaching that SAME tally's literal history. No tally is
selected here, and no source, integral or final budget is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Mixed C/O uniqueness: only the two seen endpoints must be C-atoms.
All intermediate serial passages are the actual O-serial relation. -/
theorem q1217_sees_c_atoms_unique (M : RawIncidence) (path : M.LinePathWellFormed)
    (port : M.Port) (first second : M.Atom)
    (seesFirst : M.SeesAtom port first) (seesSecond : M.SeesAtom port second)
    (firstC : M.atomKind first = .C) (secondC : M.atomKind second = .C) :
    first = second := by
  cases side : M.portSide port with
  | bottom =>
      rcases seesFirst with ⟨_, lowFirst, incidentFirst, chainFirst⟩ | ⟨top, _⟩
      swap
      · rw [side] at top
        exact absurd top (by decide)
      rcases seesSecond with ⟨_, lowSecond, incidentSecond, chainSecond⟩ | ⟨top, _⟩
      swap
      · rw [side] at top
        exact absurd top (by decide)
      rcases M.reflTransGen_oSerialNext_comparable_of_tail path chainFirst chainSecond with
        forward | backward
      · rcases Relation.ReflTransGen.cases_tail forward with rfl | ⟨_edge, _chain, passage⟩
        · exact M.eq_of_edgeAtAtomOnSide path incidentFirst incidentSecond
        · have otherKind := M.atomKind_eq_O_of_oSerialNext path passage incidentSecond
          rw [secondC] at otherKind
          exact absurd otherKind (by decide)
      · rcases Relation.ReflTransGen.cases_tail backward with rfl | ⟨_edge, _chain, passage⟩
        · exact M.eq_of_edgeAtAtomOnSide path incidentFirst incidentSecond
        · have otherKind := M.atomKind_eq_O_of_oSerialNext path passage incidentFirst
          rw [firstC] at otherKind
          exact absurd otherKind (by decide)
  | top =>
      rcases seesFirst with ⟨bottom, _⟩ | ⟨_, highFirst, incidentFirst, chainFirst⟩
      · rw [side] at bottom
        exact absurd bottom (by decide)
      rcases seesSecond with ⟨bottom, _⟩ | ⟨_, highSecond, incidentSecond, chainSecond⟩
      · rw [side] at bottom
        exact absurd bottom (by decide)
      rcases M.reflTransGen_oSerialNext_comparable_of_head path chainFirst chainSecond with
        forward | backward
      · rcases Relation.ReflTransGen.cases_head forward with rfl | ⟨_edge, passage, _chain⟩
        · exact M.eq_of_edgeAtAtomOnSide path incidentFirst incidentSecond
        · have otherKind := M.atomKind_eq_O_of_oSerialNext' path passage incidentFirst
          rw [firstC] at otherKind
          exact absurd otherKind (by decide)
      · rcases Relation.ReflTransGen.cases_head backward with rfl | ⟨_edge, passage, _chain⟩
        · exact M.eq_of_edgeAtAtomOnSide path incidentFirst incidentSecond
        · have otherKind := M.atomKind_eq_O_of_oSerialNext' path passage incidentSecond
          rw [secondC] at otherKind
          exact absurd otherKind (by decide)

private def weakPortEvent {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (port : M.Port) : Prop :=
  ∃ atom : M.Atom, M.SeesAtom port atom ∧
    M.definition1216WeaklyDegeneratePair D (M.portAtom port) atom

private def weakAtomMarks {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) :
    Finset M.Atom :=
  Finset.univ.filter fun atom => M.definition1216WeaklyDegenerateAtom D atom

private def weakPortMarks {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) :
    Finset M.Port :=
  Finset.univ.filter fun port => weakPortEvent D port

private theorem mem_weakAtomMarks {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (atom : M.Atom) :
    atom ∈ weakAtomMarks D ↔ M.definition1216WeaklyDegenerateAtom D atom := by
  simp only [weakAtomMarks, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_weakPortMarks {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (port : M.Port) :
    port ∈ weakPortMarks D ↔ weakPortEvent D port := by
  simp only [weakPortMarks, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem ovparent_seen_port (M : RawIncidence) (first second : M.Atom)
    (parent : M.OvParent first second) :
    ∃ port : M.Port, M.portAtom port = first ∧ M.SeesAtom port second := by
  obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := parent
  obtain ⟨port, owner, side, atEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp upperAt
  refine ⟨port, owner, Or.inl ⟨side, lower, lowerAt, ?_⟩⟩
  rw [atEdge]
  exact chain

private theorem weak_at_seen_port_iff (M : RawIncidence) (path : M.LinePathWellFormed)
    {d : ℕ} (D : M.SplittingData d) (port : M.Port) (atom : M.Atom)
    (sees : M.SeesAtom port atom) (kind : M.atomKind atom = .C) :
    weakPortEvent D port ↔ M.definition1216WeaklyDegeneratePair D (M.portAtom port) atom := by
  constructor
  · rintro ⟨other, otherSees, weak⟩
    have same := q1217_sees_c_atoms_unique M path port other atom otherSees sees
      weak.2.2.2.1 kind
    exact same ▸ weak
  · intro weak
    exact ⟨atom, sees, weak⟩

private theorem weakPair_of_same_port_marks (M : RawIncidence) (path : M.LinePathWellFormed)
    {d : ℕ} (firstData secondData : M.SplittingData d)
    (same : weakPortMarks firstData = weakPortMarks secondData)
    (first second : M.Atom)
    (weak : M.definition1216WeaklyDegeneratePair firstData first second) :
    M.definition1216WeaklyDegeneratePair secondData first second := by
  have transfer (parent child : M.Atom) (adjacent : M.OvParent parent child)
      (pair : M.definition1216WeaklyDegeneratePair firstData parent child) :
      M.definition1216WeaklyDegeneratePair secondData parent child := by
    obtain ⟨port, owner, sees⟩ := ovparent_seen_port M parent child adjacent
    have event : weakPortEvent firstData port := by
      refine ⟨child, sees, ?_⟩
      rw [owner]
      exact pair
    have selected := (mem_weakPortMarks firstData port).mpr event
    rw [same] at selected
    have next := (weak_at_seen_port_iff M path secondData port child sees pair.2.2.2.1).mp
      ((mem_weakPortMarks secondData port).mp selected)
    simpa only [owner] using next
  rcases weak.2.1 with adjacent | adjacent
  · exact transfer first second adjacent weak
  · exact M.definition1216_weaklyDegeneratePair_symm
      (transfer second first adjacent (M.definition1216_weaklyDegeneratePair_symm weak))

private theorem weak_atom_event_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (atom : M.Atom) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D state) atom} := by
  unfold definition1216WeaklyDegenerateAtom definition1216WeaklyDegenerateAtomVia
    q1217PhysicalStateData SplittingData.epsUpsilon
  measurability

private theorem weak_port_event_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (port : M.Port) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakPortEvent (q1217PhysicalStateData D state) port} := by
  unfold weakPortEvent definition1216WeaklyDegeneratePair q1217PhysicalStateData
    SplittingData.epsUpsilon
  measurability

private theorem weak_atom_marks_cell_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (selected : Finset M.Atom) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakAtomMarks (q1217PhysicalStateData D state) = selected} := by
  have description : {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakAtomMarks (q1217PhysicalStateData D state) = selected} =
      ⋂ atom : M.Atom, {state | atom ∈ selected ↔
        M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D state) atom} := by
    ext state
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, weakAtomMarks,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' (fun _ => iff_comm)
  rw [description]
  apply MeasurableSet.iInter
  intro atom
  have event := weak_atom_event_measurable D atom
  by_cases member : atom ∈ selected
  · simpa only [member, true_iff] using event
  · simp only [member, false_iff]
    exact event.compl

private theorem weak_port_marks_cell_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (selected : Finset M.Port) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakPortMarks (q1217PhysicalStateData D state) = selected} := by
  have description : {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakPortMarks (q1217PhysicalStateData D state) = selected} =
      ⋂ port : M.Port, {state | port ∈ selected ↔
        weakPortEvent (q1217PhysicalStateData D state) port} := by
    ext state
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, weakPortMarks,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' (fun _ => iff_comm)
  rw [description]
  apply MeasurableSet.iInter
  intro port
  have event := weak_port_event_measurable D port
  by_cases member : port ∈ selected
  · simpa only [member, true_iff] using event
  · simp only [member, false_iff]
    exact event.compl

/-- Literal original weak-atom and seen weak-pair marks. The five bits
per atom include O-atoms and inconsistent encoded profiles as well. -/
def q1217ActualWeakProfile {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Finset M.Atom × Finset M.Port :=
  (weakAtomMarks (q1217PhysicalStateData D state), weakPortMarks (q1217PhysicalStateData D state))

private theorem weak_profile_cell_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (selected : Finset M.Atom × Finset M.Port) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      q1217ActualWeakProfile D state = selected} := by
  have description : {state : Definition73AllEdgeRealAssociatedVariables d M |
      q1217ActualWeakProfile D state = selected} =
      {state | weakAtomMarks (q1217PhysicalStateData D state) = selected.1} ∩
      {state | weakPortMarks (q1217PhysicalStateData D state) = selected.2} := by
    ext state
    exact Prod.ext_iff
  rw [description]
  exact (weak_atom_marks_cell_measurable D selected.1).inter
    (weak_port_marks_cell_measurable D selected.2)

/-- The existing Definition 8.9 classifier, with all finite profiles
encoded by its actual subCase map. Empty cells need no selected point. -/
def q1217ActualWeakSplitting {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M) where
  numCases := Fintype.card (Finset M.Atom × Finset M.Port)
  subCase state := Fintype.equivFin _ (q1217ActualWeakProfile D state)

private theorem weak_splitting_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) : Measurable (q1217ActualWeakSplitting D).subCase := by
  apply measurable_to_countable'
  intro code
  have cell := weak_profile_cell_measurable D ((Fintype.equivFin _).symm code)
  convert cell using 1
  ext state
  exact (Fintype.equivFin _).apply_eq_iff_eq_symm_apply

private theorem weak_splitting_numCases (M : RawIncidence)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) :
    (q1217ActualWeakSplitting D).numCases = 32 ^ M.atomCount := by
  change Fintype.card (Finset M.Atom × Finset M.Port) = _
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, Identity.card, Identity.card]
  rw [M.portCount_eq_four_mul_atomCount top bottom, ← pow_add]
  have exponent : M.atomCount + 4 * M.atomCount = 5 * M.atomCount := by omega
  rw [exponent, pow_mul]
  norm_num

/-- Every literal part is Borel, and the number of encoded Definition8.9
cases is EXACTLY 32^atomCount from the genuine four-port arity. -/
theorem q1217_actual_weak_splitting_measurable_and_numCases (M : RawIncidence)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) :
    Measurable (q1217ActualWeakSplitting D).subCase ∧
      (q1217ActualWeakSplitting D).numCases = 32 ^ M.atomCount ∧
      ∀ code : Fin (q1217ActualWeakSplitting D).numCases,
        MeasurableSet {state | (q1217ActualWeakSplitting D).Part code state} :=
  ⟨weak_splitting_measurable D, weak_splitting_numCases M top bottom D,
    OriginalSplittingIntegralSemantics.measurableSet_part _ (weak_splitting_measurable D)⟩

/-- In one literal cell every original weak atom AND every original weak
pair has the same truth value. Only LinePathWellFormed is needed for the
mixed C/O seen-endpoint uniqueness; no all-C predicate is used. -/
theorem q1217_actual_weak_splitting_part_weak_iff (M : RawIncidence)
    (path : M.LinePathWellFormed) {d : ℕ} (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakSplitting D).numCases)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (firstPart : (q1217ActualWeakSplitting D).Part code first)
    (secondPart : (q1217ActualWeakSplitting D).Part code second) :
    (∀ atom : M.Atom,
      M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D first) atom ↔
        M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D second) atom) ∧
    (∀ a b : M.Atom,
      M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D first) a b ↔
        M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D second) a b) := by
  have same : q1217ActualWeakProfile D first = q1217ActualWeakProfile D second :=
    (Fintype.equivFin _).injective (firstPart.trans secondPart.symm)
  have sameAtoms := congrArg Prod.fst same
  have samePorts := congrArg Prod.snd same
  constructor
  · intro atom
    have membership := Finset.ext_iff.mp sameAtoms atom
    simpa only [q1217ActualWeakProfile, mem_weakAtomMarks] using membership
  · intro a b
    exact ⟨weakPair_of_same_port_marks M path _ _ samePorts a b,
      weakPair_of_same_port_marks M path _ _ samePorts.symm a b⟩

/-- Transfer a real reference ThirtyThreeB exclusion certificate from the
144 producer to EVERY point of this cell for the SAME actual T. Its exact
history replaces only bookkeeping; epsilon, x/v/t, links and layers are
still the original physical reader. No cell-wide certificate is input. -/
theorem q1217_actual_nonweak_tally_B_certificate_on_part (M : RawIncidence)
    (path : M.LinePathWellFormed) {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) (code : Fin (q1217ActualWeakSplitting D).numCases)
    (reference : Definition73AllEdgeRealAssociatedVariables d M)
    (referencePart : (q1217ActualWeakSplitting D).Part code reference)
    (referenceCertificate :
      ∀ sa : Finset M.Atom × Finset M.Atom, sa ∈ T.steps →
        M.PieceIsThirtyThreeB sa.1 sa.2 →
          (∀ a : M.Atom, a ∈ sa.2 →
            ¬ M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D reference) a) ∧
          (∀ a : M.Atom, a ∈ sa.2 → ∀ b : M.Atom, b ∈ sa.2 →
            ¬ M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D reference) a b)) :
    (let physical := q1217_actual_tally_splittingData D T;
      physical.eps = D.eps ∧ physical.x = D.x ∧ physical.v = D.v ∧ physical.t = D.t ∧
        physical.initialLink = D.initialLink ∧ physical.layer = D.layer) ∧
    (∀ state : Definition73AllEdgeRealAssociatedVariables d M,
      (q1217ActualWeakSplitting D).Part code state →
      ∀ sa : Finset M.Atom × Finset M.Atom, sa ∈ T.steps →
        M.PieceIsThirtyThreeB sa.1 sa.2 →
          (∀ a : M.Atom, a ∈ sa.2 →
            ¬ M.definition1216WeaklyDegenerateAtom
              (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) a) ∧
          (∀ a : M.Atom, a ∈ sa.2 → ∀ b : M.Atom, b ∈ sa.2 →
            ¬ M.definition1216WeaklyDegeneratePair
              (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) a b)) := by
  refine ⟨q1217_actual_tally_physical_readers D T, ?_⟩
  intro state statePart sa member shape
  have fixed := q1217_actual_weak_splitting_part_weak_iff M path D code
    reference state referencePart statePart
  have excluded := referenceCertificate sa member shape
  constructor
  · intro a inPiece weak
    change M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D state) a at weak
    exact excluded.1 a inPiece ((fixed.1 a).mpr weak)
  · intro a first b second weak
    change M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D state) a b at weak
    exact excluded.2 a first b second ((fixed.2 a b).mpr weak)

end
end Boltzmann.HardSphere
