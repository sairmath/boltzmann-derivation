module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Actual line-by-line assembly on normalized particle labels

Locked source: arXiv:2408.07818v3, Definition 3.1(2), (5c), Definition 7.3
and Remark 7.4(1), printed pages 25--26 and 64--67. Each nonempty line uses
a complete nodup traversal supplied by the existing line-path certificate.
The witness is chosen from that proved existential, never supplied as an
additional selector. Its starting atom is unique. Independence of the entire
chosen traversal is not asserted here. Every empty line remains present and
follows its unique empty edge by free transport.

The assembled trajectory uses the explicit normalized line equivalence and
the original all-edge virtual phases and all-real atom times. Its clock is
absolute: the actual phase at time t on edge e is freeTransport t (phases e).
The bottom readers include time zero and each line's actual layer start time;
the latter is derived from the whole strict domain and actual lifespan law.
No local-clock shift, literal-minus input replacement, layer reindexing,
admissibility, reduction certificate or physical-indicator equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A chosen EXISTING complete traversal, with the original edge/atom nodup
and exact owned-edge coverage proofs retained in its dependent carrier. -/
def definition73CertifiedLineTraversal (hpath : M.LinePathWellFormed)
    (line : M.Line)
    (hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd) :
    Σ start : M.Atom,
      {walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
          (hpath.lineEnds.topEndOf line).1 //
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧
          walk.edges.toFinset = M.edgesOfLine line} :=
  Classical.choice (by
    obtain ⟨_, start, walk, hwalk⟩ :=
      hpath.exists_traversal_of_bottom_not_emptyEnd line hnonempty
    exact ⟨⟨start, walk, hwalk⟩⟩)

/-- Any actual traversal starting at this bottom end has the chosen starting
atom, by the original same-edge/same-side incidence uniqueness. -/
theorem definition73CertifiedLineTraversal_start_eq
    (hpath : M.LinePathWellFormed) (line : M.Line)
    (hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {start : M.Atom} {top : M.Edge}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start top) :
    (hpath.definition73CertifiedLineTraversal line hnonempty).1 = start :=
  hpath.eq_atom_of_edgeAtAtomOnSide
    (hpath.definition73CertifiedLineTraversal line hnonempty).2.1.edgeAtAtomOnSide_incoming
    walk.edgeAtAtomOnSide_incoming

/-- A path for every original line, including the singleton empty-edge case. -/
def definition73LinePhasePath (hpath : M.LinePathWellFormed) (line : M.Line)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) : ℝ → PhasePoint d :=
  if hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd then
    fun query ↦ Kinetic.freeTransport query (phases (hpath.lineEnds.bottomEndOf line).1)
  else
    (hpath.definition73CertifiedLineTraversal line hempty).2.1.definition73PhasePath
      phases times

/-- Assemble the original line paths by the supplied genuine normalized
label equivalence, using the literal nonnegative-axis restriction. -/
def definition73AssembledTrajectory (hpath : M.LinePathWellFormed)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) : HardSphere.RawTrajectory d M.lineCount :=
  fun query particle ↦
    hpath.definition73LinePhasePath (labels.symm particle) phases times (query : ℝ)

/-- Normalized particle evaluation reads its actual original line. -/
theorem definition73AssembledTrajectory_line (hpath : M.LinePathWellFormed)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0) (line : M.Line) :
    hpath.definition73AssembledTrajectory labels phases times query (labels line) =
      hpath.definition73LinePhasePath line phases times (query : ℝ) := by
  simp only [definition73AssembledTrajectory, Equiv.symm_apply_apply]

/-- An empty line reads its original single edge at every real time. -/
theorem definition73LinePhasePath_of_empty (hpath : M.LinePathWellFormed)
    (line : M.Line)
    (hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ) :
    hpath.definition73LinePhasePath line phases times query =
      Kinetic.freeTransport query (phases (hpath.lineEnds.bottomEndOf line).1) := by
  simp only [definition73LinePhasePath, dite_eq_left hempty]

private theorem linePhasePath_of_le_all (hpath : M.LinePathWellFormed)
    (line : M.Line) (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ)
    (hquery : ∀ atom, query ≤ times atom) :
    hpath.definition73LinePhasePath line phases times query =
      Kinetic.freeTransport query (phases (hpath.lineEnds.bottomEndOf line).1) := by
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · exact hpath.definition73LinePhasePath_of_empty line hempty phases times query
  · simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact (hpath.definition73CertifiedLineTraversal line hempty).2.1.definition73PhasePath_of_le
      phases times (hquery _)

/-- Nonnegative original event times give the exact existing normalized
bottom configuration at physical time zero, including all empty lines. -/
theorem definition73AssembledTrajectory_zero (hpath : M.LinePathWellFormed)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (hnonnegative : ∀ atom, 0 ≤ times atom) :
    hpath.definition73AssembledTrajectory labels phases times 0 =
      definition73NormalizedBottomEndConfiguration hpath.lineEnds labels phases := by
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  rw [hpath.definition73AssembledTrajectory_line,
    definition73NormalizedBottomEndConfiguration_apply]
  simpa only [NNReal.coe_zero, Kinetic.freeTransport_zero] using
    linePhasePath_of_le_all hpath line phases times 0 hnonnegative

/-- The whole real strict domain supplies the nonnegative-time premise when
the original lowest layer is positive; it does not alter any layer bounds. -/
theorem definition73AssembledTrajectory_zero_of_realDomain
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (layers : LayerData M)
    (tau : PositiveLayerWidth) (lowestLayerPositive : 1 ≤ layers.bounds.ellLo)
    (htimes : times ∈ definition73RealAssociatedTimeDomain layers tau) :
    hpath.definition73AssembledTrajectory labels phases times 0 =
      definition73NormalizedBottomEndConfiguration hpath.lineEnds labels phases :=
  hpath.definition73AssembledTrajectory_zero labels phases times
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant
        layers tau lowestLayerPositive htimes))

/-- Each actual line start time precedes its first event by the original
lifespan and strict-layer inequalities. Its phase is the exact positive-clock
transport of that line's bottom variable, not equation (7.8)'s minus shift. -/
theorem definition73AssembledTrajectory_inputStart_of_realDomain
    {data : MoleculeData} (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (tau : PositiveLayerWidth) (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (htimes : times ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (line : data.incidence.Line) :
    wellFormed.linePathWellFormed.definition73AssembledTrajectory labels phases times
        (associatedInputStartTime lowestLayerPositive tau line) (labels line) =
      Kinetic.freeTransport (associatedInputStartTime lowestLayerPositive tau line : ℝ)
        (phases (wellFormed.lineEndWellFormed.bottomEndOf line).1) := by
  let hpath := wellFormed.linePathWellFormed
  rw [definition73AssembledTrajectory_line]
  by_cases hempty : data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · exact hpath.definition73LinePhasePath_of_empty line hempty phases times _
  · let chosen := hpath.definition73CertifiedLineTraversal line hempty
    have honLine : data.incidence.AtomOnLine chosen.1 line := by
      obtain ⟨port, hatom, _, hedge⟩ :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp
          chosen.2.1.edgeAtAtomOnSide_incoming
      exact ⟨port, hatom,
        (congrArg data.incidence.lineOfEdge hedge).trans
          (hpath.lineEnds.lineOfEdge_bottomEndOf line)⟩
    have hstartLayer := (wellFormed.atomsWithinLifespans honLine).1
    have hstartReal : (((data.layers.startLayer line).1 - 1 : ℕ) : ℝ) ≤
        ((data.layers.atomLayer chosen.1).1 : ℝ) - 1 := by
      rw [Nat.cast_sub (one_le_associatedInput_startLayer lowestLayerPositive line),
        Nat.cast_one]
      exact sub_le_sub_right (by exact_mod_cast hstartLayer) 1
    have hstartTime : (associatedInputStartTime lowestLayerPositive tau line : ℝ) ≤
        times chosen.1 := by
      have hbound := (mul_le_mul_of_nonneg_right hstartReal
        (NNReal.coe_nonneg tau.1)).trans (htimes.1 chosen.1).1.le
      simpa only [associatedInputStartTime, NNReal.coe_mul, NNReal.coe_natCast] using hbound
    change hpath.definition73LinePhasePath line phases times _ = _
    simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact chosen.2.1.definition73PhasePath_of_le phases times hstartTime

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
