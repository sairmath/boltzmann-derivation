module

public import Boltzmann.Estimates.Prop1217ActualFreeReplayHistory
public import Boltzmann.Estimates.Prop1217Remark102ActualNearFreeCount

/-!
# Remark 10.2 singleton goodness survives actual free-band replay

Preserve every GoodThree and GoodFour alternative, including both O-port
nonseriality conditions, original phases, and actual earlier-piece history.
Replacement links are separate relation parameters with a literal port
reader; original D.initialLink is never modified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Every physical actual-output GoodThree witness remains a witness for
its literal original piece under the same D. -/
theorem q1217_actual_free_remark102_goodThree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    let nativeBase := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally)
      (T : data.incidence.proposition1217Tally)
      (tail : List (Finset data.incidence.Atom × Finset data.incidence.Atom)),
      T.steps = nativeT.steps.map
        (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ++ tail →
      let nativeD := q1217_actual_tally_splittingData nativeBase nativeT
      let originalD := q1217_actual_tally_splittingData D T
      ∀ (links : free.incidence.Edge → free.incidence.Edge → Prop)
        (originalLinks : data.incidence.Edge → data.incidence.Edge → Prop),
        (∀ p q : free.incidence.Port,
          links (free.incidence.portEdge p) (free.incidence.portEdge q) →
          originalLinks
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val)
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true q).val)) →
        ∀ B : Finset free.incidence.Atom,
          q1217Remark102GoodThree free.incidence V B nativeD links →
          q1217Remark102GoodThree data.incidence (Finset.univ \ E) (B.image decode)
            originalD originalLinks := by
  intro free atoms decode V nativeBase nativeT T tail steps nativeD originalD links originalLinks linkReads B good
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let port := fun p : free.incidence.Port => (ports p).val
  obtain ⟨kinds, owner, _, _, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have phase (p : free.incidence.Port) :
      (nativeD.x (free.incidence.portEdge p), nativeD.v (free.incidence.portEdge p)) =
        (D.x (M.portEdge (port p)), D.v (M.portEdge (port p))) :=
    (p1218_actual_output_splittingData_phase data wf A true D (free.incidence.portEdge p)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) p)
  have positions (p : free.incidence.Port) :
      nativeD.x (free.incidence.portEdge p) = D.x (M.portEdge (port p)) := congrArg Prod.fst (phase p)
  have velocities (p : free.incidence.Port) :
      nativeD.v (free.incidence.portEdge p) = D.v (M.portEdge (port p)) := congrArg Prod.snd (phase p)
  have ends (n : free.incidence.Atom) (p : free.incidence.Port)
      (ending : free.incidence.PieceEndAt V B n p) :
      M.PieceEndAt (Finset.univ \ E) (B.image decode) (decode n) (port p) := by
    refine ⟨(owner p).trans (congrArg decode ending.1), ?_⟩
    exact fun bond => ending.2 ((p1218_actual_free_piece_bond_iff data wf A E inside B p).mpr bond)
  obtain ⟨n, singleton, degree, pFixed, fixed, alternative⟩ := good
  have member : n ∈ B := by rw [singleton]; simp
  have freeEnds (p : free.incidence.Port) (ending : free.incidence.PieceFreeEndAt V B n p) :
      M.PieceFreeEndAt (Finset.univ \ E) (B.image decode) (decode n) (port p) := by
    refine ⟨(owner p).trans (congrArg decode ending.1), ?_⟩
    exact (p1218_actual_free_piece_portForm data wf regular A E inside B p
      (ending.1 ▸ member)).symm.trans ending.2
  have originalFixed : M.PieceFixedEndAt (Finset.univ \ E) (B.image decode) (decode n) (port pFixed) := by
    refine ⟨(owner pFixed).trans (congrArg decode fixed.1), ?_⟩
    exact (p1218_actual_free_piece_portForm data wf regular A E inside B pFixed
      (fixed.1 ▸ member)).symm.trans fixed.2
  have nonserial (p q : free.incidence.Port)
      (condition : free.incidence.atomKind n = .O → ¬ free.incidence.SerialPortsAt p q) :
      M.atomKind (decode n) = .O → ¬ M.SerialPortsAt (port p) (port q) := by
    intro kind relation
    exact condition ((kinds n).trans kind) ((serial p q).mpr relation)
  have distinct (p q : free.incidence.Port)
      (first : free.incidence.PieceEndAt V B n p) (last : free.incidence.PieceEndAt V B n q)
      (different : free.incidence.portEdge p ≠ free.incidence.portEdge q) :
      M.portEdge (port p) ≠ M.portEdge (port q) :=
    p1218_actual_free_port_edges_distinct data wf A p q (first.1.trans last.1.symm) different
  have originalDegree : M.pieceDegree (Finset.univ \ E) (B.image decode) (decode n) = 3 := by
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨n, member, rfl⟩)]
    rw [free.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) member] at degree
    exact (p1218_actual_free_output_degree_sdiff data wf A E inside n).symm.trans degree
  refine ⟨decode n, ?_, originalDegree, port pFixed, originalFixed, ?_⟩
  · rw [singleton, Finset.image_singleton]
  · rcases alternative with time | velocity | priorPosition | position | link | priorLink
    · obtain ⟨earlier, prior, close⟩ := time
      exact Or.inl ⟨decode earlier,
        (q1217_actual_free_replay_prior data wf regular A D nativeT T tail steps).1 B earlier prior, close⟩
    · obtain ⟨p, q, first, last, different, condition, close⟩ := velocity
      change dist (nativeD.v _) (nativeD.v _) ≤ D.epsUpsilon at close
      rw [velocities p, velocities q] at close
      exact Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition, close⟩)
    · obtain ⟨p, ending, earlier, q, prior, condition, close⟩ := priorPosition
      change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at close
      rw [positions p, positions q] at close
      exact Or.inr (Or.inr (Or.inl ⟨port p, freeEnds p ending, decode earlier, port q,
        (q1217_actual_free_replay_prior data wf regular A D nativeT T tail steps).2 B earlier q prior,
        fun kind => ⟨nonserial p pFixed (fun h => (condition h).1) kind,
          nonserial q pFixed (fun h => (condition h).2) kind⟩, close⟩))
    · obtain ⟨p, q, first, last, different, condition, close⟩ := position
      change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at close
      rw [positions p, positions q] at close
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition, close⟩)))
    · obtain ⟨p, q, first, last, different, condition, linked⟩ := link
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition,
        linkReads p q linked⟩))))
    · obtain ⟨p, ending, earlier, q, prior, condition, linked⟩ := priorLink
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨port p, freeEnds p ending, decode earlier, port q,
        (q1217_actual_free_replay_prior data wf regular A D nativeT T tail steps).2 B earlier q prior,
        fun kind => ⟨nonserial p pFixed (fun h => (condition h).1) kind,
          nonserial q pFixed (fun h => (condition h).2) kind⟩,
        linkReads p q linked⟩))))

/-- A GoodFour witness on the actual physical free output remains good
in its literal original replay, including all five printed alternatives. -/
theorem q1217_actual_free_remark102_goodFour
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    let nativeBase := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally)
      (T : data.incidence.proposition1217Tally)
      (tail : List (Finset data.incidence.Atom × Finset data.incidence.Atom)),
      T.steps = nativeT.steps.map
        (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ++ tail →
      let nativeD := q1217_actual_tally_splittingData nativeBase nativeT
      let originalD := q1217_actual_tally_splittingData D T
      ∀ (links : free.incidence.Edge → free.incidence.Edge → Prop)
        (originalLinks : data.incidence.Edge → data.incidence.Edge → Prop),
        (∀ p q : free.incidence.Port,
          links (free.incidence.portEdge p) (free.incidence.portEdge q) →
          originalLinks
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val)
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true q).val)) →
        ∀ B : Finset free.incidence.Atom,
          q1217Remark102GoodFour free.incidence V B nativeD links →
          q1217Remark102GoodFour data.incidence (Finset.univ \ E) (B.image decode)
            originalD originalLinks := by
  intro free atoms decode V nativeBase nativeT T tail steps nativeD originalD links originalLinks linkReads B good
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let port := fun p : free.incidence.Port => (ports p).val
  obtain ⟨kinds, owner, _, _, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have phase (p : free.incidence.Port) :
      (nativeD.x (free.incidence.portEdge p), nativeD.v (free.incidence.portEdge p)) =
        (D.x (M.portEdge (port p)), D.v (M.portEdge (port p))) :=
    (p1218_actual_output_splittingData_phase data wf A true D (free.incidence.portEdge p)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) p)
  have positions (p : free.incidence.Port) :
      nativeD.x (free.incidence.portEdge p) = D.x (M.portEdge (port p)) := congrArg Prod.fst (phase p)
  have velocities (p : free.incidence.Port) :
      nativeD.v (free.incidence.portEdge p) = D.v (M.portEdge (port p)) := congrArg Prod.snd (phase p)
  have ends (n : free.incidence.Atom) (p : free.incidence.Port)
      (ending : free.incidence.PieceEndAt V B n p) :
      M.PieceEndAt (Finset.univ \ E) (B.image decode) (decode n) (port p) := by
    refine ⟨(owner p).trans (congrArg decode ending.1), ?_⟩
    exact fun bond => ending.2 ((p1218_actual_free_piece_bond_iff data wf A E inside B p).mpr bond)
  obtain ⟨n, singleton, degree, alternative⟩ := good
  have member : n ∈ B := by rw [singleton]; simp
  have freeEnds (p : free.incidence.Port) (ending : free.incidence.PieceFreeEndAt V B n p) :
      M.PieceFreeEndAt (Finset.univ \ E) (B.image decode) (decode n) (port p) := by
    refine ⟨(owner p).trans (congrArg decode ending.1), ?_⟩
    exact (p1218_actual_free_piece_portForm data wf regular A E inside B p
      (ending.1 ▸ member)).symm.trans ending.2
  have nonserial (p q : free.incidence.Port)
      (condition : free.incidence.atomKind n = .O → ¬ free.incidence.SerialPortsAt p q) :
      M.atomKind (decode n) = .O → ¬ M.SerialPortsAt (port p) (port q) := by
    intro kind relation
    exact condition ((kinds n).trans kind) ((serial p q).mpr relation)
  have distinct (p q : free.incidence.Port)
      (first : free.incidence.PieceEndAt V B n p) (last : free.incidence.PieceEndAt V B n q)
      (different : free.incidence.portEdge p ≠ free.incidence.portEdge q) :
      M.portEdge (port p) ≠ M.portEdge (port q) :=
    p1218_actual_free_port_edges_distinct data wf A p q (first.1.trans last.1.symm) different
  have originalDegree : M.pieceDegree (Finset.univ \ E) (B.image decode) (decode n) = 4 := by
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨n, member, rfl⟩)]
    rw [free.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) member] at degree
    exact (p1218_actual_free_output_degree_sdiff data wf A E inside n).symm.trans degree
  refine ⟨decode n, ?_, originalDegree, ?_⟩
  · rw [singleton, Finset.image_singleton]
  · rcases alternative with velocity | priorPosition | position | link | priorLink
    · obtain ⟨p, q, first, last, different, condition, close⟩ := velocity
      change dist (nativeD.v _) (nativeD.v _) ≤ D.epsUpsilon at close
      rw [velocities p, velocities q] at close
      exact Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition, close⟩
    · obtain ⟨p, ending, earlier, q, prior, close⟩ := priorPosition
      change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at close
      rw [positions p, positions q] at close
      exact Or.inr (Or.inl ⟨port p, freeEnds p ending, decode earlier, port q,
        (q1217_actual_free_replay_prior data wf regular A D nativeT T tail steps).2 B earlier q prior, close⟩)
    · obtain ⟨p, q, first, last, different, condition, close⟩ := position
      change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at close
      rw [positions p, positions q] at close
      exact Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition, close⟩))
    · obtain ⟨p, q, first, last, different, condition, linked⟩ := link
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition,
        linkReads p q linked⟩)))
    · obtain ⟨p, ending, earlier, q, prior, linked⟩ := priorLink
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨port p, freeEnds p ending, decode earlier, port q,
        (q1217_actual_free_replay_prior data wf regular A D nativeT T tail steps).2 B earlier q prior,
        linkReads p q linked⟩)))


end Boltzmann.HardSphere
