module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputGoodHistory

/-!
# Physical GoodFour witnesses pass to the same original free replay

Keep each witness of Definition 9.4(3e): the singleton, the two distinct
local ends or the prior piece and port, the nonseriality restriction, and
the physical phase inequality or inherited link. Complete piece forms,
literal history and the convex physical reader preserve these witnesses
under the original D. No new splitting data or execution is selected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A GoodFour witness on the actual physical free output remains good
in its literal original replay, including all five printed alternatives. -/
theorem p1218_actual_free_goodFour_original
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
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ B : Finset free.incidence.Atom, free.incidence.GoodFour V B nativeD →
      data.incidence.GoodFour (Finset.univ \ E) (B.image decode) D := by
  intro free atoms decode V nativeD B good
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
        (p1218_actual_output_splittingData_prior data wf A true D).2 B earlier q prior, close⟩)
    · obtain ⟨p, q, first, last, different, condition, close⟩ := position
      change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at close
      rw [positions p, positions q] at close
      exact Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition, close⟩))
    · obtain ⟨p, q, first, last, different, condition, linked⟩ := link
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨port p, port q, ends n p first, ends n q last,
        distinct p q first last different, nonserial p q condition,
        p1218_actual_output_splittingData_initialLink_ports data wf A true D p q linked⟩)))
    · obtain ⟨p, ending, earlier, q, prior, linked⟩ := priorLink
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨port p, freeEnds p ending, decode earlier, port q,
        (p1218_actual_output_splittingData_prior data wf A true D).2 B earlier q prior,
        p1218_actual_output_splittingData_initialLink_ports data wf A true D p q linked⟩)))

end Boltzmann.Molecule.RawIncidence
