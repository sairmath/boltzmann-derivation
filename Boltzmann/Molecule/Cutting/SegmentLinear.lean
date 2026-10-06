module

public import Boltzmann.Molecule.Cutting.CutRegular
public import Boltzmann.Molecule.EdgeOrder

/-!
# The linear structure of a maximal ov-segment

Definition 8.3(2) treats a maximal ov-segment `σ` as a linearly ordered chain:
it speaks of "the highest and lowest atoms of `σ`" and of "the atoms in `A ∩ σ`
(ordered high to low)".  This module proves the facts that make that reading
correct, from the certificates already available in the project.

* `serialAt_unique_of_same_line`: at one atom, one particle line has at most one
  serial passage.  The nodup traversal of a certified line supplies this.
* `port_eq_of_same_atom_side_line`: an atom carries at most one port for each
  pair (side, particle line).  Since all edges of one maximal ov-segment share
  a particle line, an atom carries at most one bottom port and at most one top
  port on a given maximal ov-segment.
* `reflTransGen_oSerialNext_total`: two edges of one maximal ov-segment are
  comparable in the bottom-to-top serial order.  Left and right uniqueness of
  serial passage make the unoriented class a chain.
* `not_both_sides_on_segment_of_cAtom`: a C-atom never carries both a bottom
  and a top port of the same maximal ov-segment.  This is the statement that
  the endpoints `n+` and `n−` of `σ` are distinct atoms, so the "highest" and
  "lowest" language of Definition 8.3(2) is unambiguous.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## One serial passage per line at each atom -/

/-- At one atom, one particle line admits at most one serial passage. -/
theorem serialAt_unique_of_same_line (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom} {l₁ u₁ l₂ u₂ : M.Edge}
    (h₁ : M.SerialAt atom l₁ u₁) (h₂ : M.SerialAt atom l₂ u₂)
    (hline : M.lineOfEdge l₁ = M.lineOfEdge l₂) : l₁ = l₂ ∧ u₁ = u₂ := by
  classical
  let line : M.Line := M.lineOfEdge l₁
  have hline₁ : M.lineOfEdge l₁ = line := rfl
  have hline₂ : M.lineOfEdge l₂ = line := hline.symm
  have hu₁ : M.lineOfEdge u₁ = line := h₁.2.2.symm
  have hu₂ : M.lineOfEdge u₂ = line := h₂.2.2.symm.trans hline₂
  have hbottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hmem : l₁ ∈ M.edgesOfLine line := (M.mem_edgesOfLine line l₁).mpr rfl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty] at hmem
    have heq : l₁ = (hpath.lineEnds.bottomEndOf line).1 := by simpa using hmem
    have hincidence := h₁.1
    rw [heq] at hincidence
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .bottom hincidence
  obtain ⟨htop, start, walk, _, hnodupAtoms, hedges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line hbottom
  have t₁ := hpath.mem_transitions_of_serialAt line hbottom htop walk
    hnodupAtoms hedges hline₁ hu₁ h₁
  have t₂ := hpath.mem_transitions_of_serialAt line hbottom htop walk
    hnodupAtoms hedges hline₂ hu₂ h₂
  exact walk.edges_eq_of_mem_transitions_of_same_atom hnodupAtoms t₁ t₂

/-- An atom carries at most one port for each pair of a local side and a
particle line. -/
theorem port_eq_of_same_atom_side_line (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {p q : M.Port}
    (hatom : M.portAtom p = M.portAtom q) (hside : M.portSide p = M.portSide q)
    (hline : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q)) :
    p = q := by
  classical
  have hedge : M.portEdge p = M.portEdge q := by
    cases hsp : M.portSide p with
    | bottom =>
        have hsq : M.portSide q = .bottom := hside ▸ hsp
        have hip : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hsp, rfl⟩
        have hiq : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge q) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hatom.symm, hsq, rfl⟩
        obtain ⟨up, hup⟩ := M.exists_serialAt_upper hpath hip
        obtain ⟨uq, huq⟩ := M.exists_serialAt_upper hpath hiq
        exact (M.serialAt_unique_of_same_line hpath hup huq hline).1
    | top =>
        have hsq : M.portSide q = .top := hside ▸ hsp
        have hip : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hsp, rfl⟩
        have hiq : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge q) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hatom.symm, hsq, rfl⟩
        obtain ⟨lp, hlp⟩ := M.exists_serialAt_lower hpath hip
        obtain ⟨lq, hlq⟩ := M.exists_serialAt_lower hpath hiq
        have hlineLower : M.lineOfEdge lp = M.lineOfEdge lq :=
          (hlp.2.2.trans hline).trans hlq.2.2.symm
        exact (M.serialAt_unique_of_same_line hpath hlp hlq hlineLower).2
  have := M.portEdge_injOn_portsAtAtom hpath hacyclic (M.portAtom p)
    (by simp) (by simp [hatom.symm]) hedge
  exact this

/-! ## Comparability inside a maximal ov-segment -/

/-- Two edges of one maximal ov-segment are comparable in the bottom-to-top
serial order.  This is the linearity that Definition 8.3(2) presupposes. -/
theorem reflTransGen_oSerialNext_total (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e f : M.Edge}
    (h : M.SameMaximalOvSegment e f) :
    Relation.ReflTransGen M.OSerialNext e f ∨
      Relation.ReflTransGen M.OSerialNext f e := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rename_i b c _
      rcases ih with hforward | hbackward
      · rcases hstep with hbc | hcb
        · exact Or.inl (hforward.tail hbc)
        · rcases Relation.ReflTransGen.cases_tail hforward with hEq | ⟨b', hb', hstep'⟩
          · subst hEq
            exact Or.inr (Relation.ReflTransGen.single hcb)
          · have hb'c : b' = c := hpath.oSerialNext_left_unique hstep' hcb
            subst hb'c
            exact Or.inl hb'
      · rcases hstep with hbc | hcb
        · rcases Relation.ReflTransGen.cases_head hbackward with hEq | ⟨b'', hstep'', hb''⟩
          · rw [hEq] at hbc
            exact Or.inl (Relation.ReflTransGen.single hbc)
          · have hb''c : b'' = c := hpath.oSerialNext_right_unique hstep'' hbc
            subst hb''c
            exact Or.inr hb''
        · exact Or.inr (Relation.ReflTransGen.head hcb hbackward)

/-- A nontrivial serial chain is a strict step of the bottom-to-top edge
order. -/
theorem edgePrecedes_of_reflTransGen_oSerialNext (M : RawIncidence)
    {e f : M.Edge} (h : Relation.ReflTransGen M.OSerialNext e f) (hne : e ≠ f) :
    M.EdgePrecedes e f := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with hEq | htrans
  · exact absurd hEq.symm hne
  · exact Relation.TransGen.mono
      (fun _ _ hstep => ⟨hstep.choose, hstep.choose_spec.2⟩) _ _ htrans

/-! ## The endpoints of a maximal ov-segment are distinct atoms -/

/-- A C-atom never carries both a bottom port and a top port of one maximal
ov-segment: the highest atom `n+` and the lowest atom `n−` of Definition 8.3(2)
are genuinely different atoms. -/
theorem not_both_sides_on_segment_of_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {p q : M.Port}
    (hatom : M.portAtom p = M.portAtom q)
    (hC : M.atomKind (M.portAtom p) = .C)
    (hp : M.portSide p = .bottom) (hq : M.portSide q = .top)
    (hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) : False := by
  classical
  -- `portEdge q` sits above the atom and `portEdge p` below it, so they are
  -- serial at a C-atom
  have hserial : M.SerialAt (M.portAtom p) (M.portEdge p) (M.portEdge q) := by
    refine ⟨(M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hatom.symm, hq, rfl⟩, ?_⟩
    exact M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  have hne : M.portEdge p ≠ M.portEdge q := by
    intro hEq
    have : p = q := M.portEdge_injOn_portsAtAtom hpath hacyclic (M.portAtom p)
      (by simp) (by simp [hatom.symm]) hEq
    rw [this, hq] at hp
    exact Side.noConfusion hp
  have hup : M.EdgePrecedes (M.portEdge p) (M.portEdge q) :=
    Relation.TransGen.single ⟨M.portAtom p, hserial⟩
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hforward | hbackward
  · -- an ov-chain from `portEdge p` upwards must start at an O-atom
    rcases Relation.ReflTransGen.cases_head hforward with hEq | ⟨g, hstep, _⟩
    · exact hne hEq
    · obtain ⟨o, hO, hs⟩ := hstep
      have : o = M.portAtom p :=
        hpath.eq_atom_of_edgeAtAtomOnSide hs.1 hserial.1
      rw [this, hC] at hO
      exact AtomKind.noConfusion hO
  · exact hpath.edgePrecedes_asymm hup
      (M.edgePrecedes_of_reflTransGen_oSerialNext hbackward hne.symm)

end RawIncidence

end Boltzmann.Molecule
