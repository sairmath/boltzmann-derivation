# Explanation batch 61: second actual output ports and edges

The new proof consumes the accepted fixed-state correspondence, selected
free-cut form theorem, and intact visibility theorem. It does not change
those earlier results.

## Actual second free output

`p1218_stageFour_second_free_port_correspondence` starts with original
molecule data, its well-formedness and regularity, retained atoms `S`, and
`A ⊆ S`. It constructs the standalone fixed output of cutting `Sᶜ`, pulls
`A` back through that output's literal atom decoder, and performs the
second cut on this fixed output alone.

The theorem constructs atom and owned-port equivalences with exactly the
original `A` carrier. The atom equivalence is the composition of the two
literal output decoders. It proves atom kinds, port owners, original piece
port forms, serial pairs, literal C-port identity and side, and literal
identity on intact original segments. At broken O segments the already
proved fixed-state serial-pair exchange is retained. There is no assumption
about the desired correspondence or second output, and no new record or
oracle.

The proof compares continuation on intact segments using actual visibility
and the atom decoder's injectivity and inverse. At broken segments the
first output port is an inherited nonempty end, so its visibility is empty
and the second free cut retains its form. A private decoder lemma reads
kind, owner, form, side and serial pairing from the actual component
restriction realization.

## Atom-free edges

`p1218_stageFour_fixed_output_no_empty` proves the first fixed output has
no empty edge, including for an empty retained carrier. The edge decoder's
fixed-side membership contradicts the actual allocation of every empty
edge to the free side.

`p1218_stageFour_second_output_edges_have_ports` applies to either side
of any second cut on that first fixed output. General cutting creates no
new empty edge; consequently the second output has no empty ends and its
port-to-edge map is surjective. This rules out additional atom-free edges
which would be missed by the port correspondence. It does not infer bond
endpoint identity from port counts.

## Verification and remaining work

Both new source modules passed pinned Lean 4.32.1 with `--trust=0`,
`-DwarningAsError=true`, and `-DautoImplicit=false`, using default proof
budgets. Targeted checks reuse local compiled dependencies and do not
rebuild frozen packages. The targeted axiom audit covers all three public
theorems. All three use only `propext`, `Classical.choice`, and `Quot.sound`.

Remaining consumers include exact surviving `BondBetween`, subsequent-cut
stability, replay on the native outputs, UD/NoTwo transport, Stage 4
iteration and termination, loss charging and final elementary output.
The Chapter 12 Proposition 12.11 obligations and the Chapter 13 full chain
also remain outside this batch. Chapters 12 and 13 are not reported closed.
