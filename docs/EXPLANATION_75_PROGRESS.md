# Explanation batch 75: literal layers on the actual free complement

For an original whole-state UD partition, cutting any upper subset as
fixed now constructs its literal upper/lower partition on the actual
standalone free output. The definition uses the existing
`proposition1217UD` partition structure, with native state `univ` and
layer membership read through the actual atom equivalence.

Every retained native degree equals its original whole-state degree.
Thus neither layer gains a degree-two atom. The literal port decoder and
the proved actual-free fixed-port law preserve the upper no-C-top-fixed
condition. A native parent bond decodes to a nonempty original parent
path; the source no-reverse condition keeps every such path starting in
the lower layer in that layer. All original lower atoms survive, and the
produced lower-atom equivalence is exactly the literal decoder.

The parent-path lemma already proved for batch 74 is exposed and reused;
the full-component consumers keep their proofs except for its new public
name. No one-step parent reflection or canonical `afterFreeCut A` model
is substituted for the actual free complement.

Both changed/new modules passed strict pinned Lean 4.32.1 compilation.
The targeted trust-zero audit covers the three public declarations and
the two existing full-component consumers, with only `propext`,
`Classical.choice`, and `Quot.sound`. Default budgets and linters apply.

These conclusions do not yet assert native forest preservation or the
complete `proposition1217IsUDMolecule` predicate. Those require actual
edge/path control, as do the good-connection loss and cumulative Stage 4
iteration bounds; these remain the next substantive obligations.
