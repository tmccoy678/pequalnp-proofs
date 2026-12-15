# Restriction coverage: what pays a gate

Immutable source: `4db4bf951404b36631eab8311508cfb712268273`

## Positive coverage rule

Upstream provides two distinct and reusable gate-count interfaces.

### One fixed input, one paid gate

`PEqualNP.MetaComplexity.Helpers.Forest.one_gate_at` starts from

```text
HasCircuitSize (n + 1) f (s + 1)
```

and returns a circuit of size at most `s` for `f` with input `p` fixed to `b`.
The payment is earned by two semantic hypotheses:

1. `f` depends on `p`;
2. the selected cofactor `f|p=b` remains nonconstant.

`HasCircuitSize` counts every AND, OR, and NOT gate in a fan-in-at-most-two
circuit. Inputs are free. The restricted circuit retains the original arity;
restriction is semantic through `Function.update`.

### A proved set of aliases, its cardinality paid

`PEqualNP.MetaComplexity.Loc.Free.elimAl` starts from a clean least NOT-free
gate list and a finite set `S` of distinct gate positions. Each `p ∈ S` must be
proved to equal an earlier target wire on every point of the declared input
set `P`. It returns a clean NOT-free list satisfying

```text
gs'.length + S.card ≤ gs.length
```

while preserving the computed function on `P`.

The cardinality counts proved removable gates, not fixed variables, semantic
constraints, or occurrences in a formula.

## Counting boundary

Gate payment follows distinct proved circuit events. A single gate may read two
inputs, so two fixed inputs can pay only one gate. For example, the one-gate
function `x₀ AND x₁` becomes constant false after fixing either input to
false; the nonconstant-cofactor hypothesis of `one_gate_at` precisely blocks a
second payment.

Therefore an iteration of restriction must exhibit a fresh paid event at each
step. Valid routes include:

- reapplying `one_gate_at` after proving dependency and nonconstancy for the
  current cofactor;
- identifying a finite set of distinct alias gates and applying `elimAl`;
- using a task-specific restriction theorem whose stated cost convention has
  already proved the corresponding payment.

## Coverage test for a future task

A restriction task is directly covered only after its cost convention is
matched to one of the interfaces above:

| task claim | required bridge evidence |
|---|---|
| one fixed input saves one gate | dependency + nonconstant selected cofactor |
| `r` sequential restrictions save `r` gates | the one-gate hypotheses at every current cofactor |
| a finite restriction removes `|S|` gates | `|S|` distinct removable alias positions and `ToolRemoval` |
| a different gate basis or cost | a theorem translating that cost to `HasCircuitSize` or gate-list length |

This table is the audit result Brilliant requested: coverage is decided by
what the statement counts as a gate and which distinct paid events it proves.

