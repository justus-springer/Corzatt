Python code and Lean proof accompanying our forthcoming arXiv paper *A solution
to Corzatt’s four-slope conjecture*.

Run `python3 verify.py` (Python 3.10+) to find the unique minimum cover of each
of the [twelve counterexamples](counterexamples.json) and count its slopes.

To check the [Lean proof](lean/README.md) and build the
[statements of our conjectures](lean/Corzatt/Conjectures.lean), run

```sh
cd lean
lake exe cache get
lake build
```

To check the proof against [Corzatt’s statement](lean/Corzatt/Basic.lean)
with Comparator, run `lake comparator` from `lean/` in a fresh checkout on
Linux with Bubblewrap installed.
