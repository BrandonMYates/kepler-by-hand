# Building the proof

## What you need
- Linux, macOS or Windows (WSL is easiest), with `git` and `curl`
- 30 GB of free disk space and 16 GB of memory
- Lean 4.37.0 and Mathlib v4.37.0. Both versions are fixed by files in this folder (`lean-toolchain`, `lake-manifest.json`), so don't run `lake update`.

If you don't have Lean yet, install its version manager, elan:

    curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

Then open a new terminal. elan downloads the right Lean version by itself on the first `lake` command.

These instructions were tested on Linux with 4 cores and 16 GB, starting from an empty folder. There the Mathlib download took 1 minute, the build 33 minutes, and all programs together used at most 9 GB of memory. More cores compile more files at once and use more memory (see the end).

## Build
From the folder that contains this file:

    lake exe cache get      # downloads compiled Mathlib, a few minutes
    lake build              # compiles the proof, about 35 minutes on 4 cores, less on more

Don't skip the first line: without it, Mathlib is compiled from source, which takes hours.
If you stop the build, run `lake build` again and it carries on from there.

**Expected result:** the last line is `Build completed successfully`. Warnings are normal (for example unused variables, deprecated names). `Challenge.lean` gives two warnings that a declaration uses `sorry`: it only states the theorems. A line starting with `error:`, or that warning for any other file, is not normal.

## Check what it rests on

    lake env lean Axioms.lean

The output starts with the two statements of `Challenge.lean`, followed by one line for each numbered statement of the paper. Each of these lines must read

    '...' depends on axioms: [propext, Classical.choice, Quot.sound]

For all declarations of the project together, run

    lake env lean --stdin < notes/all-axioms.txt

It counts the declarations and theorems and lists every axiom any of them uses. The output of both commands is in `notes/axioms.txt`. The three axioms are Lean's standard ones. `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other name in the list means something is wrong.

## Check the statement
- `Challenge.lean` states the two theorems and imports only Mathlib. `Solution.lean` proves them. `lake comparator --config comparator.json` checks that they agree (Linux, with `bubblewrap` installed, not as root).
- `ChallengeDeps.lean` has the definitions of the lean-eval Kepler problem, as the proof imports them.
- `KeplerHand/Paper.lean` (Sections 1 to 23), `KeplerHand/PaperCons.lean` and `KeplerHand/Contracts/Cons.lean` (introduction and Section 24) have every numbered statement of the paper under its printed number.
- `KeplerHand/Defs.lean` and `KeplerHand/Statements.lean` hold the definitions and the chapter-level statements. Axioms can't tell you whether these say what the paper says, so they are the files to read by eye.

## If something goes wrong
- Mathlib starts compiling (names like `Mathlib.…` scroll by): stop, run `lake exe cache get` again, then `lake build`.
- The computer runs out of memory, or a file stops with `exited with code 137`: run `lake build` again, or compile fewer files at once with `LEAN_NUM_THREADS=2 lake build` (Linux, macOS, WSL). It is slower and picks up where the last run stopped. One file, `KeplerHand/Ch6/PrintedText.lean`, needs 12 GB by itself. The two theorems don't depend on it: `lake build Solution` leaves it out.
- To see one file's errors alone: `lake build KeplerHand.Ch18`, with dots in place of slashes.
