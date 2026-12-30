"""Generate temporary typing checks directly from the pinned upstream question."""
import hashlib
from pathlib import Path
import subprocess
import sys

revision = "384a0d0e79b08027ae992a3feda8fa75c794806a"
digest = "fa12109c72f32fe8cde53eb7d17f7cb0f643c6edcc570ac70d450744d002d1d5"
url = (f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{revision}/"
       "FormalConjectures/ErdosProblems/64.lean")
source = subprocess.check_output(["curl", "--fail", "--silent", "--show-error", "--location",
                                  "--max-time", "60", "--retry", "3", url])
if hashlib.sha256(source).hexdigest() != digest:
    raise SystemExit("unexpected upstream file digest")
question = source.decode().split("theorem erdos_64 :\n", 1)[1].split(" := by", 1)[0].strip()
result = question.split("G.minDegree ≥ 3 → ", 1)[1]
Path(sys.argv[1]).write_text(f"""import Double
import Blocks
open Erdos64 Erdos64.Turns

example {{V I : Type*}} {{G : SimpleGraph V}} {{base : SimpleGraph I}}
    [Fintype I] [Nonempty I] (L : Layout G base) :
    {result} := L.powerCycle

example {{V I : Type*}} {{G : SimpleGraph V}} {{color : V → I}} [Fintype I]
    (base : SimpleGraph I) (port : I → I → V) (edge : ∃ i j, base.Adj i j)
    (weak : ∀ i j k, base.Adj i j → base.Adj i k → j ≠ k → Turn G color port i j k 1)
    (strong : ∀ i j, base.Adj i j → ∃ k, base.Adj i k ∧ j ≠ k ∧ Turn G color port i j k 0) :
    {result} := powerCycle_of_turns base port edge weak strong

def PinnedQuestion : Prop := {question}

universe u

example {{V : Type u}} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (root : 2 ≤ G.degree r) (rest : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (avoid : ¬ ({result})) :
    ¬ PinnedQuestion.{{u}} := Leaf.refute_of_leaf G r root rest avoid
""")
print(f"Verified upstream source {revision} sha256={digest}")
