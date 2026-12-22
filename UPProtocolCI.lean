import UPProtocolCI.Pins.Held
import UPProtocolCI.MutationGuards
import UPProtocolCI.Witnesses
import UPProtocolCI.BaselineDefects

/-!
# UPProtocolCI

Wave 0A companion CI library (Lean repair Blueprint v2 section 2.1, Council #3 Round 2
conditions C-1 to C-6). It is kept at the top level so the 150-module `UPProtocol` tree,
`scripts/verify.sh` and `scripts/check_layering.py` stay unmodified. This root imports
every CI suite explicitly:

* `UPProtocolCI.Pins.Held`: held-behaviour pins for the 94 held or governed declarations in
  Wave 0B-edited Spec files, plus surviving-mutant guards on held or governed targets.
* `UPProtocolCI.MutationGuards`: compiled surviving-mutant regression guards on other targets.
* `UPProtocolCI.Witnesses`: baseline clean-control witnesses for the executable Wave 0B repairs.
  They hold before and after every repair and never change in a repair commit.
* `UPProtocolCI.BaselineDefects`: pre-repair defect witnesses, one section per executable Wave 0B
  repair. Each is true at 7dc6a17 and is flipped or retired by exactly its paired repair commit.

The library builds with `leanOptions = { warningAsError = true }`. `scripts/ci_gate.py` is
the gate driver.
-/
