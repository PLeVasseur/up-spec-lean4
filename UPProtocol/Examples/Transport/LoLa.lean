-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.LoLa

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.LoLa`

Relocated from `UPProtocol.Thm.Transport.LoLa` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

namespace LoLa

namespace HammerFixA1

private def nonPow2 : Limits := { metadata := 64, payload := 64, alignment := 3 }

private def align1 : Limits := { metadata := 64, payload := 64, alignment := 1 }

private def fields : Fields :=
  { metadata := 1, payload := 1, offset := 30, sourceHint := 5, sinkHint := 0 }

/-- Regression on the fixture: the checked fit refuses the null base and the
alignment `3`, and admits the mapping whose last byte is the top address. -/
theorem h2_06b_checked_fit_regression :
    fitsChecked fields nonPow2 0 31 = false ∧ fitsChecked fields nonPow2 64 31 = false ∧
    fitsChecked fields align1 (2^64 - 31) 31 = true ∧
    fits fields align1 (2^64 - 31) 31 = false := by
  decide

end HammerFixA1

/-- The setup refuses a zero address at either end, despite congruent offsets. -/
theorem setupMaps_zero_regression :
    let r : Limits := { metadata := 12, payload := 64, alignment := 8 }
    setupMaps r 0 [8] = false ∧ setupMaps r 8 [0] = false ∧
      setupMaps r 8 [64] = true := by decide

-- End-to-end sender and receiver at the inclusive ceiling, with a second mapping.
-- Decreasing the ceiling by one byte makes the same emission impossible.
#guard
    let src : Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
    let rt : Route := { number := 23, source := src, storage := .zeroCopy, encoding := 9 }
    let h : Handle := ⟨rt, { storage := .zeroCopy }, by decide⟩
    let m : Message :=
      { id := ⟨0x03E87000,0x8000000000000001⟩, source := src,
        kind := .publish, encoding := some 9, payload := some [2,4,6] }
    let p := partsOf m [3,4]
    let f := header p 64 8
    let top := 64 + f.offset + f.payload - 1
    let run : Nat → Nat → Nat → Option Bytes := fun base other ceiling => do
      let r : Limits := { metadata := 12, payload := 64, alignment := 8, addressMax := ceiling }
      if ok : supported h r base [other] then
        let cfg : Setup := ⟨h,r,base,[other],ok⟩
        let a ← acquire cfg m (some 3) [3,4]
        let b ← edit a (.write m.bytes)
        let c ← edit b .initializeTail
        let e ← edit c (.length (some 3))
        encode e
      else none
    let r : Limits := { metadata := 12, payload := 64, alignment := 8, addressMax := top }
    run 64 8 top == some (assemble p f) && run 8 64 top == some (assemble p f) &&
      run 64 8 (top - 1) == none && run 8 64 (top - 1) == none &&
      checkEnvelopeChecked r 64 (assemble p f) == some p

-- Zero-payload start address `base + offset = addressMax + 1` is refused consistently across
-- `fitsChecked`, `inspectChecked`, and `encode` (matching `Profile.LoLa.strideOK`).
#guard
  let r : Limits := { metadata := 1, payload := 1, alignment := 1, addressMax := 255 }
  let h : Fields := ⟨1, 0, 39, 14, 0⟩
  let src : Uri := ⟨"a", 1, 1, 1, 0x8001⟩
  let p := partsOf { id := ⟨1, 1⟩, source := src, kind := .publish } [1]
  let f := header p 217 1
  !fitsChecked h r 217 39 && (inspectChecked r 217 (assemble p f)).isNone

end LoLa

end Transport

end UPProtocol
