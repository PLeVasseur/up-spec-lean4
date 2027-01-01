-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Ledger

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Ledger`

Relocated from `UPProtocol.Thm.Basics.Ledger` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Heap
variable {s : Scope} {p : Permit}

section DefectGuards

private def gEnd : Ending := ⟨some false, some false⟩

private def gPol : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    gEnd, gEnd, gEnd, some [3]⟩

private def gNoRelPol : Policy := { gPol with release := .unsupported }

private def gNoAcqPol : Policy := { gPol with acquisition := .unsupported }

private def gPath : Path := ⟨3, 5, 7, 11, gPol⟩

private def gNoRelPath : Path := ⟨4, 5, 7, 12, gNoRelPol⟩

private def gNoAcqPath : Path := ⟨5, 5, 7, 13, gNoAcqPol⟩

private def gScope : Scope := ⟨1, .binding 1, peers, [gPath, gNoRelPath, gNoAcqPath], []⟩

private def gPermit : Permit := ⟨"P", gScope, .derived 1024, .derived 1280⟩

private def gEv : CallEvidence := ⟨(5, 7), 3, true, true, false⟩

private def gEvZero : CallEvidence := ⟨(5, 7), 3, true, true, true⟩

private def gReq : Request := ⟨0, 0, gPath, .active 1, [42], gEv, 9⟩

private def gNoRelReq : Request := ⟨1, 0, gNoRelPath, .active 2, [42], gEv, 9⟩

private def gNoAcqReq : Request := ⟨2, 0, gNoAcqPath, .active 3, [42], gEv, 9⟩

private def gMove : Attempt := ⟨1, 9, 0, gEv, .resize 64 true⟩

private def gRel9 : Attempt := ⟨2, 9, 0, gEv, .release⟩

private def gRel10 : Attempt := ⟨2, 10, 0, gEv, .release⟩

-- Hold owner is bound at grant time; a second holder cannot obtain
-- or release the granted ticket immediately after grant.
#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    let forged10 : Hold := { owner := 10, ticket := t, size := 1 }
    (b.hold? 9 t).isSome && (b.hold? 10 t).isNone &&
      (operateIn b forged10 gRel10 none).2.2 == some .invalidTicket &&
      !(operateIn b forged10 gRel10 none).1.held.isEmpty

-- Unsupported acquisition is rejected by `callable`/`step`, and
-- unsupported release is rejected by `mayCall`/`operate`/`operateIn`/`step`.
#guard !callable gNoAcqReq

#guard (run? gScope gPermit []).any fun b =>
  (step b (.reserve gNoAcqReq none)).2 == .refused .precheck

#guard (run? gScope gPermit [.reserve gNoRelReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      !mayCall h gRel9 &&
        (operate h gRel9 none).2 == some .precheck &&
        (operateIn b h gRel9 none).2.2 == some .precheck &&
        (step b (.release t)).2 == .refused .precheck &&
        (step b (.defer t)).2 == .refused .precheck

-- Raw `step (.release t)` after a moving resize marks the stored
-- `record?` hold as released so `record?` agrees with `held`.
#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (b₁, h₁, f₁) := operateIn b h gMove none
      let (b₂, r₂) := step b₁ (.release t)
      f₁.isNone && h₁.revision == 1 && r₂ == .released &&
        b₂.held.isEmpty && (b₂.hold? 9 t).isNone &&
        b₂.record? t == some { h₁ with released := true }

-- Size-zero resize succeeds when supported by the provider contract (retaining the
-- continuing hold and owed final disposition), declines cleanly on provider refusal, and is
-- refused locally when the contract does not support size zero.
private def gZeroUnsupported : Attempt := ⟨1, 9, 0, gEv, .resize 0 true⟩

private def gZeroSupported : Attempt := ⟨1, 9, 0, gEvZero, .resize 0 true⟩

private def gRelAfterZero : Attempt := ⟨2, 9, 1, gEvZero, .release⟩

private def gRelAfterZeroRefused : Attempt := ⟨2, 9, 0, gEvZero, .release⟩

private def gExhausted : RefusalCode := ⟨.resourceExhausted, by decide⟩

#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (bBad, hBad, fBad) := operateIn b h gZeroUnsupported none
      let (bOk, hOk, fOk) := operateIn b h gZeroSupported none
      let (bFin, hFin, fFin) := operateIn bOk hOk gRelAfterZero none
      let (bDecl, hDecl, fDecl) := operateIn b h gZeroSupported (some gExhausted)
      let (bDeclFin, hDeclFin, fDeclFin) := operateIn bDecl hDecl gRelAfterZeroRefused none
      !mayCall h gZeroUnsupported && fBad == some .precheck && hBad == h && !bBad.held.isEmpty &&
        mayCall h gZeroSupported && fOk.isNone && hOk.size == 0 && hOk.contents == [] &&
        hOk.ticket == t && !bOk.held.isEmpty && fFin.isNone && hFin.released && bFin.held.isEmpty &&
        fDecl == some (.provider { gReq with operation := 1, call := gEvZero } gExhausted) &&
        hDecl.size == 1 && hDecl.contents == [42] && !bDecl.held.isEmpty &&
        fDeclFin.isNone && hDeclFin.released && bDeclFin.held.isEmpty

-- A 1-byte grant grown to 64 bytes tracks all 64 current bytes (retained prefix plus
-- initialized extension) separately from `ticket.request.bytes`, and a later refused 96-byte
-- resize preserves every current byte unchanged.
private def gGrow64 : Attempt := ⟨1, 9, 0, gEv, .resize 64 true (fun _ => 7)⟩

private def gGrow96 : Attempt := ⟨2, 9, 1, gEv, .resize 96 true (fun _ => 9)⟩

private def gShrink8 : Attempt := ⟨3, 9, 1, gEv, .resize 8 false (fun _ => 5)⟩

#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (b₁, h₁, f₁) := operateIn b h gGrow64 none
      let (b₂, h₂, f₂) := operateIn b₁ h₁ gGrow96 (some gExhausted)
      let (_, h₃, f₃) := operateIn b₂ h₂ gShrink8 none
      let expected64 : List UInt8 := 42 :: List.replicate 63 7
      let expected8 : List UInt8 := 42 :: List.replicate 7 7
      f₁.isNone && h₁.size == 64 && h₁.contents == expected64 &&
        h₁.ticket.request.bytes == [42] &&
        f₂.isSome && h₂.size == 64 && h₂.contents == expected64 &&
        b₂.hold? 9 t == some h₂ &&
        f₃.isNone && h₃.size == 8 && h₃.contents == expected8

-- Both replacements initialize [7,8] after [42]. A denied follow-up must keep all three
-- bytes in the authoritative book and the returned hold, including after a moving replacement.
private def mixedResize (moves : Bool) : Bool :=
  (run? gScope gPermit [.reserve gReq none]).any fun b =>
    b.held.head?.any fun t => (b.hold? 9 t).any fun h =>
      let grow : Attempt := ⟨1, 9, 0, gEv, .resize 3 moves (fun i => if i == 0 then 7 else 8)⟩
      let (b₁, h₁, e₁) := operateIn b h grow none
      let again : Attempt := ⟨2, 9, h₁.revision, gEv, .resize 4 false⟩
      let (b₂, h₂, e₂) := operateIn b₁ h₁ again (some gExhausted)
      let zero : Attempt := ⟨3, 9, h₂.revision, gEvZero, .resize 0 moves⟩
      let (b₃, h₃, e₃) := operateIn b₂ h₂ zero none
      let (b₄, h₄, e₄) := operateIn b₃ h₃ ⟨4, 9, h₃.revision, gEvZero, .release⟩ none
      e₁.isNone && h₁.contents == [42, 7, 8] && h₁.revision == (if moves then 1 else 0) &&
        (match e₂ with | some (.provider _ _) => true | _ => false) &&
        h₂.contents == h₁.contents && b₂.hold? 9 t == some h₂ && h₂.ticket == t &&
        e₃.isNone && h₃.contents.isEmpty && h₃.ticket == t && b₃.held == [t] &&
        e₄.isNone && h₄.released && b₄.held.isEmpty

#guard mixedResize false && mixedResize true

end DefectGuards

end Heap

end Basics

end UPProtocol
