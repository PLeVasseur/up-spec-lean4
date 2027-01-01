-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Envelope

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Envelope`

Relocated from `UPProtocol.Thm.Basics.Envelope` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

private def req : UAttributes :=
  { kind := .request, id := some (V7.mk 1000 0 1).pack, source := some ⟨"", 1, 1, 1, 0⟩
    sink := some ⟨"", 1, 1, 1, 1⟩, priority := 5, ttl := 1, permissionLevel := some 0 }

private def wire : WireId := ⟨1, 2, 3⟩

#guard !textFits (2^32) (2^32)

#guard textFits 65536 65536

#guard originate .compact [] [] req none == .ok

#guard originate .compact [] [] { req with token := some "x" } none == .resourceExhausted

#guard originate .standard [] [] { req with token := some "" } none == .invalidArgument

#guard originate .standard [] [] { req with traceparent := some "" } none == .invalidArgument

#guard originate .ecu [] [] { req with token := some (String.ofList (List.replicate 513 'x')) }
       none == .resourceExhausted

#guard originate .largeToken [2] [] { req with encoding := some 2 } (some []) == .ok

#guard originate .largeToken [] [] { req with encoding := some 2 } (some []) == .invalidArgument

#guard originate .standard [2] [] { req with encoding := some 2 } none == .invalidArgument

#guard !encodingAllowed [65535] [65535] 65535

#guard encodingAllowed [] [61440] 61440

#guard decodeExact wire wire (fun _ => some (encode req, none, 0)) [] == some ⟨some req, none⟩

#guard (decodeExact wire wire (fun _ => some (encode req, none, 0)) [1]).isNone

#guard (resolveEndpoint "a" .all ⟨"", 1, 1, 1, 0⟩ (·.authorityName == "b")).isNone

#guard (resolveEndpoint "a" .all ⟨"", 1, 1, 1, 0⟩ (·.authorityName == "a")).isSome

#guard Registry.carried 0 req && !Registry.carried 0 { req with permissionLevel := none }

#guard textBudget (2^32,2^32) (2^32-1) 0 == .ok &&
       textBudget (0,0) (2^32-1) 0 == .resourceExhausted &&
       textBudget (0,0) (2^32) 0 == .outOfRange && textBudget (0,0) 1 (2^32) == .outOfRange

#guard [511,512,513].all fun n =>
  let token := String.ofList (List.replicate n 'x')
  let code := originate .ecu [] [] {req with token := some token} none
  match tokenFromBytes .ecu token.toUTF8 with
  | .ok s => n ≤ 512 && s == token && code == .ok
  | .error c => n == 513 && c == .resourceExhausted && code == c

#guard let base := "01-0123456789abcdef0123456789abcdef-0123456789abcdef-01-"
       let trace := base ++ String.ofList (List.replicate 72 'x')
       trace.utf8ByteSize == 128 &&
         originate .ecu [] [] {req with traceparent := some trace} none == .ok &&
         originate .ecu [] [] {req with traceparent := some (trace ++ "x")} none ==
           .resourceExhausted

#guard let pub : UAttributes :=
         {kind := .publish, id := req.id, source := some ⟨"a",1,1,1,32769⟩}
       originate .compact [] [] {pub with token := some "x"} none == .invalidArgument &&
         originate .ecu [] [] {req with
           kind := .unspecified
           token := some (String.ofList (List.replicate 513 '\x00'))} none == .invalidArgument &&
         ["","*","b"].all fun host =>
           let x := {pub with sink := some {UUri.all with authorityName := host}}
           (resolveIngress (.remote "a" (some "a")) host .all (some .all) x).isSome == (host == "b")

#guard Registry.permits 5 0 (some 2) && !Registry.permits 5 5 (some 0)

#guard Registry.permits 5 5 none && !Registry.permits 5 0 (some 6)

#guard ([1,2,3,4,5,6,7] : List Id16).all Registry.assignedEncoding

#guard !encodingAllowed [8] [8] 8 && !encodingAllowed [57344] [57344] 57344

#guard encodingAllowed [] [0] 0 && !encodingAllowed [] [] 0

#guard !validToken "a\x00b" && !validToken "a\nb" && !validToken "a\x7fb"

#guard [0x85,0x61c,0x200f,0x2028,0x202e,0x2069].all (fun n => !tokenChar (Char.ofNat n))

theorem utf8_token : tokenFromBytes .ecu "résumé".toUTF8 = .ok "résumé" := rfl

#guard [#[0xc0,0x80], #[0xed,0xa0,0x80], #[0xe2,0x82], #[0xff]].all fun a =>
  match tokenFromBytes .ecu ⟨a⟩ with
  | .error .invalidArgument => true
  | _ => false

#guard (resolveEndpoint "a" .all ⟨"b",1,1,1,0⟩ (fun _ => true)).isNone

#guard let auth := fun origin => authorizeIngress origin "b" .all (some .all)
         (some 0) none (fun _ => true) req false
       (auth (.remote "a" none)).isNone && (auth (.remote "a" (some "b"))).isNone &&
         (auth (.remote "a" (some "a"))).any fun a =>
           a.source.any (·.authorityName == "a") && a.sink.any (·.authorityName == "b")

#guard refusal { valid := false, openRoute := false } == .invalidArgument

#guard refusal { stable := false, intact := false } == .aborted

#guard refusal { intact := false, size := 1 } == .dataLoss

#guard refusal { size := 1 } == .outOfRange

#guard refusal { size := 1, capacity := 1 } == .resourceExhausted

#guard refusal { size := 1, capacity := 1, available := 1 } == .ok

set_option maxRecDepth 4096 in
theorem checked_uri_matrix :
    checkedUri (String.ofList (List.replicate 129 'a')) 1 1 1 0 = .error .hostLength ∧
    checkedUri "" 65536 1 1 0 = .error .typeWidth ∧
    checkedUri "" 1 65536 1 0 = .error .instanceWidth ∧
    checkedUri "" 1 0 1 0 = .error .zeroInstance ∧
    checkedUri "" 1 1 256 0 = .error .versionWidth ∧
    checkedUri "" 1 1 1 65536 = .error .resourceWidth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#guard match checkedUri "*" 65535 65535 255 65535 with
       | .ok u => u == .all
       | .error .hostLength | .error .grammar | .error .typeWidth | .error .instanceWidth
       | .error .zeroInstance | .error .versionWidth | .error .resourceWidth => false

#guard match checkedUri "bad/path" 1 1 1 0 with
       | .error .grammar => true
       | _ => false

end Basics

end UPProtocol
