import UPProtocol.Spec.Prelude

/-!
# Format-neutral schema fields

## Main definitions
`Field` is one numbered field of a structured service payload: an unsigned scalar, opaque bytes,
a fixed 64-bit word or a nested message. Every field is kept even at its default value, so a
payload model states exactly which fields it carries. Service contracts build `Field` lists and
never bytes; a serialized wire format registered under `UPProtocol.Wires` renders them. The
payload encoding identifier is declared separately (`basics/payload_encoding_registry.adoc`).
`uriFields` and `statusFields` are the shared five-field `UUri` and three-field `UStatus`
schema layouts.

## Main theorems
See `UPProtocol.Thm.Basics.Fields` for `Field.tag` and schema-layout tag lists.

## up-spec References
basics/payload_encoding_registry.adoc (encoding declared apart from the payload model),
up-core-api/uprotocol/v1/uri.proto:25–58 and ustatus.proto:27–41 (field numbering).
-/

namespace UPProtocol.Basics

/-- One numbered schema field, kept even at its default value. -/
inductive Field where
  /-- Unsigned scalar. -/
  | scalar (tag value : Nat)
  /-- Opaque or text bytes, including a present empty value. -/
  | bytes (tag : Nat) (value : Bytes)
  /-- Fixed 64-bit word. -/
  | fixed64 (tag : Nat) (value : UInt64)
  /-- Nested message, including a present empty message. -/
  | message (tag : Nat) (fields : List Field)

mutual
/-- Decide equality of schema fields (structural, through nested messages). -/
def Field.decEq : (a b : Field) → Decidable (a = b)
  | .scalar t v, .scalar t' v' =>
    if h : t = t' ∧ v = v' then isTrue (congr (congrArg Field.scalar h.1) h.2)
    else isFalse fun e => Field.noConfusion e fun h1 h2 => h ⟨h1, h2⟩
  | .bytes t v, .bytes t' v' =>
    if h : t = t' ∧ v = v' then isTrue (congr (congrArg Field.bytes h.1) h.2)
    else isFalse fun e => Field.noConfusion e fun h1 h2 => h ⟨h1, h2⟩
  | .fixed64 t v, .fixed64 t' v' =>
    if h : t = t' ∧ v = v' then isTrue (congr (congrArg Field.fixed64 h.1) h.2)
    else isFalse fun e => Field.noConfusion e fun h1 h2 => h ⟨h1, h2⟩
  | .message t fs, .message t' fs' =>
    match Nat.decEq t t', Field.decEqList fs fs' with
    | isTrue h1, isTrue h2 => isTrue (congr (congrArg Field.message h1) h2)
    | isFalse h1, _ => isFalse fun e => Field.noConfusion e fun e1 _ => h1 e1
    | _, isFalse h2 => isFalse fun e => Field.noConfusion e fun _ e2 => h2 e2
  | .scalar .., .bytes .. => isFalse fun e => Field.noConfusion e
  | .scalar .., .fixed64 .. => isFalse fun e => Field.noConfusion e
  | .scalar .., .message .. => isFalse fun e => Field.noConfusion e
  | .bytes .., .scalar .. => isFalse fun e => Field.noConfusion e
  | .bytes .., .fixed64 .. => isFalse fun e => Field.noConfusion e
  | .bytes .., .message .. => isFalse fun e => Field.noConfusion e
  | .fixed64 .., .scalar .. => isFalse fun e => Field.noConfusion e
  | .fixed64 .., .bytes .. => isFalse fun e => Field.noConfusion e
  | .fixed64 .., .message .. => isFalse fun e => Field.noConfusion e
  | .message .., .scalar .. => isFalse fun e => Field.noConfusion e
  | .message .., .bytes .. => isFalse fun e => Field.noConfusion e
  | .message .., .fixed64 .. => isFalse fun e => Field.noConfusion e

/-- Decide equality of schema field lists. -/
def Field.decEqList : (a b : List Field) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse fun e => List.cons_ne_nil _ _ e.symm
  | _ :: _, [] => isFalse fun e => List.cons_ne_nil _ _ e
  | x :: xs, y :: ys =>
    match Field.decEq x y, Field.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (congr (congrArg List.cons h1) h2)
    | isFalse h1, _ => isFalse fun e => h1 (List.cons.inj e).1
    | _, isFalse h2 => isFalse fun e => h2 (List.cons.inj e).2
end

instance : DecidableEq Field := Field.decEq

mutual
/-- Structural display of one schema field (no partial definitions). -/
def Field.format : Field → Std.Format
  | .scalar t v => .text "scalar " ++ repr t ++ .text " " ++ repr v
  | .bytes t v => .text "bytes " ++ repr t ++ .text " " ++ repr v
  | .fixed64 t v => .text "fixed64 " ++ repr t ++ .text " " ++ repr v
  | .message t fs => .text "message " ++ repr t ++ .text " [" ++ Field.formatList fs ++ .text "]"

/-- Structural display of schema fields, comma separated. -/
def Field.formatList : List Field → Std.Format
  | [] => .nil
  | [f] => Field.format f
  | f :: fs => Field.format f ++ .text ", " ++ Field.formatList fs
end

instance : Repr Field := ⟨fun f _ => Field.format f⟩

/-- Field number. -/
def Field.tag : Field → Nat
  | .scalar t _ | .bytes t _ | .fixed64 t _ | .message t _ => t

/-- Five-field `UUri` schema layout: authority text, type, instance, major and resource. -/
def uriFields (host : String) (typeId instanceId major resourceId : Nat) : List Field :=
  [.bytes 1 host.toUTF8.data.toList, .scalar 2 typeId, .scalar 3 instanceId, .scalar 4 major,
    .scalar 5 resourceId]

/-- Three-field `UStatus` schema layout for a nonnegative code: the code, an optional developer
message and repeated opaque `Any` details in application order. -/
def statusFields (code : Nat) (message : Option String) (details : List Bytes) : List Field :=
  .scalar 1 code :: (message.toList.map fun m => .bytes 2 m.toUTF8.data.toList) ++
    details.map (.bytes 3)

end UPProtocol.Basics
