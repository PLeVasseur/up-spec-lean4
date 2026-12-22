import UPProtocol.Spec.Basics.Fields

/-!
# Schema-layout tag lists

## Main theorems
`uriFields_tags` and `statusFields_tags` fix the field numbers of the shared `UUri` and
`UStatus` schema layouts independently of any serialized wire format. `Field.decEq_message`,
`Field.decEq_tag_ne` and `Field.decEq_kernel_eval` cover the structural field decision.

## up-spec References
up-core-api/uprotocol/v1/uri.proto:25–58 and ustatus.proto:27–41.
-/

namespace UPProtocol.Basics

/-- The `UUri` layout carries fields `1` through `5` once each, in order. -/
theorem uriFields_tags (host : String) (t i m r : Nat) :
    (uriFields host t i m r).map Field.tag = [1, 2, 3, 4, 5] := rfl

/-- The `UStatus` layout starts with field `1`, then one field `2` per present message and one
field `3` per detail, in application order. -/
theorem statusFields_tags (code : Nat) (message : Option String) (details : List Bytes) :
    (statusFields code message details).map Field.tag =
      1 :: (message.toList.map fun _ => 2) ++ details.map fun _ => 3 := by
  simp [statusFields, Field.tag, Function.comp_def]


/-- The list decision `Field.decEqList` decides exactly list equality. -/
theorem Field.decEqList_iff (a b : List Field) :
    @decide (a = b) (Field.decEqList a b) = true ↔ a = b :=
  @decide_eq_true_iff _ (Field.decEqList a b)

/-- `Field.formatList` separates two or more fields with `", "`. -/
theorem Field.formatList_cons_cons (f g : Field) (fs : List Field) :
    Field.formatList (f :: g :: fs) =
      Field.format f ++ .text ", " ++ Field.formatList (g :: fs) := by
  simp only [Field.formatList]

/-! ## v0.7.0: the structural field decision -/

/-- Two nested messages are equal exactly when their field numbers are equal and their contents
are equal list by list. -/
theorem Field.decEq_message (t t' : Nat) (fs fs' : List Field) :
    @decide _ (Field.decEq (.message t fs) (.message t' fs')) =
      (decide (t = t') && @decide _ (Field.decEqList fs fs')) := by
  by_cases h : t = t' <;> by_cases h' : fs = fs' <;> simp [h, h']

/-- Fields with different field numbers are never equal, whatever their kinds and values. -/
theorem Field.decEq_tag_ne (a b : Field) (h : a.tag ≠ b.tag) :
    @decide _ (Field.decEq a b) = false := by
  simp only [decide_eq_false_iff_not]
  exact fun e => h (congrArg Field.tag e)

/-- `Field.decEq` evaluates in the kernel through two levels of nesting: equal nested messages
decide `true`, a one-octet difference inside a nested `bytes` field decides `false`, and equal
field numbers of different kinds decide `false`. These are closed `rfl` proofs, so they hold
only because the mutual decision reduces structurally. -/
theorem Field.decEq_kernel_eval :
    @decide _ (Field.decEq (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])
        (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])) = true ∧
      @decide _ (Field.decEq (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])
        (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 8]]])) = false ∧
      @decide _ (Field.decEq (.fixed64 9 0) (.scalar 9 0)) = false :=
  ⟨rfl, rfl, rfl⟩

end UPProtocol.Basics
