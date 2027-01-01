import UPProtocol.Spec.Safety.StrictMode

/-! # One-way `ModeLock` initialization state machine -/
namespace UPProtocol.Safety

/-- One-way lifecycle phase parameterized by the accepted runtime configuration `α`. -/
inductive Phase (α : Type) where
  /-- Pre-entry initialization phase. -/
  | init
  /-- Active runtime with immutable accepted mode and configuration. -/
  | running (mode : Mode) (config : α)
  /-- Terminal stopped phase preserving the accepted mode and configuration. -/
  | stopped (mode : Mode) (config : α)
  deriving DecidableEq

/-- Monotonic phase progress rank (`init < running < stopped`). -/
def Phase.rank {α : Type} : Phase α → Nat | .init => 0 | .running _ _ => 1 | .stopped _ _ => 2

/-- State of one mode-locked initialization instance. -/
structure ModeLock (α : Type) where
  /-- Build-time lock flag; immutable across all transitions. -/
  locked : Bool
  /-- Next valid linear initialization handle token. -/
  nextToken : Nat
  /-- Current lifecycle phase. -/
  phase : Phase α
  deriving DecidableEq
/-- Fresh initial `ModeLock` state in `.init` with handle token `0`. -/
def ModeLock.initial (α : Type) (locked : Bool) : ModeLock α := ⟨locked, 0, .init⟩

/-- Typed refusal cause returned by `ModeLock.step`. -/
inductive Refusal where
  /-- Initialization handle does not match `nextToken`. -/
  | staleToken
  /-- Requested policy conflicts with the build-time lock flag. -/
  | lockConflict
  /-- Candidate configuration failed the admission predicate. -/
  | admissionFailed
  /-- Action is invalid for the current lifecycle phase. -/
  | invalidPhase
  /-- Operation attempted after reaching `.stopped`. -/
  | alreadyStopped
  deriving DecidableEq

/-- Input event driving the `ModeLock` state machine. -/
inductive Action (α : Type) where
  /-- Consume handle `token` to attempt one-way entry with mode request and configuration. -/
  | enter (token : Nat) (request : Option Mode) (config : α)
  /-- Normal runtime activity while `.running`. -/
  | traffic
  /-- One-way supervisor stop from `.running` to `.stopped`. -/
  | stop
  deriving DecidableEq

/-- Single constructive transition of the `ModeLock` state machine. -/
def ModeLock.step {α : Type} (allow : Mode → α → Bool) (s : ModeLock α) (a : Action α) :
    ModeLock α × Option Refusal :=
  match s.phase, a with
  | .init, .enter token req cfg =>
    if token ≠ s.nextToken then (s, some .staleToken)
    else match selectMode s.locked req with
      | none => ({ s with nextToken := s.nextToken + 1 }, some .lockConflict)
      | some sel =>
        if allow sel.mode cfg then
          ({ s with nextToken := s.nextToken + 1, phase := .running sel.mode cfg }, none)
        else ({ s with nextToken := s.nextToken + 1 }, some .admissionFailed)
  | .init, .traffic | .init, .stop | .running _ _, .enter _ _ _ => (s, some .invalidPhase)
  | .running _ _, .traffic => (s, none)
  | .running m cfg, .stop => ({ s with phase := .stopped m cfg }, none)
  | .stopped _ _, _ => (s, some .alreadyStopped)

/-- Execute a finite sequence of actions from `s`. -/
def ModeLock.run {α : Type} (allow : Mode → α → Bool) (s : ModeLock α) (xs : List (Action α)) :
    ModeLock α := xs.foldl (fun st act => (ModeLock.step allow st act).1) s
/-- Safety invariant: running/stopped states have compatible mode, allowed cfg, `0 < nextToken`. -/
def ModeLock.Invariant {α : Type} (allow : Mode → α → Bool) (s : ModeLock α) : Prop :=
  match s.phase with
  | .init => True
  | .running m cfg | .stopped m cfg =>
    compatible s.locked m = true ∧ allow m cfg = true ∧ 0 < s.nextToken

/-- Reflexive-transitive reachability under `ModeLock.step`. -/
inductive Reachable {α : Type} (allow : Mode → α → Bool) : ModeLock α → ModeLock α → Prop where
  /-- Zero-step reachability. -/
  | refl (s : ModeLock α) : Reachable allow s s
  /-- Single-step prefix extension of a reachable trace. -/
  | step {s₁ s₂ s₃ : ModeLock α} (a : Action α) :
      (ModeLock.step allow s₁ a).1 = s₂ → Reachable allow s₂ s₃ → Reachable allow s₁ s₃

end UPProtocol.Safety
