-- Show that this memory-management language preserves the condition
-- that unique-tagged memory cells are indeed unique

-- Memory cells can be tagged either unique or aliased
inductive Uniqueness : Type where
  | unique
  | aliased

open Uniqueness

-- Stores have memory cells stored by address, for which you can look
-- up a uniqueness tag and optionally, a reference to another cell
structure Store : Type where
  σ_uniq : Nat → Uniqueness
  σ_ref : Nat → Option Nat

-- Update a lookup function with a new binding
def update {A : Type} (f : Nat → A) (m : Nat) (v : A) : Nat → A :=
  fun n => if m = n then v else f n

-- Condition for one memory address to point to another
def Pointer (r : Nat → Option Nat) (m n : Nat) : Prop :=
  r m = some n

-- Condition that unique-tagged cells have a unique pointer to them
def Unique : Store → Prop
  | ⟨u, r⟩ => ∀ (m n p : Nat),
      u p = unique →
      Pointer r m p →
      Pointer r n p →
      m = n

-- Language operations
inductive Step : Store → Store → Prop where

  -- Turn unique cells to aliased ones
  | alias {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat} :
      Step ⟨u, r⟩ ⟨update u m aliased, r⟩

  -- If a cell isn't being pointed to, it can be freshly allocated
  | alloc {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat} :
      (∀ m, ¬ Pointer r m n) →
      Step ⟨u, r⟩ ⟨update u n unique, update r n none⟩

  -- Cells can be rewritten to point to aliased cells, or unique
  -- cells with no pointer to them
  | write {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat} :
      (u n = unique → ∀ p, ¬ Pointer r p n) →
      Step ⟨u, r⟩ ⟨u, update r m (some n)⟩

infix:50 " —→ " => Step


-- Challenges

-- `alias` preserves the uniqueness property
theorem alias_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat}
    (uniq_σ : Unique ⟨u, r⟩) :
    Unique ⟨update u m aliased, r⟩ := by
      simp [Unique] at *
      intro m' n' p'
      fun_cases update with
      | case1 h => simp
      | case2 h => exact uniq_σ m' n' p'

-- `alloc` preserves the uniqueness property
theorem alloc_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (empty_to_n : ∀ (m : Nat), ¬ Pointer r m n) :
    Unique ⟨update u n unique, update r n none⟩ := by
      simp [Unique] at *
      intro m' n' p'
      by_cases h: n = p'
      . simp [h, update, Pointer] at *
        intro h1 h2 h3 h4
        have h5 := empty_to_n m'
        contradiction
      . simp [update, Pointer] at *
        intro h1 h2 h3 h4 h5
        simp [h] at h1
        exact uniq_σ m' n' p' h1 h3 h5


-- `write` preserves the uniqueness property
theorem write_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (uniq_empty_to_n : u n = unique → ∀ p, ¬ Pointer r p n) :
    Unique ⟨u, update r m (some n)⟩ := by
      simp [Unique, Pointer, update] at *
      intro m' n' p' p'_uniq m'_pointer n'_pointer
      by_cases h1: u n = unique <;> by_cases mm': m = m' <;> by_cases mn': m = n' <;> (
        try simp [← mm', ← mn']
        try have n_empty := uniq_empty_to_n h1
        try simp [mm'] at m'_pointer
        try simp [mn'] at n'_pointer
        try simp [m'_pointer] at n_empty
        try simp [m'_pointer] at h1
        try simp [n'_pointer] at n_empty
        try simp [n'_pointer] at h1
        try have h2 := n_empty n'
        try have h3 := n_empty m'
        try exact uniq_σ m' n' p' p'_uniq m'_pointer n'_pointer
        try contradiction
      )


-- The whole language preserves the uniqueness property
theorem preservation {σ σ' : Store}
    (uniq_σ : Unique σ)
    (step : σ —→ σ') :
    Unique σ' :=
      match step with
      | .alias => alias_unique uniq_σ
      | .alloc h => alloc_unique uniq_σ h
      | .write h => write_unique uniq_σ h
