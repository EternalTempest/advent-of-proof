inductive B : Type
| T : B
| F : B

def iterate : Nat → (B → B) → B → B
  | 0 , _, b => b
  | Nat.succ n , f, b => f (iterate n f b)

def twice : (B → B) → B → B := iterate 2

def goal : ∀ (f : B → B) (b : B) (n : Nat), iterate n (twice f) (f b) = f b := by
  intro f b n
  induction n with
  | zero => dsimp [iterate]
  | succ k ih =>
    dsimp [iterate]
    simp [ih]
    dsimp [iterate, twice]
    cases h1: f B.T <;> cases h2: f B.F <;> cases b <;> simp [h1, h2]
