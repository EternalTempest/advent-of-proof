variable {T : Type}
def Relation (T : Type) := (T → T → Prop)

def Commutes (R1 R2 : Relation T) : Prop :=
  ∀{x y z}, R1 x y → R2 x z → ∃ t, R2 y t ∧ R1 z t

def Diamond (R : Relation T) : Prop := Commutes R R

inductive Star (R : Relation T) : Relation T where
| rule  : ∀ {x y}, R x y → Star R x y
| refl  : ∀ {x}, Star R x x
| trans : ∀ {x y z}, Star R x y → Star R y z → Star R x z

theorem strip  : ∀{R : Relation T}, Diamond R → Commutes (Star R) R := by
  intro R
  rw [Diamond]
  intro h
  intro a b c
  intro star_ab r_ac
  rw [Commutes] at h
  induction star_ab generalizing c with
  | rule r_ab =>
    have h' := h r_ab r_ac
    obtain ⟨t, h1, h2⟩ := h'
    exists t
    exact ⟨h1, Star.rule h2⟩
  | refl =>
    exists c
    exact ⟨r_ac, Star.refl⟩
  | @trans x k z h1 h2 ih1 ih2 =>
    obtain ⟨t1, h3, h4⟩ := ih1 r_ac
    obtain ⟨t2, h5, h6⟩ := ih2 h3
    exists t2
    exact ⟨h5, Star.trans h4 h6⟩
