import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges


-- turing machine analogy:
-- turing machines are of type A -> B (string -> bool if we restrict to acceptance)
-- f is the inverse map from strings to turing machines
--


theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  -- intro sur_f
  rw [Surjective]
  rcases h₁ with ⟨g, hg⟩
  intro sur_f
  let T := fun a => g (f a a)
  have sur_T := sur_f T
  obtain ⟨a', sur_T_ex⟩ := sur_T
  replace sur_T_ex := congrFun sur_T_ex a'
  dsimp [T] at sur_T_ex
  replace hg := hg (f a' a')
  contradiction



-- theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
--   -- intro sur_f
--   rw [Surjective]
--   rcases h₁ with ⟨g, hg⟩
--   cases Classical.em (Nonempty A) with
--   | inl hA =>
--     -- simp [← ne_eq]
--     intro sur_f
--     let a := Classical.choice hA
--     let T := fun a => g (f a a)
--     have sur_T := sur_f T
--     obtain ⟨a', sur_T_ex⟩ := sur_T
--     replace sur_T_ex := congrFun sur_T_ex a'
--     dsimp [T] at sur_T_ex
--     replace hg := hg (f a' a')
--     contradiction

--   | inr hA_empty =>
--     let ab : (A → B) := fun a => False.elim (hA_empty ⟨a⟩)
--     simp
--     exists ab
--     intro x
--     exfalso
--     exact (hA_empty ⟨x⟩)



-- AI pass for learning lean simplifications
-- theorem lawvere {A B : Type} : ExistsNonFix B → (f : A → A → B) → ¬ Surjective f := by
--    rintro ⟨g, hg⟩ f sur_f
--    obtain ⟨a', ha'⟩ := sur_f (fun a => g (f a a))
--    exact hg (f a' a') (congrFun ha' a').symm


theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  let h := fun b => Bool.not b
  let h' : ExistsNonFix Bool := ⟨h, by decide⟩
  exact (lawvere h' f)
