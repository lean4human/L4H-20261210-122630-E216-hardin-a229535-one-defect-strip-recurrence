import Mathlib

abbrev Hardin229535Target.Row (q k : ℕ) := Fin k → Fin q

def Hardin229535Target.bondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : Hardin229535Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def Hardin229535Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229535Target.Row q k → List (Hardin229535Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      Hardin229535Target.bondDefects V r t + Hardin229535Target.bondDefects H t t +
        Hardin229535Target.tailDefects H V t ts

def Hardin229535Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229535Target.Row q k) → ℕ
  | [] => 0
  | r :: rs =>
      Hardin229535Target.bondDefects H r r + Hardin229535Target.tailDefects H V r rs

def Hardin229535Target.horizontal : Finset (Fin 2 × Fin 2) := ∅

def Hardin229535Target.between : Finset (Fin 2 × Fin 2) :=
  {(0, 0), (1, 1), (1, 0), (0, 1)}

/-- Each smaller colour already appears at an earlier position. -/
def Hardin229535Target.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- One monochromatic bond, with colours introduced in row-major order. -/
def Hardin229535Target.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 2 × Fin n → Fin 3 =>
    @Hardin229535Target.Canonical (Fin 2 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold Hardin229535Target.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 2 × Fin n → Fin 3 =>
    Hardin229535Target.defects Hardin229535Target.horizontal Hardin229535Target.between
      (List.ofFn fun j i => A (i, j)) = 1 ∧
    (@Hardin229535Target.Canonical (Fin 2 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- OEIS A229535, the recurrence for indices at least five. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, (Hardin229535Target.a (n + 5) : ℤ) =
    4 * Hardin229535Target.a (n + 4) - 8 * Hardin229535Target.a (n + 2) -
      4 * Hardin229535Target.a (n + 1)
