import Mathlib

/-- The global label action and the sum of the three particle exchanges. -/
def wishpool_target_prop : Prop :=
  letI : LieRing (Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ) := by
    first
    | exact LieRing.ofAssociativeRing
    | exact LieRing.ofAssociativeRing _
  let L := LieSubalgebra.lieSpan ℂ (Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ)
    (Set.range fun α : Equiv.Perm (Fin 3) =>
      (Matrix.of (fun x y => if x = α ∘ y then 1 else 0) :
        Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ))
  let H : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ :=
    Matrix.of (fun x y => if x = y ∘ Equiv.swap 0 1 then 1 else 0) +
    Matrix.of (fun x y => if x = y ∘ Equiv.swap 0 2 then 1 else 0) +
    Matrix.of (fun x y => if x = y ∘ Equiv.swap 1 2 then 1 else 0)
  H ∈ L
