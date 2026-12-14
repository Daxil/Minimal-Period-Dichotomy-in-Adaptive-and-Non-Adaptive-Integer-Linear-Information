import Std
namespace Residue
def Tail (f : Nat → Nat) (p : Nat) := ∃ N, ∀ R ≥ N, f (R+p) = f R
theorem criterion (t : Nat) (ht : 2 ≤ t) (f : Nat → Nat)
    (period : ∀ R, f (R+t) = f R)
    (zero : ∀ R, f R = 0 ↔ t ∣ R) :
    Tail f t ∧ ∀ p, Tail f p → t ∣ p := by
  refine ⟨⟨0,fun R _ => period R⟩, ?_⟩
  rintro p ⟨N,h⟩
  have hd : t ∣ N*t := Nat.dvd_mul_left t N
  have le : N ≤ N*t := Nat.le_mul_of_pos_right N (by omega)
  have he := (zero (N*t+p)).mp ((h _ le).trans ((zero _).mpr hd))
  exact (Nat.dvd_add_iff_right hd).mpr he

def polygon (t R : Nat) := if R%t = 0 then 0 else 2
def network (t R : Nat) := min ((t-1)*(R%t)) (t-R%t)

theorem polygonLeast (t : Nat) (ht : 2 ≤ t) :
    Tail (polygon t) t ∧ ∀ p, Tail (polygon t) p → t ∣ p := by
  apply criterion t ht
  · intro R; simp [polygon]
  · intro R; simp [polygon, Nat.dvd_iff_mod_eq_zero]

theorem networkLeast (t : Nat) (ht : 2 ≤ t) :
    Tail (network t) t ∧ ∀ p, Tail (network t) p → t ∣ p := by
  apply criterion t ht
  · intro R; simp [network]
  · intro R
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold network
    have := Nat.mod_lt R (show t > 0 by omega)
    by_cases h : R%t = 0
    · simp [h]
    · have hpos := Nat.mul_pos (show 0 < t-1 by omega) (show 0 < R%t by omega)
      omega
#print axioms polygonLeast
#print axioms networkLeast
end Residue
