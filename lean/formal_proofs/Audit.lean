import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Guard

/-- Dual certificate. The scalar L is the size of a common blind displacement.
    A one-sided supporting plane is enough in each of two directions. -/
theorem dual {ι : Type} [Fintype ι] (g c e plus minus : ι → ℚ) (L err : ℚ)
    (pos : 0 < L)
    (hp : ∀ i, g i - e i * L ≤ plus i)
    (hm : ∀ i, -g i - e i * L ≤ minus i)
    (reconstruct : L ≤ |∑ i, c i * g i| + err * L)
    (budget : (∑ i, |c i| * e i) + err < 1) :
    ∃ i, 0 ≤ plus i ∨ 0 ≤ minus i := by
  by_contra hn
  have bound (i : ι) : |g i| ≤ e i * L := by
    have a : ¬ 0 ≤ plus i := fun h ↦ hn ⟨i, Or.inl h⟩
    have b : ¬ 0 ≤ minus i := fun h ↦ hn ⟨i, Or.inr h⟩
    apply abs_le.mpr
    constructor <;> linarith [hp i, hm i]
  have h : |∑ i, c i * g i| ≤ (∑ i, |c i| * e i) * L := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
  have he := mul_lt_mul_of_pos_right budget pos
  rw [add_mul, one_mul] at he
  linarith

variable {X Q Y : Type}
inductive Tree (Q Y : Type) where
  | leaf (b : Bool)
  | ask (q : Q) (next : Y → Tree Q Y)

def run (obs : Q → X → Y) (x : X) : Tree Q Y → Bool
  | .leaf b => b
  | .ask q next => run obs x (next (obs q x))

def path (obs : Q → X → Y) (x : X) : Tree Q Y → List Q
  | .leaf _ => []
  | .ask q next => q :: path obs x (next (obs q x))

theorem same (obs : Q → X → Y) (x z : X) (t : Tree Q Y)
    (h : ∀ q ∈ path obs x t, obs q x = obs q z) : run obs x t = run obs z t := by
  induction t with
  | leaf => rfl
  | ask q next ih =>
    simp only [path, List.forall_mem_cons] at h
    simp only [run]
    rw [← h.1]
    exact ih _ h.2

theorem adaptive (obs : Q → X → Y) (label : X → Bool) (x : X) (k : ℕ)
    (star : ∀ qs : List Q, qs.length < k → ∃ z, label x ≠ label z ∧
      ∀ q ∈ qs, obs q x = obs q z)
    (t : Tree Q Y) (ok : ∀ z, run obs z t = label z) : k ≤ (path obs x t).length := by
  by_contra h
  obtain ⟨z, ne, hz⟩ := star _ (Nat.lt_of_not_ge h)
  exact ne ((ok x).symm.trans ((same obs x z t hz).trans (ok z)))

#print axioms dual
#print axioms adaptive

/-- The measured rows as well as the terminal answer survive the move. -/
theorem follow (obs : Q → X → Y) (x z : X) (t : Tree Q Y)
    (h : ∀ q ∈ path obs x t, obs q x = obs q z) : path obs z t = path obs x t := by
  induction t with
  | leaf => rfl
  | ask q next ih =>
    simp only [path, List.forall_mem_cons] at h
    simp only [path]
    rw [← h.1, ih _ h.2]

def pair (obs : Q → X → Y) (box : ℕ → X → Prop) (score : X → ℤ)
    (t : Tree Q Y) (r : ℕ) (w : ℤ) : Prop :=
  ∃ x y, box r x ∧ box r y ∧ w ≤ score y - score x ∧
    ∀ q ∈ path obs x t, obs q x = obs q y

/-- Per-list shifts need only exist for affordable lists. They may depend on the
path. No fixed common null vector for the entire query alphabet is required. -/
theorem growth (obs : Q → X → Y) (box : ℕ → X → Prop) (score : X → ℤ)
    (allowed : List Q → Prop) (w : ℕ → ℤ) (p : ℕ) (gain : ℤ)
    (lower : ∀ r t, (∀ x, box r x → allowed (path obs x t)) → pair obs box score t r (w r))
    (upper : ∀ r, ∃ t, (∀ x, box r x → allowed (path obs x t)) ∧
      ∀ a, pair obs box score t r a → a ≤ w r)
    (nest : ∀ r x, box r x → box (r+p) x)
    (shift : ∀ r qs, allowed qs → ∀ x, box r x →
      ∃ lo hi, box (r+p) lo ∧ box (r+p) hi ∧
        score lo ≤ score x - gain ∧ score x + gain ≤ score hi ∧
        ∀ q ∈ qs, obs q lo = obs q x ∧ obs q x = obs q hi)
    (r : ℕ) : w r + 2 * gain ≤ w (r+p) := by
  obtain ⟨t, budget, top⟩ := upper (r+p)
  obtain ⟨x,y,hx,hy,gap,eq⟩ := lower r t (fun z hz ↦ budget z (nest r z hz))
  have ok := budget x (nest r x hx)
  obtain ⟨l,_,hl,_,sl,_,el⟩ := shift r _ ok x hx
  obtain ⟨_,u,_,hu,_,su,eu⟩ := shift r _ ok y hy
  apply top
  refine ⟨l,u,hl,hu,by linarith,?_⟩
  rw [follow obs x l t (fun q h ↦ (el q h).1.symm)]
  exact fun q h ↦ (el q h).1.trans ((eq q h).trans (eu q h).2)

/-- Descending nonnegative integer deficits stabilize on each residue class. -/
theorem stable (d : ℕ → ℕ) (step : ∀ i, d (i+1) ≤ d i) :
    ∃ j, ∀ k ≥ j, d k = d j := by
  classical
  have he : ∃ v, ∃ i, d i = v := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec he
  refine ⟨j, fun k hk ↦ le_antisymm ?_ ?_⟩
  · induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact le_trans (step i) ih
  · rw [hj]
    exact Nat.find_min' he ⟨k,rfl⟩

theorem periodic (w : ℕ → ℤ) (p r : ℕ) (b g : ℤ)
    (bound : ∀ i : ℕ, w (r+i*p) ≤ b + (i : ℤ)*g)
    (inc : ∀ s, w s + g ≤ w (s+p)) :
    ∃ j, ∀ i ≥ j, w (r+i*p+p) = w (r+i*p)+g := by
  let d (i : ℕ) := (b + (i : ℤ)*g - w (r+i*p)).toNat
  have eq (i : ℕ) : (d i : ℤ) = b + (i : ℤ)*g - w (r+i*p) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (bound i))
  have trans (i : ℕ) : (d (i+1) : ℤ) = b + ((i : ℤ)+1)*g - w (r+i*p+p) := by
    rw [eq, Nat.add_mul, one_mul, ← Nat.add_assoc, Int.natCast_add, Int.natCast_one]
  have h (i : ℕ) : d (i+1) ≤ d i := by
    have e : (d (i+1) : ℤ) ≤ d i := by rw [trans,eq]; linarith [inc (r+i*p)]
    omega
  obtain ⟨j,hj⟩ := stable d h
  refine ⟨j, fun i hi ↦ ?_⟩
  have z := trans i
  rw [hj (i+1) (by omega), ← hj i hi, eq] at z
  linarith

#print axioms growth
#print axioms periodic

/-- The outer ellipsoid reduction. Each normalized plane supplies two lower
bounds. Only directions inside the energy budget need a residual check. -/
theorem screen {ι : Type} [Fintype ι] (g w : ι → ℚ) (p m base : ℚ)
    (wp : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1) (box : base ≤ 1)
    (hp : ∀ i, p < 0 → g i < 1) (hm : ∀ i, m < 0 → -g i < 1)
    (check : base + ∑ i, w i * (g i)^2 ≤ 2 → 0 ≤ p ∨ 0 ≤ m) :
    0 ≤ p ∨ 0 ≤ m := by
  by_contra hn
  have a : p < 0 := lt_of_not_ge (fun h ↦ hn (Or.inl h))
  have b : m < 0 := lt_of_not_ge (fun h ↦ hn (Or.inr h))
  have h : (∑ i, w i * (g i)^2) ≤ ∑ i, w i := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_nonneg (sub_nonneg.mpr (hp i a).le) (sub_nonneg.mpr (hm i b).le)
    have h2 : (g i)^2 ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left h2 (wp i)
  apply hn
  apply check
  linarith

#print axioms screen
end Guard
open Guard
set_option autoImplicit false
namespace Cube
variable {n : ℕ} {Q : Type}
abbrev V (n : ℕ) := Fin n → ℤ
def box (r : ℕ) (x : V n) := ∀ j, -(r:ℤ) ≤ x j ∧ x j ≤ r
def blind (obs : Q → V n →+ ℤ) (l : List Q) (x : V n) :=
  ∀ q ∈ l, obs q x = 0

structure Ray (obs : Q → V n →+ ℤ) (l : List Q) where
 r : ℕ
 x : V n
 pos : 0 < r
 inside : box r x
 ker : blind obs l x

variable {obs : Q → V n →+ ℤ} {l : List Q}
def rate (g : V n →+ ℤ) (v : Ray obs l) : ℚ := (g v.x : ℚ) / v.r

theorem attained (obs : Q → V n →+ ℤ) (l : List Q) (g : V n →+ ℤ) :
    ∃ a : Ray obs l, ∀ b : Ray obs l, rate g b ≤ rate g a := by
  classical
  by_contra! h
  have pick (a : Ray obs l) : ∃ b : Ray obs l, rate g a < rate g b ∧
      ∀ c : Ray obs l, rate g a < rate g c → b.r ≤ c.r := by
    have e : ∃ k, ∃ b : Ray obs l, b.r = k ∧ rate g a < rate g b := by
      obtain ⟨b,hb⟩ := h a
      exact ⟨_,b,rfl,hb⟩
    obtain ⟨b,hb,hg⟩ := Nat.find_spec e
    exact ⟨b,hg,fun c hc ↦ hb.le.trans (Nat.find_min' e ⟨c,rfl,hc⟩)⟩
  choose f hf using pick
  let z : Ray obs l := ⟨1,0,by decide,by intro j; simp,by intro q _; simp⟩
  let s : ℕ → Ray obs l := Nat.rec z (fun _ a ↦ f a)
  have mono : StrictMono (fun i ↦ rate g (s i)) :=
    strictMono_nat_of_lt_succ (fun i ↦ (hf (s i)).1)
  let code (a : Ray obs l) : ℕ × (Fin n → ℕ × ℕ) :=
    (a.r,fun j ↦ (((a.r:ℤ)+a.x j).toNat,((a.r:ℤ)-a.x j).toNat))
  obtain ⟨i,j,hij,H⟩ := wellQuasiOrdered_le (fun k ↦ code (s k))
  let a := s i
  let b := s j
  have hr : a.r ≤ b.r := H.1
  have hb : ∀ t, -(↑b.r - (a.r:ℤ)) ≤ b.x t - a.x t ∧
      b.x t - a.x t ≤ (↑b.r - (a.r:ℤ)) := by
    intro t
    have u : ((a.r:ℤ)+a.x t).toNat ≤ ((b.r:ℤ)+b.x t).toNat := (H.2 t).1
    have v : ((a.r:ℤ)-a.x t).toNat ≤ ((b.r:ℤ)-b.x t).toNat := (H.2 t).2
    have := a.inside t
    have := b.inside t
    omega
  have lt : rate g a < rate g b := mono hij
  have hp : a.r < b.r := by
    by_contra! hle
    have he : a.x = b.x := funext (fun t ↦ by have := hb t; omega)
    simp only [rate,he,le_antisymm hr hle,lt_self_iff_false] at lt
  let c : Ray obs l := ⟨b.r-a.r,b.x-a.x,by omega,by
    intro t
    simp only [Pi.sub_apply,Int.natCast_sub hr]
    exact hb t,by
    intro q hq
    rw [map_sub,a.ker q hq,b.ker q hq,sub_zero]⟩
  have better : rate g b < rate g c := by
    have ha : (0:ℚ) < a.r := by exact_mod_cast a.pos
    have hbb : (0:ℚ) < b.r := by exact_mod_cast b.pos
    have hc : (0:ℚ) < c.r := by exact_mod_cast c.pos
    have h1 := (div_lt_div_iff₀ ha hbb).mp lt
    apply (div_lt_div_iff₀ hbb hc).mpr
    simp only [c,map_sub,Int.cast_sub,Nat.cast_sub hr]
    linarith
  cases j with
  | zero => omega
  | succ k =>
    have hbc : (s (k+1)).r ≤ c.r := (hf (s k)).2 c (lt_trans (mono (Nat.lt_succ_self k)) better)
    change b.r ≤ b.r - a.r at hbc
    have := a.pos
    omega
end Cube
open Guard
set_option autoImplicit false
namespace Cube
variable {n : ℕ} {Q : Type}
structure Step (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q))
    (p : ℕ) (d : ℤ) : Prop where
 pos : 0 < p
 nonneg : 0 ≤ d
 witness : ∀ l ∈ L, ∃ x, box p x ∧ blind obs l x ∧ d ≤ g x
 tight : ∃ l ∈ L, ∀ r x, box r x → blind obs l x → (p:ℤ)*g x ≤ (r:ℤ)*d

theorem makeStep (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q))
    (ne : L.Nonempty) : ∃ p d, Step obs g L p d := by
  classical
  choose v hv using fun l ↦ attained obs l g
  obtain ⟨a,ma,low⟩ := L.exists_min_image (fun l ↦ rate g (v l)) ne
  let p := ∏ l ∈ L, (v l).r
  have hp : 0 < p := Finset.prod_pos (fun l _ ↦ (v l).pos)
  have ex (l) (hl : l ∈ L) : ∃ x, box p x ∧ blind obs l x ∧
      (g x : ℚ) = (p:ℚ) * rate g (v l) := by
    obtain ⟨k,hk⟩ : (v l).r ∣ p := Finset.dvd_prod_of_mem _ hl
    have pr := (v l).pos
    refine ⟨k • (v l).x,?_,?_,?_⟩
    · intro j
      have u := (v l).inside j
      rw [hk,Pi.smul_apply, nsmul_eq_mul,Int.natCast_mul]
      constructor <;> nlinarith
    · intro q hq
      rw [map_nsmul,(v l).ker q hq,nsmul_eq_mul,mul_zero]
    · have hq : (0:ℚ) < (v l).r := by exact_mod_cast pr
      rw [map_nsmul,nsmul_eq_mul,hk,rate]
      push_cast
      field_simp
  obtain ⟨y,_,_,hy⟩ := ex a ma
  have bound (r) (x) (hx : box r x) (h : blind obs a x) :
      (p:ℤ)*g x ≤ (r:ℤ)*g y := by
    by_cases hr : r = 0
    · have ez : x = 0 := funext (fun j ↦ by
        have := hx j
        simp only [Pi.zero_apply]
        omega)
      simp [hr,ez]
    have pr : 0 < r := Nat.pos_of_ne_zero hr
    have z := hv a ⟨r,x,pr,hx,h⟩
    change (g x:ℚ) / (r:ℚ) ≤ rate g (v a) at z
    have rz : (0:ℚ) < r := by exact_mod_cast pr
    have t := mul_le_mul_of_nonneg_left ((div_le_iff₀ rz).mp z) (Nat.cast_nonneg (α:=ℚ) p)
    rw [← mul_assoc, ← hy,mul_comm (g y:ℚ)] at t
    exact_mod_cast t
  refine ⟨p,g y,hp,?_,?_,a,ma,bound⟩
  · have t := bound 1 0 (by intro j; simp) (by intro q _; simp)
    simpa using t
  · intro l hl
    obtain ⟨x,hx,hk,eq⟩ := ex l hl
    refine ⟨x,hx,hk,?_⟩
    have z := mul_le_mul_of_nonneg_left (low l hl) (Nat.cast_nonneg (α:=ℚ) p)
    change (p:ℚ)*rate g (v a) ≤ (p:ℚ)*rate g (v l) at z
    rw [← hy,← eq] at z
    exact_mod_cast z
#print axioms makeStep
end Cube
open Guard
set_option autoImplicit false
namespace Cube
variable {n : ℕ} {Q : Type}
abbrev T (Q : Type) := Tree Q ℤ
def readQ (obs : Q → V n →+ ℤ) (q : Q) (x : V n) := obs q x
def fixed : List Q → T Q
  | [] => .leaf false
  | a::l => .ask a (fun _ ↦ fixed l)
theorem list_path (obs : Q → V n →+ ℤ) (x : V n) (l : List Q) :
    path (readQ obs) x (fixed l) = l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [fixed,path,ih]

variable {obs : Q → V n →+ ℤ} {g : V n →+ ℤ} {L : Finset (List Q)}
  {p : ℕ} {d : ℤ}

def family (obs : Q → V n →+ ℤ) (L : Finset (List Q)) (static : Bool) (t : T Q) :=
  (∀ x, path (readQ obs) x t ∈ L) ∧ (static = true → ∃ l, t = fixed l)
def cap (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q)) (static : Bool)
    (r : ℕ) (u : ℤ) :=
  ∃ t, family obs L static t ∧ ∀ a, pair (readQ obs) box g t r a → a ≤ u

theorem upper (S : Step obs g L p d) (st : Bool) (r : ℕ) :
    ∃ t, family obs L st t ∧
    ∀ a, pair (readQ obs) box g t r a → (p:ℤ)*a ≤ 2*r*d := by
  obtain ⟨l,hl,b⟩ := S.tight
  refine ⟨fixed l,⟨fun x ↦ by rw [list_path]; exact hl,fun _ ↦ ⟨l,rfl⟩⟩,?_⟩
  rintro a ⟨x,y,hx,hy,hxy,eq⟩
  rw [list_path] at eq
  have hb : box (r+r) (y-x) := by
    intro i
    have := hx i
    have := hy i
    simp only [Pi.sub_apply]
    omega
  have he : blind obs l (y-x) := by
    intro q hq
    rw [map_sub,sub_eq_zero]
    exact (eq q hq).symm
  have h := b _ _ hb he
  rw [map_sub,Int.natCast_add] at h
  have hh := mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg p)
  linarith

theorem optimum (S : Step obs g L p d) (st : Bool) (r : ℕ) :
    ∃ w, cap obs g L st r w ∧
    (∀ t, family obs L st t → pair (readQ obs) box g t r w) ∧
    (p:ℤ)*w ≤ 2*r*d := by
  have hp := S.pos
  have zero (t : T Q) : pair (readQ obs) box g t r 0 :=
    ⟨0,0,by intro j; simp,by intro j; simp,by simp,fun _ _ ↦ rfl⟩
  obtain ⟨t,mt,ht⟩ := upper S st r
  have ex : ∃ w, cap obs g L st r w := by
    refine ⟨2*r*d,t,mt,fun a ha ↦ ?_⟩
    have h := ht a ha
    by_cases h0 : 0 ≤ a
    · have h1 : (1:ℤ) ≤ p := by omega
      nlinarith
    · have := ht 0 (zero t)
      nlinarith
  obtain ⟨w,hw,minw⟩ := Int.exists_least_of_bdd (P:=cap obs g L st r)
    ⟨0,by rintro z ⟨u,_,hu⟩; exact hu 0 (zero u)⟩ ex
  have low (u) (mu : family obs L st u) : pair (readQ obs) box g u r w := by
    by_contra hn
    have h1 : cap obs g L st r (w-1) := by
      refine ⟨u,mu,?_⟩
      rintro a ⟨x,y,hx,hy,hxy,eq⟩
      have h : ¬ w ≤ g y - g x := fun he ↦ hn ⟨x,y,hx,hy,he,eq⟩
      omega
    have := minw _ h1
    omega
  exact ⟨w,hw,low,ht w (low t mt)⟩

theorem increment (S : Step obs g L p d) (st : Bool) (r : ℕ) (w u : ℤ)
    (low : ∀ t, family obs L st t → pair (readQ obs) box g t r w)
    (high : cap obs g L st (r+p) u) : w+2*d ≤ u := by
  obtain ⟨t,mt,ht⟩ := high
  obtain ⟨x,y,hx,hy,hxy,eq⟩ := low t mt
  obtain ⟨z,hz,hk,hg⟩ := S.witness _ (mt.1 x)
  have he : ∀ q ∈ path (readQ obs) x t, readQ obs q x = readQ obs q (x-z) := by
    intro q hq
    simp [readQ,map_sub,hk q hq]
  apply ht
  refine ⟨x-z,y+z,?_,?_,?_,?_⟩
  · intro j
    have := hx j
    have := hz j
    simp only [Pi.sub_apply]
    omega
  · intro j
    have := hy j
    have := hz j
    simp only [Pi.add_apply]
    omega
  · rw [map_add,map_sub]; omega
  · rw [follow _ _ _ _ he]
    intro q hq
    rw [← he q hq,eq q hq]
    simp [readQ,map_add,hk q hq]
end Cube
open Guard
set_option autoImplicit false
namespace Cube
variable {n : ℕ} {Q : Type}
def optimalWidth (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q))
    (st : Bool) (w : ℕ → ℤ) :=
  ∀ r, cap obs g L st r (w r) ∧ ∀ t, family obs L st t →
    pair (readQ obs) box g t r (w r)

theorem common (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q))
    (ne : L.Nonempty) :
    ∃ p d, Step obs g L p d ∧ ∀ st : Bool, ∃ w : ℕ → ℤ,
      optimalWidth obs g L st w ∧
      (∀ r : ℕ, (p:ℤ)*w r ≤ 2*r*d) ∧
      (∀ r, w r + 2*d ≤ w (r+p)) ∧
      (∀ k : ℕ, w (k*p) = 2*k*d) ∧
      ∃ N, ∀ r ≥ N, w (r+p) = w r + 2*d := by
  classical
  obtain ⟨p,d,S⟩ := makeStep obs g L ne
  refine ⟨p,d,S,?_⟩
  intro st
  choose w hw using optimum S st
  have hp : (0:ℤ) < p := by exact_mod_cast S.pos
  have inc (r) := increment S st r (w r) (w (r+p)) (hw r).2.1 (hw (r+p)).1
  refine ⟨w,fun r ↦ ⟨(hw r).1,(hw r).2.1⟩,fun r ↦ (hw r).2.2,inc,?_,?_⟩
  · intro k
    have top : w (k*p) ≤ 2*k*d := by
      apply (mul_le_mul_iff_right₀ hp).mp
      have h := (hw (k*p)).2.2
      rw [Int.natCast_mul] at h
      linarith
    apply le_antisymm top
    clear top
    induction k with
    | zero =>
      obtain ⟨t,_,ht⟩ := (hw (0*p)).1
      simpa using ht 0 ⟨0,0,by intro j; simp,by intro j; simp,by simp,fun _ _ ↦ rfl⟩
    | succ k ih =>
      rw [Nat.succ_mul,Int.natCast_succ]
      linarith [inc (k*p)]
  · have bound (r i : ℕ) : w (r+i*p) ≤ 2*r*d + (i:ℤ)*(2*d) := by
      apply (mul_le_mul_iff_right₀ hp).mp
      have h := (hw (r+i*p)).2.2
      rw [Int.natCast_add,Int.natCast_mul] at h
      have h1 : (1:ℤ) ≤ p := by omega
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Int.natCast_nonneg r) S.nonneg)
      linarith
    choose j hj using fun r ↦ periodic w p r (2*r*d) (2*d) (bound r) inc
    let m := (Finset.range p).sup j
    refine ⟨m*p,?_⟩
    intro r hr
    have h1 : j (r%p) ≤ m :=
      Finset.le_sup (f:=j) (Finset.mem_range.mpr (Nat.mod_lt r S.pos))
    have h2 := (Nat.le_div_iff_mul_le S.pos).mpr hr
    have h := hj (r%p) (r/p) (le_trans h1 h2)
    rwa [Nat.mul_comm (r/p) p,Nat.mod_add_div] at h
#print axioms common
end Cube
set_option autoImplicit false
namespace Gap
abbrev X := ℤ × ℤ × ℤ
def inside (r : ℤ) (x : X) := (-r ≤ x.1 ∧ x.1 ≤ r) ∧
  (-r ≤ x.2.1 ∧ x.2.1 ≤ r) ∧ (-r ≤ x.2.2 ∧ x.2.2 ≤ r)
def a (x : X) := x.1 + x.2.1
def b (x : X) := x.1 + x.2.2
def c (m : ℤ) (x : X) := (m-1)*x.1 + 2*m*x.2.1 + (m+1)*x.2.2
def special (m v : ℤ) := ∃ k : ℤ, v = m*(2*k+1)
def full (r : ℤ) (f g : X → ℤ) :=
  ∃ x y, inside r x ∧ inside r y ∧ f x = f y ∧ g x = g y ∧ y.1-x.1 = 2*r

open scoped Classical
theorem separation (m k l r : ℤ) (hm : 0 < m) (hk : m=2*k)
    (hl : 0 ≤ l) (hr : r=m*l+k) :
    full r a b ∧ full r a (c m) ∧ full r b (c m) ∧
    ∀ x y, inside r x → inside r y → c m x = c m y →
      (if special m (c m x) then a x = a y else b x = b y) →
        y.1-x.1 ≤ 2*m*l := by
  have hml := mul_nonneg hm.le hl
  have rr : 0 ≤ r := by omega
  have double : 2*r=m*(2*l+1) := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨(-r,r,r),(r,-r,-r),?_⟩
    simp only [inside,a,b]; omega
  · refine ⟨(-r,r,-r),(r,-r,r),?_⟩
    simp only [inside,a,c]; refine ⟨by omega,by omega,by ring,by ring,by ring⟩
  · have hh : l+1 ≤ r := by nlinarith
    refine ⟨(-r,-l-1,r),(r,l,-r),?_⟩
    simp only [inside,b,c]; refine ⟨by omega,by omega,by ring,by linarith,by ring⟩
  intro x y hx hy hc test
  unfold inside at hx hy
  by_contra! h
  have near : 2*r-m < y.1-x.1 := by linarith
  split at test
  next sp =>
    obtain ⟨j,hj⟩ := sp
    unfold a at test
    have eq : y.2.2-x.2.2=y.1-x.1 := by
      apply mul_left_cancel₀ (show m+1 ≠ 0 by omega)
      unfold c at hc
      linarith [congrArg (fun z : ℤ ↦ 2*m*z) test]
    have div : m ∣ x.2.2-x.1 := by
      refine ⟨2*j+1-x.1-2*x.2.1-x.2.2,?_⟩
      unfold c at hj
      linarith
    have same : x.2.2=x.1 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h1|h1
      · have d := Int.le_of_dvd (show 0 < x.1-x.2.2 by omega) (by
          rw [← neg_sub];exact dvd_neg.mpr div : m ∣ x.1-x.2.2)
        omega
      · have d := Int.le_of_dvd (show 0 < x.2.2-x.1 by omega) div
        omega
    have bad : 2*(x.1+x.2.1)=2*j+1 := by
      apply mul_left_cancel₀ (ne_of_gt hm)
      unfold c at hj
      rw [same] at hj
      linarith
    omega
  next ns =>
    unfold b at test
    have mul : y.1-x.1=m*(y.2.1-x.2.1) := by
      unfold c at hc
      linarith [congrArg (fun z : ℤ ↦ (m+1)*z) test]
    have hh : 2*l < y.2.1-x.2.1 := by
      apply (mul_lt_mul_iff_right₀ hm).mp
      linarith
    have big := mul_le_mul_of_nonneg_left (show 2*l+1 ≤ y.2.1-x.2.1 by omega) hm.le
    have xx : x.1 = -r := by linarith
    have zz : x.2.2 = r := by linarith
    apply ns
    refine ⟨x.2.1+l,?_⟩
    unfold c
    rw [xx,zz]
    linarith
#print axioms separation
end Gap
set_option autoImplicit false
open scoped Classical
namespace Gap
inductive Idx where | A | B | C
def q (m : ℤ) : Idx → X → ℤ
  | .A => a
  | .B => b
  | .C => c m

def feasible (m r : ℤ) (st : Bool) (w : ℤ) :=
  ∃ (i : Idx) (f : ℤ → Idx), (st = true → ∀ u, f u = f 0) ∧
   ∀ x y, inside r x → inside r y → q m i x = q m i y →
    q m (f (q m i x)) x = q m (f (q m i x)) y → y.1-x.1 ≤ w
def opt (m r : ℤ) (st : Bool) (w : ℤ) :=
  feasible m r st w ∧ ∀ z, feasible m r st z → w ≤ z

theorem attainedWidth (m r : ℤ) (st : Bool) (hr : 0 ≤ r) :
    ∃ w, opt m r st w := by
  apply Int.exists_least_of_bdd (P:=feasible m r st)
  · refine ⟨0,?_⟩
    rintro z ⟨i,f,_,h⟩
    have e : inside r (0,0,0) := by simp [inside,hr]
    simpa using h _ _ e e rfl rfl
  · exact ⟨2*r,.A,fun _ ↦ .B,fun _ _ ↦ rfl,fun x y hx hy _ _ ↦ by
      unfold inside at hx hy;omega⟩

theorem centred (m r t l : ℤ) (hm : 0 < m) (hl : 0 ≤ l)
    (ht : t=m*l) (hr : t ≤ r) (i j : Idx) :
    ∃ x y, inside r x ∧ inside r y ∧
      q m i x = 0 ∧ q m i y = 0 ∧ q m j x = q m j y ∧ y.1-x.1 = 2*t := by
  have hh : l ≤ t := by nlinarith
  cases i <;> cases j
  all_goals first
   | (refine ⟨(-t,t,t),(t,-t,-t),?_⟩; simp only [inside,q,a,b,c]; solve | omega)
   | (refine ⟨(-t,t,-t),(t,-t,t),?_⟩; simp only [inside,q,a,b,c]
      exact ⟨by omega,by omega,by linarith,by linarith,by linarith,by linarith⟩)
   | (refine ⟨(-t,-l,t),(t,l,-t),?_⟩; simp only [inside,q,b,c]
      exact ⟨by omega,by omega,by linarith,by linarith,by linarith,by ring⟩)

theorem lower (m r l : ℤ) (hm : 0 < m) (hl : 0 ≤ l)
    (hr : m*l ≤ r) (w : ℤ) (st : Bool) (o : feasible m r st w) : 2*m*l ≤ w := by
  obtain ⟨i,f,_,h⟩ := o
  obtain ⟨x,y,hx,hy,e,d,j,g⟩ := centred m r (m*l) l hm hl rfl hr i (f 0)
  have z := h x y hx hy (e.trans d.symm) (by rw [e];exact j)
  linarith

theorem both (m k l r s w : ℤ) (hm : 0 < m) (hk : m=2*k)
    (hl : 0 ≤ l) (hr : r=m*l+k) (os : opt m r true s) (oa : opt m r false w) :
    s=2*r ∧ w=2*m*l ∧ s-w=m := by
  obtain ⟨ab,ac,bc,u⟩ := separation m k l r hm hk hl hr
  have hi : s ≤ 2*r := os.2 _ ⟨.A,fun _ ↦ .B,fun _ _ ↦ rfl,fun x y hx hy _ _ ↦ by
    unfold inside at hx hy;omega⟩
  have lo : 2*r ≤ s := by
    obtain ⟨i,f,z,h⟩ := os.1
    have e (x y) (hx : inside r x) (hy : inside r y) (a1 : q m i x = q m i y)
        (b1 : q m (f 0) x = q m (f 0) y) := h x y hx hy a1 (by rw [z rfl];exact b1)
    generalize f 0 = j at e
    obtain ⟨x,y,hx,hy,ax,bx,dx⟩ := ab
    obtain ⟨v,u,hv,hu,av,cv,dv⟩ := ac
    obtain ⟨p,t,hp,ht,bp,cp,dp⟩ := bc
    cases i <;> cases j <;> simp only [q] at e
    all_goals first
     | exact dx ▸ e x y hx hy ax ax
     | exact dx ▸ e x y hx hy ax bx
     | exact dx ▸ e x y hx hy bx ax
     | exact dx ▸ e x y hx hy bx bx
     | exact dv ▸ e v u hv hu av cv
     | exact dv ▸ e v u hv hu cv av
     | exact dv ▸ e v u hv hu cv cv
     | exact dp ▸ e p t hp ht bp cp
     | exact dp ▸ e p t hp ht cp bp
  have top : w ≤ 2*m*l := by
    apply oa.2
    refine ⟨.C,fun v ↦ if special m v then .A else .B,by simp,?_⟩
    intro x y hx hy e he
    apply u x y hx hy e
    by_cases h : special m (c m x) <;> simpa [q,h] using he
  have low := lower m r l hm hl (by omega) w false oa.1
  constructor
  · omega
  constructor
  · omega
  · linarith
#print axioms both
end Gap
open scoped Classical
set_option autoImplicit false
namespace Gap

theorem upperall (m r w : ℤ) (st : Bool) (o : opt m r st w) : w ≤ 2*r :=
  o.2 _ ⟨.A,fun _ ↦ .B,fun _ _ ↦ rfl,fun x y hx hy _ _ ↦ by
    unfold inside at hx hy;omega⟩

theorem limit (m r w : ℤ) (_hm : 0 < m) (st : Bool) (o : opt m r st w)
    (e : w = 2*r) : m ∣ 2*r := by
  by_contra hn
  have h : w ≤ 2*r-1 := by
    apply o.2
    refine ⟨.B,fun _ ↦ .C,fun _ _ ↦ rfl,?_⟩
    intro x y hx hy eq eq'
    simp only [q,b,c] at eq eq'
    unfold inside at hx hy
    by_contra! h
    apply hn
    refine ⟨y.2.1-x.2.1,?_⟩
    have := show y.1-x.1=2*r by omega
    linarith [congrArg (fun z : ℤ ↦ (m+1)*z) eq]
  omega

theorem zeros (m k r s w : ℤ) (hm : 0 < m) (hk : m=2*k) (hr : 0 ≤ r)
    (os : opt m r true s) (oa : opt m r false w) :
    (s=2*r ↔ k ∣ r) ∧ (w=2*r ↔ m ∣ r) := by
  have base (h : m ∣ r) : s=2*r ∧ w=2*r := by
    obtain ⟨l,hl⟩ := h
    have hn : 0 ≤ l := nonneg_of_mul_nonneg_right (hl ▸ hr : 0 ≤ m*l) hm
    have a1 := lower m r l hm hn hl.ge s true os.1
    have a2 := lower m r l hm hn hl.ge w false oa.1
    constructor <;> linarith [upperall _ _ _ _ os,upperall _ _ _ _ oa]
  have dich (h : k ∣ r) : (m ∣ r) ∨ (s=2*r ∧ s-w=m) := by
    obtain ⟨j,hj⟩ := h
    have hj0 : 0 ≤ j := nonneg_of_mul_nonneg_right (hj ▸ hr : 0 ≤ k*j) (by omega)
    by_cases hz : j%2=0
    · left;exact ⟨j/2,by rw [hj,hk,mul_comm 2 k,mul_assoc,show 2*(j/2)=j by omega]⟩
    right
    have hh : r=m*(j/2)+k := by
      rw [hj,hk];nth_rw 1 [show j=2*(j/2)+1 by omega];ring
    have res := both m k (j/2) r s w hm hk (by omega) hh os oa
    exact ⟨res.1,res.2.2⟩
  have half (h : m ∣ 2*r) : k ∣ r := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,by rw [hk,mul_assoc] at hj;omega⟩
  constructor
  · constructor
    · exact fun h ↦ half (limit m r s hm true os h)
    intro h
    rcases dich h with d|d
    · exact (base d).1
    · exact d.1
  constructor
  · intro h
    rcases dich (half (limit m r w hm false oa h)) with d|d
    · exact d
    · omega
  · exact fun h ↦ (base h).2

def plus (x u : X) : X := (x.1+u.1,x.2.1+u.2.1,x.2.2+u.2.2)
theorem addin {r s : ℤ} {x u : X} (h : inside r x) (g : inside s u) :
    inside (r+s) (plus x u) := by
  unfold inside at *
  simp only [plus];omega
theorem addq (m : ℤ) (i : Idx) (x u : X) :
    q m i (plus x u) = q m i x + q m i u := by
  cases i <;> simp only [q,a,b,c,plus] <;> ring
theorem rise (m r w z : ℤ) (hm : 0 < m) (st : Bool)
    (o : opt m r st w) (oz : opt m (r+m) st z) : w+2*m ≤ z := by
  obtain ⟨i,f,hf,top⟩ := oz.1
  have h : w ≤ z-2*m := by
    apply o.2
    refine ⟨i,f,hf,?_⟩
    intro x y hx hy e h2
    obtain ⟨u,v,hu,hv,eu,ev,es,g⟩ :=
      centred m m m 1 hm (by decide) (by ring) le_rfl i (f (q m i x))
    have hh := top _ _ (addin hx hu) (addin hy hv)
      (by rw [addq,addq,eu,ev,e])
      (by rw [addq m i,eu,add_zero,addq,addq,es,h2])
    simp only [plus] at hh
    omega
  omega
#print axioms zeros
#print axioms rise
end Gap
set_option autoImplicit false
open scoped Classical
namespace Gap

theorem staticRise (m k r w z : ℤ) (hm : 0 < m) (hk : m=2*k)
    (o : opt m r true w) (oz : opt m (r+k) true z) : w+2*k ≤ z := by
  obtain ⟨i,f,hf,top⟩ := oz.1
  obtain ⟨ab,ac,bc,_⟩ := separation m k 0 k hm hk le_rfl (by ring)
  have ex (i j : Idx) : full k (q m i) (q m j) := by
    obtain ⟨x,y,hx,hy,ax,bx,dx⟩ := ab
    obtain ⟨v,u,hv,hu,av,cv,dv⟩ := ac
    obtain ⟨p,t,hp,ht,bp,cp,dp⟩ := bc
    cases i <;> cases j <;> simp only [q]
    all_goals first
     | exact ⟨x,y,hx,hy,ax,ax,dx⟩
     | exact ⟨x,y,hx,hy,ax,bx,dx⟩
     | exact ⟨x,y,hx,hy,bx,ax,dx⟩
     | exact ⟨x,y,hx,hy,bx,bx,dx⟩
     | exact ⟨v,u,hv,hu,av,cv,dv⟩
     | exact ⟨v,u,hv,hu,cv,av,dv⟩
     | exact ⟨v,u,hv,hu,cv,cv,dv⟩
     | exact ⟨p,t,hp,ht,bp,cp,dp⟩
     | exact ⟨p,t,hp,ht,cp,bp,dp⟩
  obtain ⟨u,v,hu,hv,eu,ev,g⟩ := ex i (f 0)
  have h : w ≤ z-2*k := by
    apply o.2
    refine ⟨i,f,hf,?_⟩
    intro x y hx hy e h2
    rw [hf rfl] at h2
    have hh := top _ _ (addin hx hu) (addin hy hv)
      (by rw [addq,addq,eu,e])
      (by rw [hf rfl,addq,addq,ev,h2])
    simp only [plus] at hh
    omega
  omega

def tail (w : ℕ → ℤ) (p : ℕ) := ∃ N, ∀ r ≥ N, w (r+p) = w r + 2*p
def least (w : ℕ → ℤ) (p : ℕ) := 0 < p ∧ tail w p ∧ ∀ t, tail w t → p ∣ t

theorem criterion (w : ℕ → ℤ) (p : ℕ) (hp : 0 < p)
    (z : ∀ r : ℕ, w r = 2*r ↔ (p:ℤ) ∣ (r:ℤ))
    (top : ∀ r : ℕ, w r ≤ 2*r)
    (add : ∀ r : ℕ, w r + 2*p ≤ w (r+p)) : least w p := by
  constructor
  · exact hp
  constructor
  · have h (r i : ℕ) : w (r+i*p) ≤ 2*r+(i:ℤ)*(2*p) := by
      have hh := top (r+i*p)
      rw [Int.natCast_add,Int.natCast_mul] at hh
      linarith
    choose j hj using fun r ↦ Guard.periodic w p r (2*r) (2*p) (h r) add
    let m := (Finset.range p).sup j
    refine ⟨m*p,?_⟩
    intro r hr
    have h1 : j (r%p) ≤ m :=
      Finset.le_sup (f:=j) (Finset.mem_range.mpr (Nat.mod_lt r hp))
    have h2 := (Nat.le_div_iff_mul_le hp).mpr hr
    have he := hj (r%p) (r/p) (le_trans h1 h2)
    rwa [Nat.mul_comm (r/p) p,Nat.mod_add_div] at he
  rintro t ⟨N,hN⟩
  have hn := hN (p*N) (Nat.le_mul_of_pos_left N hp)
  have d : (p:ℤ) ∣ ((p*N:ℕ):ℤ) := by rw [Int.natCast_mul];exact dvd_mul_right _ _
  rw [(z _).mpr d] at hn
  have e : (p:ℤ) ∣ ((p*N+t:ℕ):ℤ) := (z _).mp (by rw [hn,Int.natCast_add];ring)
  rw [Int.natCast_add] at e
  have zz : (p:ℤ) ∣ (t:ℤ) := (dvd_add_right d).mp e
  exact_mod_cast zz

theorem doubling (k : ℕ) (hk : 0 < k) :
    ∃ s w : ℕ → ℤ, (∀ r : ℕ, opt (2*k) r true (s r) ∧ opt (2*k) r false (w r)) ∧
      least s k ∧ least w (2*k) := by
  have hm : (0:ℤ) < 2*k := by omega
  choose s hs using fun r : ℕ ↦ attainedWidth (2*k) r true (Int.natCast_nonneg r)
  choose w hw using fun r : ℕ ↦ attainedWidth (2*k) r false (Int.natCast_nonneg r)
  have h (r : ℕ) := zeros (2*k) k r _ _ hm rfl (Int.natCast_nonneg r) (hs r) (hw r)
  refine ⟨s,w,fun r ↦ ⟨hs r,hw r⟩,?_,?_⟩
  · apply criterion s k hk (fun r ↦ (h r).1) (fun r ↦ upperall _ _ _ _ (hs r))
    intro r
    exact staticRise _ _ _ _ _ hm rfl (hs r) (by rw [← Int.natCast_add]; exact hs _)
  · apply criterion w (2*k) (by omega) (fun r ↦ by push_cast;exact (h r).2)
      (fun r ↦ upperall _ _ _ _ (hw r))
    intro r
    push_cast
    apply rise _ _ _ _ hm false (hw r)
    simpa using hw (r+2*k)
#print axioms doubling
#print axioms both
#print axioms attainedWidth
end Gap
set_option autoImplicit false
namespace Onset
-- For a homogeneous certificate cone, scaled extremal rays in one
-- Caratheodory representation. Removing k copies remains feasible.
theorem finiteBound (D B p : ℕ) (g : ℤ) (w : ℕ → ℤ) (_hp : 0 < p)
    (slope : ∀ i, w i + g ≤ w (i+p))
    (decomp : ∀ R, ∃ h m : Fin D → ℕ,
      (∀ j, 1 ≤ h j ∧ h j ≤ B) ∧
      R ≤ ∑ j, (m j+1)*h j ∧
      ∀ j, p ≤ m j → p*h j ≤ R ∧ w R ≤ w (R-p*h j) + (h j:ℤ)*g) :
    ∀ r > D*p*B, w (r+p) = w r + g := by
  intro r hr
  obtain ⟨h,m,H,large,remove⟩ := decomp (r+p)
  have ex : ∃ j, p ≤ m j := by
    by_contra! hno
    have e : (∑ j, (m j+1)*h j) ≤ ∑ _j : Fin D, p*B :=
      Finset.sum_le_sum (fun j _ ↦ Nat.mul_le_mul (hno j) (H j).2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at e
    rw [← Nat.mul_assoc] at e
    omega
  obtain ⟨j,hj⟩ := ex
  obtain ⟨e,top⟩ := remove j hj
  have rep (i k : ℕ) : w i + (k:ℤ)*g ≤ w (i+p*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Int.natCast_succ]
      linarith [slope (i+p*k)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (H j).1
  rw [hk,Nat.mul_add,Nat.mul_one] at e top
  have t := rep (r+p-(p+p*k)) k
  rw [show r+p-(p+p*k)+p*k=r by omega] at t
  rw [Int.natCast_add,Int.natCast_one] at top
  linarith [slope r]
#print axioms finiteBound
end Onset
set_option autoImplicit false
open Guard
namespace Cube
variable {n : ℕ} {Q : Type} {obs : Q → V n →+ ℤ} {g : V n →+ ℤ}
  {L : Finset (List Q)} {s w : ℕ → ℤ}
theorem fixedMem {l : List Q} (h : l ∈ L) :
    family obs L true (fixed l) :=
  ⟨fun x ↦ by rw [list_path]; exact h,fun _ ↦ ⟨l,rfl⟩⟩

theorem comp (os : optimalWidth obs g L true s) (oa : optimalWidth obs g L false w)
    (r : ℕ) : w r ≤ s r := by
  obtain ⟨t,h,u⟩ := (os r).1
  exact u _ ((oa r).2 t ⟨h.1,by simp⟩)

theorem staticAdd (os : optimalWidth obs g L true s) (r k : ℕ) :
    s r + s k ≤ s (r+k) := by
  obtain ⟨t,h,u⟩ := (os (r+k)).1
  obtain ⟨l,rfl⟩ := h.2 rfl
  obtain ⟨x,y,hx,hy,e,eq⟩ := (os r).2 (fixed l) h
  obtain ⟨v,z,hv,hz,j,jq⟩ := (os k).2 (fixed l) h
  rw [list_path] at eq jq
  apply u
  refine ⟨x+v,y+z,?_,?_,?_,?_⟩
  · intro i
    have := hx i
    have := hv i
    simp only [Pi.add_apply];omega
  · intro i
    have := hy i
    have := hz i
    simp only [Pi.add_apply];omega
  · rw [map_add,map_add];omega
  · rw [list_path]
    intro q hq
    unfold readQ at *
    rw [map_add,map_add,eq q hq,jq q hq]

theorem doubleAdd (os : optimalWidth obs g L true s) (oa : optimalWidth obs g L false w)
    (r k : ℕ) : w r + 2*s k ≤ w (r+2*k) := by
  obtain ⟨t,h,u⟩ := (oa (r+2*k)).1
  obtain ⟨x,y,hx,hy,e,eq⟩ := (oa r).2 t h
  obtain ⟨v,z,hv,hz,j,jq⟩ := (os k).2 _ (fixedMem (h.1 x))
  rw [list_path] at jq
  have he : ∀ q ∈ path (readQ obs) x t, readQ obs q x = readQ obs q (x+(v-z)) := by
    intro q hq
    unfold readQ at *
    rw [map_add,map_sub,jq q hq,sub_self,add_zero]
  apply u
  refine ⟨x+(v-z),y+(z-v),?_,?_,?_,?_⟩
  · intro i
    have := hx i
    have := hv i
    have := hz i
    simp only [Pi.add_apply,Pi.sub_apply];omega
  · intro i
    have := hy i
    have := hv i
    have := hz i
    simp only [Pi.add_apply,Pi.sub_apply];omega
  · rw [map_add,map_add,map_sub,map_sub];omega
  · rw [follow _ _ _ _ he]
    intro q hq
    rw [← he q hq,eq q hq]
    unfold readQ at *
    rw [map_add,map_sub,jq q hq,sub_self,add_zero]

def eventual (f : ℕ → ℤ) (p : ℕ) := ∃ N, ∀ r ≥ N, f (r+p) = f r
theorem repeatTail {f : ℕ → ℤ} {p N : ℕ} (h : ∀ r ≥ N, f (r+p) = f r)
    (k r : ℕ) (hr : N ≤ r) : f (r+k*p) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,h _ (by omega),ih]

theorem transfer {f b : ℕ → ℤ} {p t c : ℕ}
    (hp : 0 < p) (e : eventual f p) (z : ∀ k, b (k*p)=0)
    (move : ∀ r k, b k=0 → f (r+c*k) ≤ f r)
    (h : eventual b t) : eventual f (c*t) := by
  obtain ⟨N,hN⟩ := e
  obtain ⟨M,hM⟩ := h
  have zz : b (M*p+t)=0 := by rw [hM _ (Nat.le_mul_of_pos_right M hp),z]
  have drop (r : ℕ) (hr : N ≤ r) : f (r+c*t) ≤ f r := by
    have hh := move r _ zz
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_comm (c*M*p),← Nat.add_assoc,
      repeatTail hN _ _ (by omega)] at hh
    exact hh
  refine ⟨N,?_⟩
  intro r hr
  have down (i : ℕ) : f (r+c*t+i*(c*t)) ≤ f (r+c*t) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact le_trans (drop _ (by omega)) ih
  have dd := down (p-1)
  rw [Nat.add_assoc,Nat.add_comm (c*t),← Nat.succ_mul,show (p-1).succ=p by omega,Nat.mul_comm p,
      repeatTail hN _ _ hr] at dd
  exact le_antisymm (drop r hr) dd

def deficit (p : ℕ) (d : ℤ) (w : ℕ → ℤ) (r : ℕ) := 2*r*d - p*w r

theorem factor (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q))
    (ne : L.Nonempty) :
    ∃ p d s w, Step obs g L p d ∧ optimalWidth obs g L true s ∧
    optimalWidth obs g L false w ∧
    eventual (deficit p d s) p ∧ eventual (deficit p d w) p ∧
    ∀ t, (eventual (deficit p d w) t → eventual (deficit p d s) t) ∧
      (eventual (deficit p d s) t → eventual (deficit p d w) (2*t)) := by
  obtain ⟨p,d,S,H⟩ := common obs g L ne
  obtain ⟨s,os,_,_,zs,N,hs⟩ := H true
  obtain ⟨w,oa,_,_,zw,M,hw⟩ := H false
  have es : eventual (deficit p d s) p := by
    refine ⟨N,fun r h ↦ ?_⟩
    unfold deficit;rw [hs r h,Int.natCast_add];ring
  have ea : eventual (deficit p d w) p := by
    refine ⟨M,fun r h ↦ ?_⟩
    unfold deficit;rw [hw r h,Int.natCast_add];ring
  refine ⟨p,d,s,w,S,os,oa,es,ea,fun t ↦ ⟨?_,?_⟩⟩
  · intro h
    rw [← one_mul t]
    apply transfer S.pos es _ _ h
    · intro k
      unfold deficit;rw [zw,Int.natCast_mul];ring
    · intro r k he
      have hh := mul_le_mul_of_nonneg_left
        (le_trans (add_le_add_right (comp os oa k) (s r)) (staticAdd os r k))
        (Int.natCast_nonneg p)
      unfold deficit at *
      rw [one_mul,Int.natCast_add]
      linarith
  · intro h
    apply transfer S.pos ea _ _ h
    · intro k
      unfold deficit;rw [zs,Int.natCast_mul];ring
    · intro r k he
      have hh := mul_le_mul_of_nonneg_left (doubleAdd os oa r k) (Int.natCast_nonneg p)
      unfold deficit at *
      rw [Int.natCast_add,Int.natCast_mul]
      norm_num
      linarith
#print axioms factor
end Cube
set_option autoImplicit false
namespace Cube
def fundamental (f : ℕ → ℤ) (p : ℕ) :=
  0 < p ∧ eventual f p ∧ ∀ t, eventual f t → p ∣ t

theorem fundamental_exists {f : ℕ → ℤ} {p : ℕ} (hp : 0 < p) (e : eventual f p) :
    ∃ a, fundamental f a := by
  classical
  have ex : ∃ t, 0 < t ∧ eventual f t := ⟨p,hp,e⟩
  let a := Nat.find ex
  have ha : 0 < a ∧ eventual f a := Nat.find_spec ex
  refine ⟨a,ha.1,ha.2,?_⟩
  rintro t ⟨M,ht⟩
  obtain ⟨N,hn⟩ := ha.2
  have rem : eventual f (t%a) := by
    refine ⟨M+N,?_⟩
    intro r hr
    have H := repeatTail hn (t/a) (r+t%a) (by omega)
    rw [Nat.add_assoc,Nat.mul_comm (t/a) a,Nat.mod_add_div,ht r (by omega)] at H
    exact H.symm
  by_contra h
  have h0 : 0 < t%a := Nat.pos_of_ne_zero (fun he ↦ h (Nat.dvd_of_mod_eq_zero he))
  have small : a ≤ t%a := Nat.find_min' ex ⟨h0,rem⟩
  exact (not_lt.mpr small) (Nat.mod_lt t ha.1)

theorem dichotomy {n : ℕ} {Q : Type}
    (obs : Q → V n →+ ℤ) (g : V n →+ ℤ) (L : Finset (List Q)) (ne : L.Nonempty) :
    ∃ p d s w a b, Step obs g L p d ∧ optimalWidth obs g L true s ∧
      optimalWidth obs g L false w ∧ fundamental (deficit p d s) a ∧
      fundamental (deficit p d w) b ∧ (b=a ∨ b=2*a) := by
  obtain ⟨p,d,s,w,S,os,oa,es,ea,H⟩ := factor obs g L ne
  obtain ⟨a,A⟩ := fundamental_exists S.pos es
  obtain ⟨b,B⟩ := fundamental_exists S.pos ea
  have ab := A.2.2 b ((H b).1 B.2.1)
  have ba := B.2.2 _ ((H a).2 A.2.1)
  refine ⟨p,d,s,w,a,b,S,os,oa,A,B,?_⟩
  have le := Nat.le_of_dvd (show 0 < 2*a by have := A.1;omega) ba
  have bp := B.1
  obtain ⟨k,hk⟩ := ab
  rcases Nat.lt_or_ge k 2 with z|z
  · have : k=1 := by
      by_cases h : k=0
      · simp [h] at hk;omega
      omega
    left;simpa [this] using hk
  · right
    have h := Nat.mul_le_mul_left a z
    rw [Nat.mul_comm a 2,← hk] at h
    omega
#print axioms dichotomy
end Cube
