import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Cycle
import Init.Data.Function

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

theorem Int.left_sub_min{x y:ℤ}:x - min x y = max 0 (x - y):=by{
  cases le_total x y with
  | inl hxy => {
    simp[hxy]
    have hxy':=Int.sub_le_sub_right hxy y
    simp at hxy'
    exact hxy'
  }
  | inr hxy => simp[hxy]
}
theorem Int.right_sub_min{x y:ℤ}:y - min x y = max 0 (y - x):=by{
  rw[min_comm]
  exact left_sub_min
}
@[simp] theorem Int.max_zero_toNat{x:ℤ}:(max 0 x).toNat = x.toNat:=by{
  cases le_total x 0 with
  | inl hx => {
    simp[hx]
    symm
    simp
    simp[hx]
  }
  | inr hx => simp[hx]
}

theorem Nat.mod_eq_of_succ_mod_eq_succ{k m n:Nat}(h:k.succ % m = n.succ):k % m = n:=by{
  match m with
  | 0 => simp at *; exact h
  | 1 => simp[mod_one] at *
  | m' + 2 => {
    simp at h
    rw[Nat.add_mod] at h
    rw[Nat.one_mod] at h
    have h':k % (m' + 2) ≤ m' + 1:=Nat.le_of_lt_succ (Nat.mod_lt _ (by{simp}))
    cases lt_or_eq_of_le h' with
    | inl h' => {
      rw[(mod_eq_iff_lt (by{simp}:m' + 2 ≠ 0)).mpr (succ_lt_succ h')] at h
      simp at h
      exact h
    }
    | inr h' => {
      rw[h'] at h
      simp at h
    }
  }
}

theorem Nat.gcd_le_max{x y:Nat}:Nat.gcd x y ≤ max x y:=by{
  cases eq_zero_or_pos x with
  | inl hx => simp[hx]
  | inr hx => {
    apply Nat.le_trans (Nat.gcd_le_left _ hx)
    simp
  }
}

def Nat.extendEuclidean'(x y:ℕ):ℕ × ℕ × Bool:=
  if y = 0 then (1, 0, true)
  else
    let a := (extendEuclidean' y (x % y)).1
    let b := (extendEuclidean' y (x % y)).2.1
    let c := (extendEuclidean' y (x % y)).2.2
    (b, a + b * (x / y), !c)
termination_by y
decreasing_by{
  apply Nat.mod_lt
  apply Nat.pos_iff_ne_zero.mpr
  assumption
}
def Nat.extendEuclidean'Calc(x y:ℕ):ℕ:=
  let a := (extendEuclidean' x y).1
  let b := (extendEuclidean' x y).2.1
  let c := (extendEuclidean' x y).2.2
  match c with
  | true => a * x - b * y
  | false => b * y - a * x
theorem Nat.extendEuclidean'Calc_bezout{x y:ℕ}:extendEuclidean'Calc x y = gcd x y:=by{
  cases instDecidableEqNat y 0 with
  | isTrue hy => {
    unfold extendEuclidean'Calc
    unfold extendEuclidean'
    simp[hy]
  }
  | isFalse hy => {
    have ih:=extendEuclidean'Calc_bezout (x:=y) (y:=x % y)
    have hxyc:(x.extendEuclidean' y).2.2 = !(y.extendEuclidean' (x % y)).2.2:=by{
      unfold extendEuclidean'
      simp[hy]
      rw[extendEuclidean']
    }
    have hxym:x % y = x - (x / y) * y:=by{
      have hxym:=Nat.div_add_mod x y
      have hxym':=Nat.eq_sub_of_add_eq' hxym
      rw[Nat.mul_comm]
      exact hxym'
    }
    have hxym':(y.extendEuclidean' (x % y)).2.1 * (x % y) = (y.extendEuclidean' (x % y)).2.1 * (x - (x / y) * y):=by{
      apply congrArg
      exact hxym
    }
    have ih':x.gcd y = y.gcd (x % y):=by{
      rw[gcd_comm]
      unfold gcd
      simp[hy]
    }
    match hxyc':(y.extendEuclidean' (x % y)).2.2 with
    | true => {
      simp[hxyc'] at hxyc
      unfold extendEuclidean'Calc at ih
      simp[hxyc'] at ih
      unfold extendEuclidean'Calc
      simp[hxyc]
      simp[hxym'] at ih
      simp[Nat.mul_sub] at ih
      rw[←Nat.mul_assoc] at ih
      rw[←ih'] at ih
      unfold extendEuclidean'
      simp[hy]
      --
      rw[Nat.sub_sub_right] at ih
      · {
        rw[←Nat.add_mul] at ih
        exact ih
      }
      · {
        rw[Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        apply Nat.div_mul_le_self
      }
    }
    | false => {
      simp[hxyc'] at hxyc
      unfold extendEuclidean'Calc at ih
      simp[hxyc'] at ih
      unfold extendEuclidean'Calc
      simp[hxyc]
      simp[hxym'] at ih
      simp[Nat.mul_sub] at ih
      rw[←Nat.mul_assoc] at ih
      rw[←ih'] at ih
      unfold extendEuclidean'
      simp[hy]
      --
      rw[Nat.sub_sub] at ih
      rw[←Nat.add_mul] at ih
      rw[Nat.add_comm] at ih
      exact ih
    }
  }
}
termination_by y
decreasing_by{
  apply Nat.mod_lt
  apply Nat.pos_iff_ne_zero.mpr
  assumption
}
theorem Nat.gcd_lt_of_not_dvd{x y:ℕ}:(¬ x ∣ y ∧ ¬ y ∣ x) = (x.gcd y < x ∧ x.gcd y < y):=by{
  simp
  apply Iff.intro
  · {
    intro ⟨hl, hr⟩
    cases eq_zero_or_pos x with
    | inl hx => simp[hx] at hr
    | inr hx => cases eq_zero_or_pos y with
      | inl hy => simp[hy] at hl
      | inr hy => {
        apply And.intro
        · {
          unfold gcd
          simp[Nat.ne_zero_of_lt hx]
          apply Nat.lt_of_le_of_ne
          · apply Nat.gcd_le_right; exact hx
          · {
            intro hn
            rw[Nat.gcd_eq_right_iff_dvd] at hn
            rw[Nat.dvd_mod_iff] at hn
            · contradiction
            · simp
          }
        }
        · {
          rw[Nat.gcd_comm]
          unfold gcd
          simp[Nat.ne_zero_of_lt hy]
          apply Nat.lt_of_le_of_ne
          · apply Nat.gcd_le_right; exact hy
          · {
            intro hn
            rw[Nat.gcd_eq_right_iff_dvd] at hn
            rw[Nat.dvd_mod_iff] at hn
            · contradiction
            · simp
          }
        }
      }
  }
  · {
    intro ⟨hl, hr⟩
    have hl':=Nat.ne_of_lt hl
    have hr':=Nat.ne_of_lt hr
    simp[Nat.gcd_eq_left_iff_dvd, Nat.gcd_eq_right_iff_dvd] at hl' hr'
    exact ⟨hl', hr'⟩
  }
}

theorem Nat.pow_gt_one_iff{x y:ℕ}:(x ^ y > 1) = (x > 1 ∧ y > 0):=by{
  simp
  match x with
  | 0 => simp; match y with | 0 | _ + 1 => simp
  | 1 => simp
  | _ + 2 => simp; match y with | 0 | _ + 1 => simp
}

theorem Nat.pow_pred_dvd_pow_mul_pred{n x k:ℕ}:(n ^ x - 1) ∣ (n ^ (k * x) - 1):=by{
  cases eq_zero_or_pos n with
  | inl hn => {
    simp[hn]
    match x with
    | 0 => simp
    | _ + 1 => match k with
      | 0 | _ + 1 => simp
  }
  | inr hn => {
    induction k with
    | zero => simp
    | succ k' ih => {
      have ih':n ^ ((k' + 1) * x) - 1 = n ^ x * (n ^ (k' * x) - 1) + (n ^ x - 1):=by{
        rw[←Nat.add_sub_assoc (Nat.succ_le_of_lt (Nat.pow_pos hn))]
        rw[←Nat.mul_succ]
        simp
        rw[Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos hn))]
        rw[Nat.succ_mul, Nat.add_comm, Nat.pow_add]
      }
      rw[ih']
      apply Nat.dvd_add
      · {
        apply Nat.dvd_mul_left_of_dvd
        exact ih
      }
      · simp
    }
  }
}

theorem Nat.pow_pred_dvd_pow_pred_of_dvd{n x k:ℕ}(hxk:x ∣ k):(n ^ x - 1) ∣ (n ^ k - 1):=by{
  rw[←Nat.div_mul_cancel hxk]
  apply pow_pred_dvd_pow_mul_pred
}
theorem Nat.pow_pred_dvd_pow_mul_pred'{n x k:ℕ}:(n ^ x - 1) ∣ (n ^ (x * k) - 1):=
  Nat.mul_comm _ _ ▸ pow_pred_dvd_pow_mul_pred

@[simp] theorem Nat.zero_pow_pred{x:ℕ}:0 ^ x - 1 = 0:=by{
  match x with
  | 0 | _ + 1 => simp
}

theorem Nat.pow_pred_gcd{n x y:ℕ}:(n ^ x - 1).gcd (n ^ y - 1) = n ^ (x.gcd y) - 1:=by{
  cases eq_zero_or_pos y with
  | inl hy => simp[hy]
  | inr hy => {
    cases eq_zero_or_pos n with
    | inl hn => simp[hn]
    | inr hn => cases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with
      | inl hn' => {
        simp at hn'
        cases eq_zero_or_pos x with
        | inl hx => simp[hx]
        | inr hx => {
          have hx':n ^ x - 1 > 0:=by{
            simp[Nat.lt_sub_iff_add_lt]
            simp[pow_gt_one_iff]
            exact ⟨hn', hx⟩
          }
          unfold gcd
          simp[Nat.ne_of_gt hx, Nat.ne_of_gt hx']
          have hyx:=Nat.div_add_mod y x
          nth_rw 1 [←hyx]
          rw[Nat.pow_add, Nat.mul_comm x]
          rw[←Nat.sub_add_cancel (n:=n ^ (y / x * x) * n ^ (y % x)) (m:=n ^ (y % x)) (by{apply Nat.le_mul_of_pos_left; apply Nat.pow_pos; exact hn})]
          rw[Nat.add_sub_assoc (by{apply Nat.succ_le_of_lt; apply Nat.pow_pos; exact hn})]
          rw[←Nat.pred_mul]
          simp
          rw[Nat.mul_comm]
          rw[Nat.add_mod]
          rw[←Nat.div_mul_cancel (Nat.pow_pred_dvd_pow_mul_pred (n:=n) (x:=x) (k:=y / x))]
          rw[←Nat.mul_assoc]
          simp
          rw[Nat.mod_eq_of_lt (a:=n ^ (y % x) - 1) (b:=n ^ x - 1) (by{
            apply Nat.pred_lt_pred
            · simp[Nat.ne_zero_of_lt hn]
            · simp; apply Nat.pow_lt_pow_right; exact hn'; apply Nat.mod_lt; exact hx
          })]
          exact pow_pred_gcd
        }
      }
      | inr hn' => simp[←hn']
  }
}
termination_by x
decreasing_by{
  apply Nat.mod_lt
  exact hx
}

theorem Nat.gt1_pow_pred_dvd_iff_dvd{n x y:ℕ}(hn:n > 1):((n ^ x - 1) ∣ (n ^ y - 1)) = (x ∣ y):=by{
  simp
  apply Iff.intro
  · {
    intro h
    have h':=Nat.gcd_eq_left h
    rw[Nat.pow_pred_gcd] at h'
    have h'':n ^ (x.gcd y) - 1 + 1 = n ^ x - 1 + 1:=congrArg (· + 1) h'
    simp[Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos (Nat.lt_trans (Nat.zero_lt_succ 0) hn)))] at h''
    rw[Nat.pow_right_inj hn] at h''
    exact Nat.gcd_eq_left_iff_dvd.mp h''
  }
  · intro h; rw[←Nat.div_mul_cancel h]; apply pow_pred_dvd_pow_mul_pred
}
def Nat.log(x y:ℕ):ℕ:=
  if x = 0 then 0
  else if y ≤ 1 then 0
  else log (x / y) y + 1
termination_by x
decreasing_by {
  apply Nat.div_lt_self
  · apply Nat.pos_iff_ne_zero.mpr; assumption
  · apply Nat.lt_of_not_ge; assumption
}
@[simp] theorem Nat.sub_one_div(x:ℕ):(x - 1) / x = 0:=by{
  simp
  have h:=Nat.eq_zero_or_pos x
  exact h.imp_right Nat.pred_lt_self
}
@[simp] theorem Nat.log_zero{x:ℕ}:log 0 x = 0:=by{simp[log]}
@[simp] theorem Nat.log_right_zero{x:ℕ}:log x 0 = 0:=by{simp[log]}
@[simp] theorem Nat.log_right_one{x:ℕ}:log x 1 = 0:=by{simp[log]}
theorem Nat.log_pow_pred{n x:ℕ}(hn:n > 1):log (n ^ x - 1) n = x:=by{
  induction x with
  | zero => simp
  | succ x' ih => {
    have h:n ^ (x' + 1) - 1 = n * (n ^ x' - 1) + (n - 1):=by{
      rw[←Nat.add_sub_assoc (Nat.le_of_lt hn)]
      rw[Nat.mul_sub]
      simp
      rw[Nat.mul_comm, ←Nat.pow_succ]
      simp
      rw[Nat.sub_add_cancel]
      rw[Nat.pow_succ]
      apply Nat.le_mul_of_pos_left
      apply Nat.pow_pos
      exact Nat.zero_lt_of_lt hn
    }
    have h':n * (n ^ x' - 1) + (n - 1) ≠ 0:=by{
      apply Nat.ne_zero_iff_zero_lt.mpr
      rw[←h]
      simp[Nat.lt_sub_iff_add_lt]
      exact hn
    }
    have h'':n - 1 ≠ 0:=by{apply Nat.ne_zero_iff_zero_lt.mpr; simp[Nat.lt_sub_iff_add_lt]; exact hn}
    simp[h]
    unfold log
    simp[h'', Nat.not_le_of_gt hn]
    rw[Nat.mul_add_div (Nat.zero_lt_of_lt hn)]
    simp
    exact ih
  }
}


namespace List

def revRec{α : Type _}{motive : List α → Sort _}(nil:motive [])(concat':(tail : α) → (head : List α) → motive head → motive (head.concat tail))(t : List α):motive t:=
  let motive':=motive ∘ reverse
  let t':=rec (motive:=motive') nil (fun h t' ht => by{
    unfold motive'
    let t'':=concat' h t'.reverse ht
    rw[comp_apply]
    rw[reverse_cons']
    exact t''
  }) t.reverse
  by{unfold motive' at t'; simp at t'; exact t'}

@[simp] theorem rotate_succ_cons{α:Sort _}{a:α}{l:List α}{k:Nat}:rotate (a::l) k.succ = rotate (l.concat a) k:=by{
  unfold rotate
  simp
  match hr:(k + 1) % (l.length + 1) with
  | 0 => {
    have hr':=Nat.succ_mod_succ_eq_zero_iff.mp hr
    simp[hr']
  }
  | r + 1 => {
    have hr':=Nat.mod_eq_of_succ_mod_eq_succ hr
    simp[hr']
    have hr'':r ≤ l.length:=by{
      apply Nat.le_of_lt_succ
      rw[←hr']
      apply Nat.mod_lt _
      simp
    }
    have h0:take r (l ++ [a]) = take r l:=by{
      simp
      exact hr''
    }
    have h1:drop r (l ++ [a]) = drop r l ++ [a]:=by{
      rw[drop_append_of_le_length hr'']
    }
    simp[h0, h1]
  }
}
theorem replicate_rotate_flatten_comm{α:Sort _}{l:List α}{k m:Nat}:(replicate k (l.rotate m)).flatten = (replicate k l).flatten.rotate m:=by{
  induction k generalizing l m with
  | zero => simp
  | succ k' ihk => {
    rw[replicate_succ, flatten_cons]
    rw[replicate_succ, flatten_cons]
    rw[ihk]
    induction m generalizing l with
    | zero => simp
    | succ m' ihm => {
      match l with
      | [] => simp
      | a::l' => {
        simp
        have ihm':=@ihm (l' ++ [a])
        rw[←ihk]
        simp
        rw[ihk]
        rw[ihm']
        apply congrArg (List.rotate · m')
        simp
        have h{α:Sort _}{a:α}{l:List α}{k:Nat}:a::(replicate k (l ++ [a])).flatten = (replicate k (a::l)).flatten ++ [a]:=by{
          induction k with
          | zero => simp
          | succ k' ih => {
            simp[replicate_succ, flatten_cons]
            exact ih
          }
        }
        exact h
      }
    }
  }
}
theorem replicate_flatten_rotate_length{α:Sort _}{l:List α}{k:ℕ}:(replicate k l).flatten.rotate l.length = (replicate k l).flatten:=by{
  induction k with
  | zero => simp
  | succ k' ih => {
    nth_rw 1 [replicate_succ, flatten_cons]
    rw[replicate_succ', flatten_concat]
    simp
  }
}
theorem replicate_flatten_rotate_mul_length{α:Sort _}{l:List α}{k m:ℕ}:(replicate k l).flatten.rotate (m * l.length) = (replicate k l).flatten:=by{
  induction m with
  | zero => simp
  | succ m' ih => {
    rw[Nat.succ_mul, ←rotate_rotate, ih]
    exact replicate_flatten_rotate_length
  }
}
theorem replicate_rotate_neg_one_flatten_comm{α:Sort _}{l:List α}{k:ℕ}:(replicate k (l.rotate (l.length - 1))).flatten = (replicate k l).flatten.rotate (k * l.length - 1):=by{
  induction k generalizing l with
  | zero => simp
  | succ k' ihk => {
    rw[Nat.succ_mul]
    cases Nat.eq_zero_or_pos l.length with
    | inl hl => simp at hl; simp[hl]
    | inr hl => {
      rw[Nat.add_sub_assoc hl]
      rw[Nat.add_comm _ (_ - _), ←rotate_rotate]
      rw[←replicate_rotate_flatten_comm]
      nth_rw 3 [←length_rotate l (l.length - 1)]
      rw[replicate_flatten_rotate_mul_length]
    }
  }
}

theorem replicate_flatten_mul{α:Sort _}{x:List α}{k m:Nat}:(replicate (k * m) x).flatten = (replicate k (replicate m x).flatten).flatten:=by{
  induction k with
  | zero => simp
  | succ k' ih => {
    rw[Nat.succ_mul, replicate_add, replicate_succ', flatten_concat, flatten_append]
    simp
    exact ih
  }
}

theorem replicate_flatten_getLast_eq{α:Sort _}{x:List α}(hx:x ≠ []){k:Nat}(hk:k ≠ 0):getLast (replicate k x).flatten (by{simp; exact ⟨hk, hx⟩}) = getLast x hx:=by{
  induction k with
  | zero => contradiction
  | succ k' ih => {
    simp[replicate_succ', getLast_append]
    simp[hx]
  }
}

theorem forall_get_eq{α:Sort _}{x y:List α}(hxyl:x.length = y.length)(h:∀k:Fin x.length, x.get k = y.get (k.cast hxyl)):x = y:=by{
  match x, y with
  | [], [] => rfl
  | [], _::_ | _::_, [] => simp at hxyl
  | a::x', b::y' => {
    simp at hxyl
    simp
    apply And.intro
    · {
      have h':=h ⟨0, by{simp}⟩
      simp at h'
      exact h'
    }
    · {
      apply forall_get_eq hxyl
      intro k
      have h':=h ⟨k.val + 1, by{simp}⟩
      simp at h'
      simp
      exact h'
    }
  }
}

@[simp] theorem nil_replicate_flatten{α:Sort _}{m:ℕ}:(replicate m ([]:List α)).flatten = []:=by{
  induction m with
  | zero => simp
  | succ m' ih => simp[replicate_succ, flatten_cons, ih]
}

theorem replicate_flatten_get{α:Sort _}{x:List α}{m k:ℕ}(hk:k < m * x.length):(replicate m x).flatten.get ⟨k, by{simp; exact hk}⟩ = x.get ⟨k % x.length, by{apply Nat.mod_lt; apply Nat.pos_iff_ne_zero.mpr; intro hn; simp[hn] at hk}⟩:=by{
  induction m generalizing k with
  | zero => simp at hk
  | succ m' ih => {
    cases lt_or_ge k x.length with
    | inl hkx => simp[List.replicate_succ, hkx, Nat.mod_eq_of_lt hkx]
    | inr hkx => {
      have hkx':k - x.length + x.length = k:=Nat.sub_add_cancel hkx
      have ih':=@ih (k:=k - x.length) (by{
        rw[Nat.sub_lt_iff_lt_add hkx]
        rw[←Nat.succ_mul]
        exact hk
      })
      simp[List.replicate_succ, hkx]
      simp at ih'
      rw[ih']
      have h:(k - x.length) % x.length = k % x.length:=by{
        nth_rewrite 2 [←hkx']
        simp
      }
      simp[h]
    }
  }
}
theorem replicate_flatten_eq_nil_iff{α:Sort _}{x:List α}{k:ℕ}:((replicate k x).flatten = []) = (x = [] ∨ k = 0):=by{
  match x, k with
  | [], _ | _, 0
  | _::_, _ + 1 => simp
}

end List

def Digit(n:Nat):=Fin n

namespace Digit

variable {n:Nat}

@[inline] instance decEq:DecidableEq (Digit n):=instDecidableEqFin _

def elim0{α:Sort _}:Digit 0 → α:=Fin.elim0

def half_add_carry'(x y:Digit n)(c:Digit 2):Nat:=
  (x.val + y.val + c.val) / n

private theorem half_add_carry'_lt_two{x y:Digit n}{c:Digit 2}
  : half_add_carry' x y c < 2 := by{
    unfold half_add_carry'
    cases (Nat.eq_zero_or_pos n) with
    | inl hn => exact (hn ▸ x).elim0
    | inr hn => {
      rw[Nat.div_lt_iff_lt_mul hn]
      match n with
      | n' + 1 => {
        have hx:=x.is_le
        have hy:=y.is_le
        have hc:=c.is_le
        have h:=Nat.add_le_add (Nat.add_le_add hx hy) hc
        have h':=Nat.lt_succ_of_le h
        rw[Nat.mul_succ, Nat.two_mul]
        exact h'
      }
    }
  }

def half_add_out'(x y:Digit n)(c:Digit 2):Nat:=
  (x.val + y.val + c.val) % n

private theorem half_add_out'_lt{x y:Digit n}{c:Digit 2}
  : half_add_out' x y c < n := by{
    unfold half_add_out'
    apply Nat.mod_lt
    match n with
    | 0 => exact x.elim0
    | _ + 1 => simp
  }

def half_add_carry(x y:Digit n)(c:Digit 2):Digit 2:=
  ⟨half_add_carry' x y c, half_add_carry'_lt_two⟩
def half_add_out(x y:Digit n)(c:Digit 2):Digit n:=
  ⟨half_add_out' x y c, half_add_out'_lt⟩

theorem half_add_eq_carry_out{x y:Digit n}{c:Digit 2}
  : x.val + y.val + c.val = n * (half_add_carry x y c).val + (half_add_out x y c).val
  :=by{
    match x, y, c with
    | ⟨x', hx⟩, ⟨y', hy⟩, ⟨c', hc⟩ => {
      simp[half_add_carry, half_add_carry']
      simp[half_add_out, half_add_out']
      rw[Nat.div_add_mod]
    }
  }

end Digit

def StrNat(n:Nat)(_:n ≥ 2):=List (Digit n)

namespace StrNat

variable {n:Nat}
variable {h:n ≥ 2}

@[inline] instance decEq:DecidableEq (StrNat n h):=
  fun _ _ => instDecidableEqList _ _

theorem n_pos(h:n ≥ 2):n > 0:=Nat.lt_of_lt_of_le (by{simp}) h
theorem n_gt1(h:n ≥ 2):n > 1:=Nat.lt_of_succ_le h

def toNat:StrNat n h → Nat
| [] => 0
| a::l => n * toNat l + a.val

def ofNat'(x:Nat):StrNat n h:=
  if h':x < n then
    if x = 0 then [] else [⟨x, h'⟩]
  else
    ⟨x % n, Nat.mod_lt x (n_pos h)⟩::ofNat' (x / n)
termination_by x
decreasing_by{
  apply Nat.div_lt_self
  · {
    apply (Nat.eq_zero_or_pos _).resolve_left
    intro h
    apply h'
    simp[h]
    apply n_pos
    assumption
  }
  · exact n_gt1 h
}

def ofDigit2:Digit 2 → StrNat n h
| ⟨0, _⟩ => []
| ⟨1, _⟩ => [⟨1, n_gt1 h⟩]

def addCarry:StrNat n h → Digit 2 → StrNat n h
| [], c => ofDigit2 c
| a::l, c => (Digit.half_add_out a (c.castLE h) ⟨0, by{simp}⟩)::(addCarry l (Digit.half_add_carry a (c.castLE h) ⟨0, by{simp}⟩))

def add':StrNat n h → StrNat n h → Digit 2 → StrNat n h
| [], a, c => addCarry a c
| a::l, [], c => addCarry (a::l) c
| a::la, b::lb, c => (Digit.half_add_out a b c)::(add' la lb (Digit.half_add_carry a b c))

def add(x y:StrNat n h):StrNat n h:=
  add' x y ⟨0, by{simp}⟩

@[simp] theorem toNat_nil:toNat (h:=h) [] = 0:=rfl
@[simp] theorem toNat_cons{a:Digit n}{l:StrNat n h}:toNat (h:=h) (a::l) = n * toNat l + a.val:=rfl
@[simp] theorem ofNat_toNat{k:Nat}:(ofNat' k:StrNat n h).toNat = k:=by{
  cases Nat.lt_or_ge k n with
  | inl hkn => {
    unfold ofNat'
    simp[hkn]
    match k with
    | 0 | _ + 1 => simp
  }
  | inr hkn => {
    unfold ofNat'
    simp[Nat.not_lt_of_ge hkn]
    rw[ofNat_toNat]
    rw[Nat.div_add_mod]
  }
}
termination_by k
decreasing_by {
  apply Nat.div_lt_self
  · exact Nat.lt_of_lt_of_le (by{simp}:0 < 2) (Nat.le_trans h hkn)
  · exact n_gt1 h
}
@[simp] theorem ofDigit2_0:(ofDigit2 ⟨0, by{simp}⟩:StrNat n h) = []:=rfl
@[simp] theorem ofDigit2_1:(ofDigit2 ⟨1, by{simp}⟩:StrNat n h) = [⟨1, n_gt1 h⟩]:=rfl
@[simp] theorem ofDigit2_toNat{c:Digit 2}:(ofDigit2 c : StrNat n h).toNat = c.val:=
  match c with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
@[simp] theorem addCarry_nil{c:Digit 2}:addCarry ([]:StrNat n h) c = (ofDigit2 c:StrNat n h):=rfl
@[simp] theorem addCarry_cons{a:Digit n}{l:StrNat n h}{c:Digit 2}
  : addCarry (h:=h) (a::l) c = (Digit.half_add_out a (c.castLE h) ⟨0, by{simp}⟩)::(addCarry l (Digit.half_add_carry a (c.castLE h) ⟨0, by{simp}⟩))
  := rfl
@[simp] theorem addCarry_toNat{a:StrNat n h}{c:Digit 2}:(a.addCarry c).toNat = a.toNat + c.val:=by{
  match a with
  | [] => simp
  | a'::l => {
    simp
    simp[Digit.half_add_out, Digit.half_add_carry]
    rw[addCarry_toNat]
    simp[Digit.half_add_carry', Digit.half_add_out']
    rw[Nat.mul_add, Nat.add_assoc, Nat.div_add_mod, ←Nat.add_assoc]
  }
}
@[simp] theorem nil_add'{a:StrNat n h}{c:Digit 2}:add' [] a c = addCarry a c:=rfl
@[simp] theorem add_nil'{a:StrNat n h}{c:Digit 2}:add' a [] c = addCarry a c:=
  match a with | [] | _::_ => rfl
@[simp] theorem cons_add_cons{a:Digit n}{la:StrNat n h}{b:Digit n}{lb:StrNat n h}{c:Digit 2}
  : add' (h:=h) (a::la) (b::lb) c = (Digit.half_add_out a b c)::(add' la lb (Digit.half_add_carry a b c))
  := rfl
@[simp] theorem add'_toNat{a b:StrNat n h}{c:Digit 2}
  : (add' a b c).toNat = a.toNat + b.toNat + c.val
  :=by{
    match a, b with
    | [], _ | _, [] => simp
    | a'::la, b'::lb => {
      simp[Digit.half_add_out, Digit.half_add_out']
      simp[Digit.half_add_carry, Digit.half_add_carry']
      rw[add'_toNat]
      simp[Nat.mul_add]
      repeat rw[Nat.add_assoc]
      rw[Nat.div_add_mod]
      apply congrArg
      rw[Nat.add_left_comm]
    }
  }
@[simp] theorem add_toNat{a b:StrNat n h}:(add a b).toNat = a.toNat + b.toNat:=by{
  simp[add]
}

def natEq(x y:StrNat n h):Prop:=
  x.toNat = y.toNat
@[inline] instance natEq.dec:DecidableRel (natEq (h:=h)):=
  fun _ _ => instDecidableEqNat _ _

def natEq.equivalence:Equivalence (natEq (h:=h)) where
  refl:=fun _ => rfl
  symm:=Eq.symm
  trans:=Eq.trans
theorem natEq_refl(x:StrNat n h):natEq x x:=natEq.equivalence.refl x
theorem natEq_symm{x y:StrNat n h}(h:natEq x y):natEq y x:=natEq.equivalence.symm h
theorem natEq_trans{x y z:StrNat n h}(hxy:natEq x y)(hyz:natEq y z):natEq x z:=natEq.equivalence.trans hxy hyz
def natEq.setoid:Setoid (StrNat n h):=Setoid.mk (natEq (h:=h)) equivalence

@[simp] theorem append_toNat(x y:StrNat n h):toNat (h:=h) (List.append x y) = x.toNat + y.toNat * n ^ x.length:=by{
  induction x with
  | nil => simp
  | cons a x' ih => {
    simp at *
    rw[ih]
    rw[Nat.add_right_comm]
    simp
    rw[Nat.mul_add]
    simp
    rw[Nat.mul_comm]
    rw[Nat.mul_assoc]
    rw[Nat.pow_succ]
  }
}
@[simp] theorem concat_toNat(x:StrNat n h)(a:Digit n):toNat (h:=h) (List.concat x a) = x.toNat + a.val * n ^ x.length:=by{
  simp
  have h:=append_toNat x [a]
  simp at h
  exact h
}
@[simp] theorem rotate_one_toNat(x:StrNat n h):toNat (h:=h) (x.rotate 1) = x.toNat / n + x.toNat % n * n ^ x.length / n:=by{
  match x with
  | [] => simp
  | a::x' => {
    simp
    have h':=concat_toNat (h:=h) x' a
    simp at h'
    simp[h']
    rw[Nat.pow_succ]
    rw[←Nat.mul_assoc]
    rw[Nat.mul_div_cancel _ (n_pos h)]
    rw[Nat.add_div (n_pos h)]
    rw[Nat.mul_div_cancel_left _ (n_pos h)]
    repeat rw[Nat.add_assoc]
    simp
    have han:a.val % n = a.val:=by{
      apply Nat.mod_eq_of_lt
      exact a.is_lt
    }
    simp[han]
    repeat rw[←Nat.add_assoc]
    simp
  }
}

theorem toNat_lt_pow(x:StrNat n h):x.toNat < n ^ x.length:=by{
  induction x with
  | nil => simp
  | cons a x' ih => {
    simp
    rw[Nat.pow_succ']
    have ih':=Nat.succ_le_of_lt ih
    have ih'':=Nat.mul_le_mul_left n ih'
    apply (Nat.lt_of_lt_of_le · ih'')
    simp[Nat.mul_succ]
  }
}

theorem toNat_eq_zero_iff_forall_get{x:StrNat n h}:(x.toNat = 0) = (∀k:Fin x.length, x.get k = ⟨0, n_pos h⟩):=by{
  induction x with
  | nil => simp
  | cons a x' ih => {
    simp[Nat.mul_eq_zero, Nat.ne_zero_of_lt (n_pos h)]
    rw[ih]
    apply Iff.intro
    · {
      intro ⟨hl, hr⟩ k
      match k with
      | ⟨0, hk⟩ => simp; rw[←Fin.val_eq_val]; simp; exact hr
      | ⟨k' + 1, hk⟩ => simp; have ih':=hl ⟨k', Nat.lt_of_succ_lt_succ hk⟩; simp at ih'; exact ih'
    }
    · {
      intro ho
      have ho0:=ho ⟨0, by{simp}⟩
      simp at ho0
      simp[ho0]
      intro k
      have ho1:=ho k.succ
      simp at ho1
      exact ho1
    }
  }
}

@[simp] theorem rotate_neg_one_toNat(x:StrNat n h):toNat (h:=h) (x.rotate (x.length - 1)) = x.toNat * n / n ^ x.length + x.toNat * n % n ^ x.length:=by{
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x' a ih => {
    simp
    have h':=append_toNat (h:=h) x' [a]
    simp at h'
    simp[h']
    rw[Nat.pow_succ]
    rw[Nat.add_mul]
    repeat rw[Nat.mul_assoc]
    simp
    have hnxp:n ^ x'.length * n > 0:=by{
      apply Nat.mul_pos
      · apply Nat.pow_pos; exact n_pos h
      · exact n_pos h
    }
    rw[Nat.add_div hnxp]
    have h'':=Nat.not_le_of_gt (Nat.mod_lt (toNat (h:=h) x' * n) hnxp)
    simp[h'']
    simp[Nat.mul_mod_mul_right]
    simp[Nat.mul_div_cancel _ hnxp]
    rw[Nat.add_right_comm]
    simp
    have hnx:=Nat.div_add_mod (n * toNat (h:=h) x') (n ^ x'.length * n)
    rw[←hnx]
    rw[Nat.mul_comm n]
    simp[Nat.mul_div_mul_right _ _ (n_pos h)]
    simp[Nat.mul_mod_mul_right]
    have hnx':=(Nat.div_eq_zero_iff_lt (Nat.pow_pos (n_pos h))).mpr (toNat_lt_pow (h:=h) x')
    simp[hnx']
  }
}

theorem eq_of_toNat_length_eq{x y:StrNat n h}(hxyn:x.toNat = y.toNat)(hxyl:x.length = y.length):x = y:=by{
  match x, y with
  | [], [] => rfl
  | a::x', b::y' => {
    rw[List.cons_eq_cons]
    simp at hxyl
    simp at hxyn
    have hxyn':=congrArg (· % n) hxyn
    simp[Nat.mod_eq_of_lt] at hxyn'
    apply And.intro (Fin.eq_of_val_eq hxyn')
    apply eq_of_toNat_length_eq
    · {
      simp[hxyn'] at hxyn
      apply (Nat.mul_left_cancel · hxyn)
      exact n_pos h
    }
    · exact hxyl
  }
}
@[simp] theorem ofNat'_zero:ofNat' (h:=h) 0 = []:=by{
  unfold ofNat'
  simp[Nat.ne_zero_of_lt (n_pos h)]
}
@[simp] theorem ofNat'_length(k:Nat):(ofNat' (h:=h) k).length = Nat.log k n:=by{
  cases Nat.eq_zero_or_pos k with
  | inl hk => simp[hk]
  | inr hk => {
    unfold Nat.log
    simp[Nat.ne_zero_of_lt hk, Nat.not_le_of_gt (Nat.lt_of_succ_le h)]
    cases lt_or_ge k n with
    | inl hkn => {
      unfold ofNat'
      simp[hkn, Nat.ne_zero_of_lt hk]
      simp[(Nat.div_eq_zero_iff_lt (Nat.zero_lt_of_lt hkn)).mpr hkn]
    }
    | inr hkn => {
      unfold ofNat'
      simp[Nat.not_lt_of_ge hkn]
      exact ofNat'_length _
    }
  }
}
termination_by k
decreasing_by {
  apply Nat.div_lt_self
  · exact hk
  · exact n_gt1 h
}

def toDecimal:StrNat n h → ℕ → Digit n
| [], _ => ⟨0, StrNat.n_pos h⟩
| a::_, 0 => a
| _::x, k + 1 => toDecimal x k

def decimalEq(x y:StrNat n h):Prop:=
  x.toDecimal = y.toDecimal
theorem decimalEq_iff_def{x y:StrNat n h}:(x.decimalEq y) = (∀k, x.toDecimal k = y.toDecimal k):=by{
  unfold decimalEq
  rw[funext_iff]
}
theorem decimalEq_symm{x y:StrNat n h}(hxy:x.decimalEq y):y.decimalEq x:=
  hxy.symm

theorem decimalEq_iff_natEq{x y:StrNat n h}:(x.decimalEq y) = (x.natEq y):=by{
  simp
  apply Iff.intro
  · {
    intro hd
    simp[decimalEq_iff_def] at hd
    match x, y with
    | [], [] => rfl
    | a::x', [] => {
      simp[natEq, Nat.mul_eq_zero, Nat.ne_zero_iff_zero_lt.mpr (n_pos h)]
      have hd0:=hd 0
      simp[toDecimal] at hd0
      simp[hd0]
      have ih:=decimalEq_iff_natEq (x:=x') (y:=[])
      simp[decimalEq, natEq] at ih
      rw[←ih]
      apply funext
      intro k
      have hd1:=hd k.succ
      simp[toDecimal] at hd1
      simp[hd1, toDecimal]
    }
    | [], a::x' => {
      apply natEq_symm
      simp[Eq.comm] at hd
      simp[natEq, Nat.mul_eq_zero, Nat.ne_zero_iff_zero_lt.mpr (n_pos h)]
      have hd0:=hd 0
      simp[toDecimal] at hd0
      simp[hd0]
      have ih:=decimalEq_iff_natEq (x:=x') (y:=[])
      simp[decimalEq, natEq] at ih
      rw[←ih]
      apply funext
      intro k
      have hd1:=hd k.succ
      simp[toDecimal] at hd1
      simp[hd1, toDecimal]
    }
    | a::x', b::y' => {
      simp[natEq]
      have hd0:=hd 0
      simp[toDecimal] at hd0
      simp[hd0]
      apply congrArg
      have ih:=decimalEq_iff_natEq (x:=x') (y:=y')
      simp[natEq, decimalEq] at ih
      rw[←ih]
      apply funext
      intro k
      exact hd k.succ
    }
  }
  · {
    intro hn
    rw[decimalEq_iff_def]
    intro k
    unfold natEq at hn
    match x, y with
    | [], [] => rfl
    | a::x', [] => {
      simp[toNat] at hn
      rw[Nat.mul_eq_zero] at hn
      simp[Nat.ne_zero_iff_zero_lt.mpr (n_pos h)] at hn
      match k with
      | 0 => simp[toDecimal]; rw[←Fin.val_eq_val]; simp[hn]
      | k' + 1 => {
        simp[toDecimal]
        have ih:=decimalEq_iff_natEq (x:=x') (y:=[])
        simp[decimalEq, natEq, hn.left] at ih
        simp[ih, toDecimal]
      }
    }
    | [], a::x' => {
      symm
      have hn:=hn.symm
      simp[toNat] at hn
      rw[Nat.mul_eq_zero] at hn
      simp[Nat.ne_zero_iff_zero_lt.mpr (n_pos h)] at hn
      match k with
      | 0 => simp[toDecimal]; rw[←Fin.val_eq_val]; simp[hn]
      | k' + 1 => {
        simp[toDecimal]
        have ih:=decimalEq_iff_natEq (x:=x') (y:=[])
        simp[decimalEq, natEq, hn.left] at ih
        simp[ih, toDecimal]
      }
    }
    | a::x', b::y' => {
      simp[toNat] at hn
      have hnd:=congrArg (· / n) hn
      have hnm:=congrArg (· % n) hn
      simp at hnd hnm
      repeat rw[Nat.add_div (n_pos h)] at hnd
      simp[Nat.mul_div_cancel_left _ (n_pos h)] at hnd
      simp[Nat.div_eq_zero_iff.mpr (Or.inr (Fin.is_lt _))] at hnd
      simp[Nat.not_le_of_gt (Nat.mod_lt _ (n_pos h))] at hnd
      simp[Nat.mod_eq_of_lt (Fin.is_lt _)] at hnm
      match k with
      | 0 => simp[toDecimal]; exact Fin.eq_of_val_eq hnm
      | k' + 1 => {
        simp[toDecimal]
        have ih:=decimalEq_iff_natEq (x:=x') (y:=y')
        simp[decimalEq, natEq, hnd] at ih
        simp[ih]
      }
    }
  }
}
termination_by x.length + y.length
theorem decimalEq_eq_natEq:decimalEq (h:=h) = natEq:=by{
  apply funext₂
  simp[decimalEq_iff_natEq]
}
@[inline] instance decimalEq.decidable:DecidableRel (decimalEq (h:=h)):=by{
  simp[decimalEq_eq_natEq]
  infer_instance
}

def concatZero(x:StrNat n h)(k:ℕ):StrNat n h:=
  match k with
  | 0 => x
  | k' + 1 => concatZero (List.append x [⟨0, n_pos h⟩]) k'
@[simp] theorem concatZero_zero{x:StrNat n h}:concatZero x 0 = x:=rfl
theorem concatZero_succ{x:StrNat n h}{k : ℕ}:concatZero x (k + 1) = concatZero (List.append x [⟨0, n_pos h⟩]) k:=rfl
theorem concatZero_succ'{x:StrNat n h}{k : ℕ}:concatZero x (k + 1) = List.append (concatZero x k) [⟨0, n_pos h⟩]:=by{
  induction k generalizing x with
  | zero => simp[concatZero_succ]
  | succ k' ih => {
    rw[concatZero_succ]
    rw[ih]
    rw[concatZero_succ]
  }
}
@[simp] theorem concatZero_toNat{x:StrNat n h}{k:ℕ}:(x.concatZero k).toNat = x.toNat:=by{
  induction k generalizing x with
  | zero => simp
  | succ k' ih => {
    rw[concatZero_succ]
    rw[ih]
    rw[append_toNat]
    simp
  }
}
@[simp] theorem concatZero_length{x:StrNat n h}{k:ℕ}:(x.concatZero k).length = x.length + k:=by{
  induction k generalizing x with
  | zero => simp
  | succ k' ih => {
    rw[concatZero_succ']
    simp[←Nat.add_assoc]
    exact ih
  }
}

def concatZeroTo(x:StrNat n h)(t:ℕ):StrNat n h:=
  x.concatZero (t - x.length)
theorem concatZeroTo_le{x:StrNat n h}{t:ℕ}(h:t ≤ x.length):x.concatZeroTo t = x:=by{
  unfold concatZeroTo
  simp[Nat.sub_eq_zero_of_le h]
}
@[simp] theorem concatZeroTo_self{x:StrNat n h}:x.concatZeroTo x.length = x:=concatZeroTo_le (le_refl _)
@[simp] theorem concatZeroTo_toNat{x:StrNat n h}{t:ℕ}:(x.concatZeroTo t).toNat = x.toNat:=concatZero_toNat
@[simp] theorem concatZeroTo_length{x:StrNat n h}{t:ℕ}:(x.concatZeroTo t).length = max x.length t:=by{
  unfold concatZeroTo
  simp
  rw[Nat.add_comm, Nat.sub_add_eq_max]
  rw[max_comm]
}
end StrNat

def StrNatQuot(n:Nat)(h:n ≥ 2):=Quotient (StrNat.natEq.setoid (h:=h))

namespace StrNatQuot

variable {n:Nat}
variable {h:n ≥ 2}

def toNat(a:StrNatQuot n h):Nat:=
  a.lift StrNat.toNat (fun _ _ => id)
def ofNat'(x:Nat):StrNatQuot n h:=
  Quotient.mk StrNat.natEq.setoid (StrNat.ofNat' (h:=h) x)
def add(a b:StrNatQuot n h):StrNatQuot n h:=
  Quotient.liftOn₂ a b (fun x y => Quotient.mk StrNat.natEq.setoid (StrNat.add x y))
  (fun a0 b0 a1 b1 hx hy => by{
    apply Quotient.sound
    show StrNat.natEq (StrNat.add a0 b0) (StrNat.add a1 b1)
    simp[StrNat.natEq]
    rw[hx, hy]
  })

@[simp] theorem mk_toNat{a:StrNat n h}:toNat (Quotient.mk StrNat.natEq.setoid a) = a.toNat:=rfl
@[simp] theorem mk_add{a b:StrNat n h}:add (Quotient.mk StrNat.natEq.setoid a) (Quotient.mk StrNat.natEq.setoid b) = Quotient.mk StrNat.natEq.setoid (StrNat.add a b):=rfl
@[simp] theorem add_toNat{x y:StrNatQuot n h}:(x.add y).toNat = x.toNat + y.toNat:=
  Quotient.inductionOn₂ x y (motive:=fun a b:StrNatQuot n h => (a.add b).toNat = a.toNat + b.toNat)
  (by{
    intro a b
    simp
  })

@[simp] theorem ofNat'_toNat{a:StrNatQuot n h}:ofNat' (h:=h) a.toNat = a:=by{
  apply Quotient.inductionOn (motive:=fun x => ofNat' (h:=h) (StrNatQuot.toNat x) = x)
  intro a'
  simp[ofNat']
  apply Quotient.sound
  show (StrNat.ofNat' a'.toNat).natEq a'
  simp[StrNat.natEq]
}
@[simp] theorem toNat_ofNat'{k:Nat}:(ofNat' (h:=h) k).toNat = k:=
  by simp[ofNat']
@[simp] theorem leftInverse_ofNat':LeftInverse ofNat' (toNat (h:=h)):=
  by intro _; simp
@[simp] theorem rightInverse_ofNat':RightInverse ofNat' (toNat (h:=h)):=
  by intro _; simp

@[inline] instance equivNat:StrNatQuot n h ≃ ℕ where
  toFun:=toNat
  invFun:=ofNat'
  left_inv:=leftInverse_ofNat'
  right_inv:=rightInverse_ofNat'
end StrNatQuot

theorem Nat.pow_log_lt{x n:ℕ}(hn:n > 1):x < n ^ log x n:=by{
  have h:=StrNat.toNat_lt_pow (StrNat.ofNat' (h:=Nat.succ_le_of_lt hn) x)
  simp at h
  exact h
}
theorem Nat.log_pos_iff{x n:ℕ}:(log x n > 0) = (x > 0 ∧ n > 1):=by{
  simp
  apply Iff.intro
  · {
    intro h
    unfold log at h
    apply And.intro
    · {
      apply (eq_zero_or_pos x).resolve_left
      intro hn
      simp[hn] at h
    }
    · {
      apply Nat.lt_of_not_ge
      intro hn
      simp[hn] at h
    }
  }
  · {
    intro ⟨hl, hr⟩
    unfold log
    simp[Nat.ne_zero_of_lt hl, Nat.not_le_of_gt hr]
  }
}
theorem Nat.lt_pow_log_succ{x n:ℕ}(hn:n > 1)(hx:x > 0):n ^ (log x n - 1) ≤ x:=by{
  unfold log
  simp[Nat.ne_zero_of_lt hx, Nat.not_le_of_gt hn]
  cases lt_or_ge x n with
  | inl hxn => {
    simp[Nat.div_eq_of_lt hxn]
    exact Nat.succ_le_of_lt hx
  }
  | inr hxn => {
    have ih:=lt_pow_log_succ hn (Nat.div_pos hxn (Nat.zero_lt_of_lt hn))
    have ih':=Nat.mul_le_mul_right n ih
    rw[←Nat.pow_succ] at ih'
    simp at ih'
    rw[Nat.sub_add_cancel] at ih'
    · apply Nat.le_trans ih' (Nat.div_mul_le_self _ _)
    · apply Nat.succ_le_of_lt; simp[log_pos_iff]; simp[Nat.zero_lt_of_lt hn, hxn, hn]
  }
}
termination_by x
decreasing_by{
  apply Nat.div_lt_self
  · exact hx
  · exact hn
}

theorem Nat.log_mono{n x y:ℕ}(hxy:x ≤ y):log x n ≤ log y n:=by{
  match n with
  | 0 | 1 => simp
  | n + 2 => {
    unfold log
    simp
    match y with
    | 0 => simp at hxy; simp; exact hxy
    | y' + 1 => match hx:x with
      | 0 => simp
      | x' + 1 => {
        simp
        apply Nat.log_mono
        apply Nat.div_le_div_right
        exact hxy
      }
  }
}
termination_by x
decreasing_by {
  have h1:=Nat.div_lt_self' x' n
  simp at hx
  nth_rw 2 [←hx] at h1
  exact h1
}
