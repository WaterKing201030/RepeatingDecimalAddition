import Ct4mathlib.Infdec.CycAdd

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

namespace List

variable {n:ℕ}

theorem Nodup.length_eq_card_iff_forall_mem{α:Sort _}[Fintype α][DecidableEq α]{l:List α}(hl:l.Nodup):(l.length = Fintype.card α) = (∀ x, x ∈ l):=by{
  simp
  rw[←toFinset_card_of_nodup hl]
  rw[Finset.card_eq_iff_eq_univ]
  simp[←mem_toFinset]
  rw[←Finset.eq_univ_iff_forall]
}
theorem length_nodup_le{l:List (Fin n)}(hl:l.Nodup):l.length ≤ n:=by{
  have h:=hl.length_le_card
  simp at h
  exact h
}
theorem nodup_length_eq_card_iff_forall_mem{l:List (Fin n)}(hl:l.Nodup):(l.length = n) = (∀x, x ∈ l):=by{
  have h:=hl.length_eq_card_iff_forall_mem
  simp at h
  simp
  exact h
}
theorem not_mem_iff_find_get_none{α:Sort _}[DecidableEq α]{l:List α}{a:α}:a ∉ l ↔ Fin.find (fun x => l.get x = a) = none:=by{
  rw[Fin.find_eq_none_iff]
  have h:(∀ (i : Fin l.length), ¬l.get i = a) ↔ ∀i:ℕ, (h:i < l.length) → ¬l[i]'h = a:=by{
    apply Iff.intro
    · intro h i h'; exact h ⟨i, h'⟩
    · intro h i; exact h i.val i.is_lt
  }
  have h':=forall_getElem (p:=(¬· = a)) (l:=l)
  rw[h]
  rw[h']
  apply Iff.intro
  · intro h a' ha' hn; exact (hn ▸ h) ha'
  · intro h; have h':=h a; simp at h'; exact h'
}
theorem mem_iff_find_get_isSome{α:Sort _}[DecidableEq α]{l:List α}{a:α}:a ∈ l ↔ (Fin.find (fun x => l.get x = a)).isSome:=by{
  rw[Option.isSome_iff_ne_none]
  simp
  have h:=not_mem_iff_find_get_none (l:=l) (a:=a)
  simp at h
  simp[←h]
}
theorem mem_iff_find_get_some{α:Sort _}[DecidableEq α]{l:List α}{a:α}:a ∈ l ↔ ∃k, Fin.find (fun x => l.get x = a) = some k:=by{
  rw[←Option.isSome_iff_exists]
  apply mem_iff_find_get_isSome
}
end List

namespace StrNat
variable {n:ℕ}
variable {h:n ≥ 2}

theorem drop_toNat{x:StrNat n h}(k:ℕ):toNat (h:=h) (x.drop k) = x.toNat / n ^ k:=by{
  match x, k with
  | [], _ | _, 0 => simp
  | a::x', k' + 1 => {
    simp
    rw[drop_toNat]
    rw[Nat.add_div (Nat.pow_pos (n_pos h))]
    rw[Nat.pow_succ']
    rw[Nat.mul_div_mul_left _ _ (n_pos h)]
    rw[Nat.add_assoc]
    simp
    apply And.intro
    · {
      apply Or.inr
      apply Nat.lt_of_lt_of_le a.is_lt
      apply Nat.le_mul_of_pos_right
      exact Nat.pow_pos (n_pos h)
    }
    · {
      rw[Nat.mul_mod_mul_left]
      rw[Nat.mod_eq_of_lt (a:=a.val) (by{apply Nat.lt_of_lt_of_le a.is_lt; apply Nat.le_mul_of_pos_right; exact Nat.pow_pos (n_pos h)})]
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_pred_of_lt (Nat.mod_lt (toNat (h:=h) x') (Nat.pow_pos (n_pos h))))) a.is_lt)
      simp
      rw[Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel]
      apply Nat.le_mul_of_pos_right
      exact Nat.pow_pos (n_pos h)
    }
  }
}

theorem get_toNat{x:StrNat n h}{i:Fin x.length}:(x.get i).toNat = x.toNat / n ^ i.val % n:=by{
  match x, i with
  | _::_, ⟨0, _⟩ => {
    simp
    rw[Nat.mod_eq_of_lt]
    apply Fin.is_lt
  }
  | a::x', ⟨k' + 1, hk⟩ => {
    simp at hk
    have ih:=get_toNat (x:=x') (i:=⟨k', hk⟩)
    simp at ih
    simp
    rw[Nat.add_div (Nat.pow_pos (n_pos h))]
    repeat rw[Nat.pow_succ]
    repeat rw[Nat.mul_comm _ n]
    simp[Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (n_pos h)]
    have ih_lemma:n * (toNat (h:=h) x' % n ^ k') + a.val % (n * n ^ k') < n * n ^ k':=by{
      have h0:=Nat.mod_lt (StrNat.toNat (h:=h) x') (Nat.pow_pos (n:=k') (n_pos h))
      have h1:a.val < n * n ^ k':=Nat.lt_of_lt_of_le a.is_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n_pos h)))
      rw[Nat.mod_eq_of_lt h1]
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_pred_of_lt h0)) a.is_lt)
      simp[Nat.mul_sub]
      rw[Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (n_pos h))
    }
    simp[Nat.not_le_of_gt ih_lemma]
    have h1:a.val < n * n ^ k':=Nat.lt_of_lt_of_le a.is_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n_pos h)))
    rw[Nat.div_eq_zero_iff.mpr (Or.inr h1)]
    simp
    exact ih
  }
}
end StrNat

namespace CycDec

variable {n:ℕ}
variable {h:n ≥ 2}

theorem toRat_nonneg{x:CycDec n h}:x.toRat ≥ 0:=by{
  unfold toRat
  simp
  apply Rat.mul_nonneg
  · {
    apply Rat.add_nonneg
    · simp
    · {
      apply Rat.div_nonneg
      · simp
      · {
        rw[Rat.nat_pos_pow_sub_one_cast (StrNat.n_pos h)]
        simp
      }
    }
  }
  · {
    apply zpow_nonneg
    simp
  }
}
def toNNRat(x:CycDec n h):ℚ≥0:=
  ⟨x.toRat, toRat_nonneg⟩
theorem realEq_iff_toNNRatEq{x y:CycDec n h}:x.realEq y = (x.toNNRat = y.toNNRat):=by{
  unfold toNNRat
  rw[Subtype.eq_iff]
  simp
  rw[realEq_iff_toRatEq]
}
theorem add_toNNRat{x y:CycDec n h}:(add x y).toNNRat = x.toNNRat + y.toNNRat:=by{
  unfold toNNRat
  simp[add_toRat]
  rw[Subtype.ext_iff]
  simp
}

def ofNatDiv_loop(m y:ℕ)(hm:m < y)(ld:List (Fin n))(lm:List (Fin y))(hlmnd:lm.Nodup)(hmdleq:ld.length = lm.length)(hdivmod:∀i:Fin ld.length, ((⟨m, hm⟩::lm).get (i.castLE (by{simp[hmdleq]}))).val + (ld.get i).val * y = lm.get (i.cast hmdleq) * n):List (Fin n) × List (Fin n):=
  if hlmnd_ih:⟨m, hm⟩ ∈ lm then
    let i:=Fin.find (lm.get · = ⟨m, hm⟩)
    have hi:i.isSome:=List.mem_iff_find_get_isSome.mp hlmnd_ih
    have a:=i.get hi
    ⟨ld.take a.val.succ, ld.drop a.val.succ⟩
  else
    let r:=m * n
    let d:=r / y
    let m':=r % y
    have hd:d < n:=Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hm (StrNat.n_pos h))
    have hm':m' < y:=Nat.mod_lt _ (Nat.zero_lt_of_lt hm)
    ofNatDiv_loop m' y hm' (⟨d, hd⟩::ld) (⟨m, hm⟩::lm) (List.nodup_cons.mpr ⟨hlmnd_ih, hlmnd⟩) (congrArg Nat.succ hmdleq) (by{
      simp
      intro i
      match i with
      | ⟨0, _⟩ => simp; rw[Nat.mod_add_div']
      | ⟨i' + 1, hi⟩ => {
        simp
        simp at hi
        have hdivmod':=hdivmod ⟨i', hi⟩
        simp at hdivmod'
        exact hdivmod'
      }
    })
termination_by y - lm.length
decreasing_by {
  simp
  apply Nat.sub_lt_sub_left
  · {
    apply (Nat.lt_or_eq_of_le (List.length_nodup_le hlmnd)).resolve_right
    rw[List.nodup_length_eq_card_iff_forall_mem hlmnd]
    simp
    use ⟨m, hm⟩
  }
  · simp
}

theorem ofNatDiv_loop_fst_ne_nil{m y:ℕ}(hm:m < y){ld:List (Fin n)}{lm:List (Fin y)}(hlmnd:lm.Nodup)(hmdleq:ld.length = lm.length)(hdivmod:∀i:Fin ld.length, ((⟨m, hm⟩::lm).get (i.castLE (by{simp[hmdleq]}))).val + (ld.get i).val * y = lm.get (i.cast hmdleq) * n):(ofNatDiv_loop (h:=h) m y hm ld lm hlmnd hmdleq hdivmod).fst ≠ []:=by{
  cases em (⟨m, hm⟩ ∈ lm) with
  | inl hm' => {
    unfold ofNatDiv_loop
    simp[hm']
    intro hn
    symm at hmdleq
    simp[hn] at hmdleq
    simp[hmdleq] at hm'
  }
  | inr hm' => {
    unfold ofNatDiv_loop
    simp[hm']
    apply ofNatDiv_loop_fst_ne_nil
  }
}
termination_by y - lm.length
decreasing_by {
  simp
  apply Nat.sub_lt_sub_left
  · {
    apply (Nat.lt_or_eq_of_le (List.length_nodup_le hlmnd)).resolve_right
    rw[List.nodup_length_eq_card_iff_forall_mem hlmnd]
    simp
    use ⟨m, hm⟩
  }
  · simp
}

theorem ofNatDiv_loop_toNNRat_lemma{m y:ℕ}(hm:m < y){ld:List (Fin n)}{lm:List (Fin y)}(hlmnd:lm.Nodup)(hmdleq:ld.length = lm.length)(hdivmod:∀i:Fin ld.length, ((⟨m, hm⟩::lm).get (i.castLE (by{simp[hmdleq]}))).val + (ld.get i).val * y = lm.get (i.cast hmdleq) * n):
  (m + (StrNat.toNat (h:=h) ld) * y:ℚ) / (n ^ ld.length:ℕ) =
    ((StrNat.toNat (h:=h) (ofNatDiv_loop (h:=h) m y hm ld lm hlmnd hmdleq hdivmod).fst:ℚ) / (n ^ (ofNatDiv_loop (h:=h) m y hm ld lm hlmnd hmdleq hdivmod).fst.length - 1:ℕ) +
    StrNat.toNat (h:=h) (ofNatDiv_loop (h:=h) m y hm ld lm hlmnd hmdleq hdivmod).snd) / (n ^ (ofNatDiv_loop (h:=h) m y hm ld lm hlmnd hmdleq hdivmod).snd.length:ℕ) * y:=by{
  cases em (⟨m, hm⟩ ∈ lm) with
  | inl hmm => {
    unfold ofNatDiv_loop
    simp[hmm]
    rw[StrNat.take_toNat, StrNat.drop_toNat]
    rw[min_eq_left (by{
      apply Nat.succ_le_of_lt
      rw[hmdleq]
      simp
    })]
    let i := (Fin.find (fun x => lm.get x = ⟨m, hm⟩)).get (List.mem_iff_find_get_isSome.mp hmm)
    have hi:i=(Fin.find (fun x => lm.get x = ⟨m, hm⟩)).get (List.mem_iff_find_get_isSome.mp hmm):=rfl
    simp at hi
    repeat rw[←hi]
    apply mul_right_cancel₀ (b:=(n : ℚ) ^ (ld.length - (i.val + 1))) (by{rw[Rat.natCast_pow]; simp; intro hn; have hn':=Nat.ne_zero_of_lt (StrNat.n_pos h); contradiction})
    rw[mul_right_comm, div_mul_cancel₀ _ (by{rw[Rat.natCast_pow]; simp; intro hn; have hn':=Nat.ne_zero_of_lt (StrNat.n_pos h); contradiction})]
    rw[div_add' _ _ _ (by{simp; rw[Nat.sub_eq_zero_iff_le]; simp; exact StrNat.n_gt1 h})]
    rw[Rat.natCast_mul (x:=StrNat.toNat _ / _), Rat.natCast_add (m:=_ % _)]
    rw[Nat.mul_sub, Nat.mul_one, ←Nat.add_sub_assoc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (StrNat.n_pos h))), Nat.mod_add_div']
    have ih:∀i:Fin ld.length, m + StrNat.toNat (h:=h) (ld.take (i.val + 1)) * y = n ^ (i.val + 1) * (lm.get (i.cast hmdleq)).val:=by{
      intro i
      match i with
      | ⟨i', hi'⟩ => induction i' with
        | zero => {
          simp
          have ih:=hdivmod ⟨0, hi'⟩
          simp at ih
          match ld with
          | [] => simp at hi'
          | _::_ => {
            rw[StrNat.toNat_cons]
            simp at ih
            simp
            rw[Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mul_comm n]
            exact ih
          }
        }
        | succ i'' ih => {
          have ih':=ih (Nat.lt_trans (Nat.lt_succ_self _) hi')
          rw[List.take_succ_eq_append_getElem (by{simp; exact hi'})]
          have h_lemma:=StrNat.concat_toNat (h:=h)
          simp at h_lemma
          rw[h_lemma]
          simp at ih'
          simp
          rw[Nat.add_mul, ←Nat.add_assoc, ih']
          rw[min_eq_left_of_lt hi']
          rw[Nat.mul_comm (n ^ _), Nat.mul_comm (n ^ _), Nat.mul_right_comm, Nat.pow_succ' (n:=_ + 1), ←Nat.mul_assoc, ←Nat.add_mul]
          apply congrArg (· * _)
          have ih'':=hdivmod ⟨i'' + 1, hi'⟩
          simp at ih''
          exact ih''
        }
    }
    have hlml:lm.length > 0:=List.length_pos_of_mem hmm
    have hldl:ld.length > 0:=hmdleq ▸ hlml
    have ih':=ih ⟨ld.length - 1, Nat.pred_lt_self hldl⟩
    simp[Nat.sub_add_cancel hldl] at ih'
    rw[Rat.natCast_mul, Rat.natCast_add, ih', Nat.mul_comm, ←Rat.natCast_mul]
    simp
    rw[mul_div_cancel_right₀ _ (by{rw[Rat.natCast_pow]; simp; intro hn; have hn':=Nat.ne_zero_of_lt (StrNat.n_pos h); contradiction})]
    rw[mul_comm _ (y:ℚ), ←mul_div_assoc, eq_div_iff_mul_eq (by{
      simp
      apply Nat.ne_zero_iff_zero_lt.mpr
      apply Nat.lt_pred_of_succ_lt
      simp
      exact StrNat.n_gt1 h
    })]
    have ih'':=Nat.eq_sub_of_add_eq' ih'
    rw[mul_assoc, Rat.natCast_pow, Rat.natCast_mul]
    have hsa_lemma:=Nat.sub_add_cancel (Nat.succ_le_of_lt i.is_lt)
    simp[←hmdleq] at hsa_lemma
    repeat rw[Rat.natCast_mul]
    rw[Rat.natCast_eq]
    rw[Nat.mul_sub, ←Nat.pow_add, hsa_lemma, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm, ←ih', Nat.mul_one]
    rw[Nat.add_comm, Nat.mul_comm]
    have ih2:∀(i:Fin ld.length), (lm.get (i.cast hmdleq)).val + (StrNat.toNat (h:=h) ld) / (n ^ (i.val + 1)) * y = n ^ (ld.length - (i.val + 1)) * (lm.get ⟨ld.length - 1, by{rw[hmdleq]; exact Nat.pred_lt_self hlml}⟩).val:=by{
      intro i
      match i with
      | ⟨i', hi'⟩ => induction hki:ld.length - (i' + 1) generalizing i' with
        | zero => {
          simp
          have hki':=Nat.le_of_sub_eq_zero hki
          have hki'':=Nat.le_antisymm hki' (Nat.succ_le_of_lt hi')
          rw[←hki'']
          rw[Nat.div_eq_zero_iff.mpr (Or.inr (StrNat.toNat_lt_pow (h:=h) _))]
          simp[hki'']
        }
        | succ i'' ih => {
          have hki':=Nat.eq_add_of_sub_eq (Nat.succ_le_of_lt hi') hki
          have hki'':i' + 1 < ld.length:=by{
            rw[hki', Nat.add_comm (_ + 1)]
            simp
          }
          have ih':=ih (i' + 1) hki'' (by{
            apply Nat.sub_eq_of_eq_add
            rw[hki']
            omega
          })
          simp at ih'
          have ih'':=hdivmod ⟨i' + 1, hki''⟩
          simp at ih''
          have ih''':=congrArg (· * n) ih'
          simp[Nat.add_mul] at ih'''
          rw[←ih'', Nat.mul_right_comm (_ ^ _) _ n, ←Nat.pow_succ] at ih'''
          simp
          rw[←ih''']
          rw[Nat.add_assoc, Nat.add_left_cancel_iff]
          rw[←Nat.mod_add_div' (_ / _) n]
          rw[Nat.div_div_eq_div_mul, ←Nat.pow_succ]
          simp
          have ih'_lemma:=StrNat.get_toNat (h:=h) (x:=ld) (i:=⟨i' + 1, hki''⟩)
          simp at ih'_lemma
          rw[←ih'_lemma, Nat.add_mul]
          rw[Nat.mul_right_comm]
          simp
          apply Or.inl
          rfl
        }
    }
    simp at ih2
    apply Nat.eq_sub_of_add_eq
    rw[Nat.mul_comm _ (_ ^ _)]
    have ih2':=ih2 (i.cast hmdleq.symm)
    simp at ih2'
    have h3:(lm.get i).val = m:=by{
      have hi':=Option.eq_some_iff_get_eq.mpr ⟨(List.mem_iff_find_get_isSome.mp hmm), hi.symm⟩
      rw[Fin.find_eq_some_iff] at hi'
      rw[hi'.left]
    }
    simp at h3
    rw[←ih2', h3]
    rw[←Nat.sub_sub, Nat.add_sub_cancel, Nat.mul_comm _ y, Nat.sub_add_cancel]
    apply Nat.mul_le_mul_left
    apply Nat.div_le_self
  }
  | inr hmm => {
    unfold ofNatDiv_loop
    simp[hmm]
    have ih:=ofNatDiv_loop_toNNRat_lemma (m:=m * n % y) (y:=y) (Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) (ld:=⟨m * n / y, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hm (StrNat.n_pos h))⟩::ld) (lm:=⟨m, hm⟩::lm) (by{simp[hmm]; exact hlmnd}) (by{simp; exact hmdleq}) (by{
      intro i
      match i with
      | ⟨0, _⟩ => simp; rw[Nat.mod_add_div']
      | ⟨i' + 1, hi⟩ => {
        simp at hi
        have ih:=hdivmod ⟨i', hi⟩
        simp at ih
        simp
        exact ih
      }
    })
    simp at ih
    rw[←ih]
    rw[StrNat.toNat_cons]
    rw[←Rat.natCast_add]
    rw[add_mul, ←add_assoc, add_right_comm]
    simp
    rw[Rat.natCast_mul (x:=m * n / y)]
    rw[Rat.natCast_add, Nat.mod_add_div']
    rw[←Rat.natCast_mul, mul_comm _ (n:ℚ), mul_assoc, ←mul_add, pow_succ', mul_div_mul_left _ _ (by{simp; exact Nat.ne_zero_of_lt (StrNat.n_pos h)})]
  }
}
termination_by y - lm.length
decreasing_by {
  simp
  apply Nat.sub_lt_sub_left
  · {
    apply (Nat.lt_or_eq_of_le (List.length_nodup_le hlmnd)).resolve_right
    rw[List.nodup_length_eq_card_iff_forall_mem hlmnd]
    simp
    use ⟨m, hm⟩
  }
  · simp
}

def ofNatDiv(x y:ℕ)(hy:y > 0):CycDec n h:=
  let p:=x / y
  let s:=x % y
  let r:=ofNatDiv_loop (h:=h) s y (Nat.mod_lt x hy) [] [] (by{simp}) (by{simp}) (by{simp})
  ⟨List.append r.snd (StrNat.ofNat' (h:=h) p), r.fst, -r.snd.length, ofNatDiv_loop_fst_ne_nil (Nat.mod_lt x hy) (by{simp}) (by{simp}) (by{simp})⟩
theorem ofNatDiv_toNNRat{x y:ℕ}{hy:y > 0}:(ofNatDiv (h:=h) x y hy).toNNRat = NNRat.divNat x y:=by{
  rw[ofNatDiv]
  rw[toNNRat, Subtype.ext_iff]
  simp
  rw[Rat.mkRat_eq_div]
  simp
  rw[toRat]
  have ih:=fun x y (hy:y > 0) => @ofNatDiv_loop_toNNRat_lemma (n:=n) (h:=h) (m:=x % y) (y:=y) (ld:=[]) (lm:=[]) (Nat.mod_lt x hy) (by{simp}) (by{simp}) (by{simp})
  simp at ih
  rw[StrNat.toNat_nil] at ih
  simp at ih
  have h_lemma:=(@StrNat.append_toNat n h · (StrNat.ofNat' (h:=h) (x / y)))
  simp at h_lemma
  rw[h_lemma]
  simp
  rw[←div_eq_mul_inv]
  rw[add_right_comm, add_comm (StrNat.toNat (h:=h) (Prod.snd _):ℚ)]
  rw[add_div]
  rw[mul_div_cancel_right₀ _ (by{
    rw[Rat.natCast_pow]
    simp
    intro hn
    have hn':=Nat.ne_zero_of_lt (StrNat.n_pos h)
    contradiction
  })]
  apply eq_div_of_mul_eq (by{simp; exact Nat.ne_zero_of_lt hy})
  rw[add_mul]
  repeat rw[Rat.natCast_mul]
  symm
  nth_rw 1 [←Nat.mod_add_div' x y]
  simp
  rw[ih _ _ hy]
  simp
  repeat rw[Rat.natCast_pow_pred (StrNat.n_pos h)]
  apply Or.inl
  apply (congrArg₂ (· / ·) · rfl)
  apply (congrArg₂ (· + ·) · rfl)
  apply congrArg₂ (· / ·) rfl rfl
}

def ofNNRat(x:ℚ≥0):CycDec n h:=
  ofNatDiv x.num x.den x.den_pos
theorem ofNNRat_toNNRat{x:ℚ≥0}:(ofNNRat (h:=h) x).toNNRat = x:=by{
  unfold ofNNRat
  rw[ofNatDiv_toNNRat]
  simp
}

theorem toNNRat_ofNNRat_realEq{x:CycDec n h}:(ofNNRat (h:=h) x.toNNRat).realEq x:=by{
  rw[realEq_iff_toNNRatEq]
  rw[ofNNRat_toNNRat]
}

@[inline] def realEq.equivalence:Equivalence (realEq (h:=h)) where
  refl:=fun _ => realEq.of_cycEq (cycEq_refl _)
  symm:=realEq.symm
  trans:=realEq.trans
def realEq.setoid:Setoid (CycDec n h):=Setoid.mk realEq equivalence

end CycDec

def CycDecRatQuot(n:ℕ)(h:n ≥ 2):=Quotient (CycDec.realEq.setoid (h:=h))

namespace CycDecRatQuot

variable {n:ℕ}
variable {h:n ≥ 2}

def toNNRat(a:CycDecRatQuot n h):ℚ≥0:=
  a.lift CycDec.toNNRat (fun x y => by{simp[←CycDec.realEq_iff_toNNRatEq]; exact id})
def ofNNRat(x:ℚ≥0):CycDecRatQuot n h:=
  Quotient.mk CycDec.realEq.setoid (CycDec.ofNNRat (h:=h) x)
def add(a b:CycDecRatQuot n h):CycDecRatQuot n h:=
  Quotient.liftOn₂ a b (fun x y => Quotient.mk CycDec.realEq.setoid (CycDec.add x y)) (fun a0 b0 a1 b1 hx hy => by{
    apply Quotient.sound
    exact CycDec.add_realEq_congr hx hy
  })
@[simp] theorem mk_toNNRat{a:CycDec n h}:toNNRat (Quotient.mk CycDec.realEq.setoid a) = a.toNNRat:=rfl
@[simp] theorem mk_add{a b:CycDec n h}:add (Quotient.mk CycDec.realEq.setoid a) (Quotient.mk CycDec.realEq.setoid b) = Quotient.mk CycDec.realEq.setoid (CycDec.add a b):=rfl
@[simp] theorem add_toNNRat{x y:CycDecRatQuot n h}:(x.add y).toNNRat = x.toNNRat + y.toNNRat:=
  Quotient.inductionOn₂ x y (motive:=fun a b:CycDecRatQuot n h => (a.add b).toNNRat = a.toNNRat + b.toNNRat)
  (by{
    intro a b
    simp
    rw[CycDec.add_toNNRat]
  })

@[simp] theorem ofNNRat_toNNRat{a:CycDecRatQuot n h}:ofNNRat (h:=h) a.toNNRat = a:=by{
  apply Quotient.inductionOn (motive:=fun x => ofNNRat (h:=h) (CycDecRatQuot.toNNRat x) = x)
  intro a'
  simp[ofNNRat]
  apply Quotient.sound
  exact CycDec.toNNRat_ofNNRat_realEq
}
@[simp] theorem toNNRat_ofNNRat{k:ℚ≥0}:(ofNNRat (h:=h) k).toNNRat = k:=
  by simp[ofNNRat, CycDec.ofNNRat_toNNRat]
@[simp] theorem leftInverse_ofNNRat:LeftInverse ofNNRat (toNNRat (h:=h)):=
  by intro _; simp
@[simp] theorem rightInverse_ofNNRat:RightInverse ofNNRat (toNNRat (h:=h)):=
  by intro _; simp

@[inline] instance equivNNRat:CycDecRatQuot n h ≃ ℚ≥0 where
  toFun:=toNNRat
  invFun:=ofNNRat
  left_inv:=leftInverse_ofNNRat
  right_inv:=rightInverse_ofNNRat

end CycDecRatQuot
