import JocelynWorkspace.Erdos137.FixedWidth.WidthFourFiveClosure

/- Binary modular exponentiation lemma adapted from CompleteClosure. -/
namespace E137Cert
set_option maxRecDepth 4000

def expMod (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 =>
    if e = 0 then 1 % m
    else
      let h := expMod a (e / 2) m k
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

theorem expMod_spec (a e m k : ℕ) (hk : e < 2 ^ k) :
    ((expMod a e m k : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [expMod]
  | succ k ih =>
    simp only [expMod]
    split_ifs with h0 hpar
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have he : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [ih _ hlt, ← pow_add, he]
    · have hlt : e / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have he : e / 2 + e / 2 + 1 = e := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_mod]
      push_cast
      rw [ih _ hlt, ← pow_add, ← pow_succ, he]

/-- Soundness of a compressed Lucas tree. Each prime power appears only once. -/
def Factors (m a n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → (a : ZMod m) ^ ((m - 1) / q) ≠ 1

theorem doneFactors (m a : ℕ) : Factors m a 1 := by
  intro q hq hd
  exact (hq.not_dvd_one hd).elim

theorem addFactor {m a q j n : ℕ} (hq : q.Prime) (hm : 1 < m)
    (h : (m-1)/q < 2^128)
    (ht : expMod a ((m-1)/q) m 128 < m)
    (hn : expMod a ((m-1)/q) m 128 ≠ 1)
    (rest : Factors m a n) : Factors m a (q^j*n) := by
  intro r hr hd
  rcases hr.dvd_mul.mp hd with hd|hd
  · have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)
    subst r
    let : NeZero m := ⟨by omega⟩
    let : Fact (1 < m) := ⟨hm⟩
    rw [← expMod_spec _ _ _ 128 h]
    intro hbad
    have hval := congrArg ZMod.val hbad
    rw [ZMod.val_natCast_of_lt ht, ZMod.val_one] at hval
    exact hn hval
  · exact rest r hr hd

theorem provePrime {m a n : ℕ} (eq : m - 1 = n) (size : m - 1 < 2^128)
    (base : expMod a (m-1) m 128 = 1) (fs : Factors m a n) : m.Prime := by
  apply lucas_primality m (a : ZMod m)
  · rw [← expMod_spec _ _ _ 128 size, base, Nat.cast_one]
  · intro q hq hd
    exact fs q hq (eq ▸ hd)
end E137Cert
