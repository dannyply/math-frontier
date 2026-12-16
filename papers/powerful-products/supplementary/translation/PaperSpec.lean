import Mathlib

/- Independent reading of manuscript.tex. All the claims below are propositions.
   The data supplied to the reduced deduction stand for fixed, externally
   checked lists and the choice table, which the manuscript does not print. -/
namespace PaperRead

noncomputable section
open scoped Classical

-- A start a is the first term. The paper's n is its predecessor.
def lastTerm (a k : ℕ) := a + k - 1
def window (a k : ℕ) := ∏ i ∈ Finset.range k, (a + i)
def simple (p x : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ ¬ p ^ 2 ∣ x
def hit (x : ℕ) (lo : ℕ := 2) : Prop := ∃ p ≥ lo, simple p x
def powerful (x : ℕ) : Prop :=
  0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x
def bad (a k : ℕ) : Prop := 1 ≤ a ∧ powerful (window a k)
def large (a k : ℕ) : Prop := k ^ 3 ≤ lastTerm a k

def conclusion : Prop :=
  ∀ n k : ℕ, 3 ≤ k → ∃ p : ℕ, p.Prime ∧
    p ∣ (∏ i ∈ Finset.range k, (n + 1 + i)) ∧
    ¬ p ^ 2 ∣ (∏ i ∈ Finset.range k, (n + 1 + i))

def P (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x), p
def K (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors.filter (fun p => Odd (x.factorization p)), p

def arithmeticLower : Prop := ∀ n k : ℕ, 3 ≤ k → powerful (window (n+1) k) → k^3 ≤ n+k
def arithmeticOdd : Prop := ∀ n k : ℕ, 360 ≤ k → k ≤ 1049 → k^2 ≤ n →
  ∃ p ≥ k, p.Prime ∧ Odd ((window (n+1) k).factorization p)

def noProgression (d : ℕ) : Prop := ∀ x : ℕ, 0 < x →
  ¬ (powerful x ∧ powerful (x+d) ∧ powerful (x+2*d))

-- Explicit uses of EMW 1.1 and the D=1 consequence of EMW 15.3.
def progressionUse : Prop := noProgression 1 ∧ noProgression 2

def logWeightStar (N : ℕ) : ℝ :=
  Real.log (N : ℝ)
    + (309/100 : ℝ) * (∑ p ∈ N.primeFactors.filter (fun p => p^3 ∣ N), Real.log (p : ℝ))
    + (1801/1000 : ℝ) * (∑ p ∈ N.primeFactors,
        ((N.factorization p - 3 : ℕ) : ℝ) * Real.log (p : ℝ))

def Ctwo (N : ℕ) : ℝ :=
  if ¬ 2 ∣ N then 15625/1000 else if ¬ 4 ∣ N then 1422431/100000
  else if ¬ 8 ∣ N then 131952/10000 else 133491/10000

def threeTermUse : Prop := ∀ N : ℕ, 2 ≤ N →
  (2 - 19/(6 * Real.sqrt 3)) * logWeightStar N <
  Ctwo N + (2 - 2 / Real.sqrt 3) * Real.log (P N : ℝ)
  + 7/(2 * Real.sqrt 3) * Real.log (P (N^2-1) : ℝ)

structure Data where
  three : Finset ℕ
  four : Finset ℕ
  old : Finset ℕ
  threeCount : three.card = 54
  fourCount : four.card = 86
  oldCount : old.card = 14
  threeWitness : ∀ N ∈ three, hit (N-1) 3
  fourWitness : ∀ N ∈ four, hit (N-1) 5
  oldWitness : ∀ N ∈ old, hit (N-1) 3
  -- k, a mod 88200, scale d, position in the scaled list
  chosen : ℕ → ℕ → ℕ → ℕ → Prop

-- e denotes 100 times the stated exponent, so no fractional powers are needed.
def weight (N b : ℕ) := N ^ 100 * b ^ 309
def form (N c b h : ℕ) : Prop :=
  1 < N ∧ 0 < b ∧ 0 < h ∧ P N = c ∧ b = K N / c ∧
  Squarefree b ∧ Nat.Coprime c (b*h) ∧ N = c * b^3 * h^2

-- (1) Three and four. For four the right-hand simple part is determined
-- by the centre residue and the prescribed simple part of N² - 1.
def oddEstimate : Prop := ∀ N b h : ℕ, Odd N → form N 1 b h →
  P (N^2 - 1) = 1 → weight N b < 2^13127

def row4 (N c t r e m B : ℕ) : Prop :=
  ((N % 36 = 10 ∨ N % 36 = 26) ∧ c = 2 ∧ t = 1 ∧ r = 1 ∧
    e = 12450 ∧ m = 7 ∧ B = 671575) ∨
  (((N % 36 = 4 ∧ r = 1) ∨ (N % 36 = 32 ∧ r = 3)) ∧ c = 1 ∧ t = 3 ∧
    e = 13080 ∧ m = 2 ∧ B = 2326009) ∨
  (((N % 36 = 14 ∧ r = 3) ∨ (N % 36 = 22 ∧ r = 1)) ∧ c = 2 ∧ t = 3 ∧
    e = 14312 ∧ m = 5 ∧ B = 6244174)

def fourEstimate : Prop := ∀ N c t r e m B b h : ℕ,
  row4 N c t r e m B → form N c b h → P (N^2 - 1) = t → weight N b < 2^e

def threeSearch (D : Data) : Prop := ∀ N b h : ℕ, Odd N → form N 1 b h →
  (∀ p : ℕ, simple p (N+1) → p = 2) →
  3 ≤ h → b ≤ 2147899 → weight N b < 2^13127 →
  N ∈ D.three ∨ hit (N-1) 3

def fourSearch (D : Data) : Prop := ∀ N c t r e m B b h : ℕ,
  row4 N c t r e m B → form N c b h → P (N+1) = r →
  m ≤ h → b ≤ B → weight N b < 2^e → N ∈ D.four ∨ hit (N-1) 5

def «first» (D : Data) : Prop :=
  noProgression 1 ∧ oddEstimate ∧ fourEstimate ∧ threeSearch D ∧ fourSearch D

-- (2) The two short-interval search domains.
def interior (a k d N : ℕ) : Prop :=
  (d = 1 ∨ d = 2) ∧ a ≤ d * (N-1) ∧ d * (N+1) ≤ lastTerm a k ∧ Even N

def oldCentre (a k N c b h : ℕ) : Prop :=
  interior a k 1 N ∧ form N c b h ∧ P (N+1) = 1 ∧ P (N-1) = 1 ∧
  (N % 5 = 2 ∨ N % 5 = 3) ∧
  ((c = 3 ∧ b ≤ 709330 ∧ weight N b < 2^12000) ∨
   (c = 6 ∧ b ≤ 2559690 ∧ weight N b < (20 * 2^128)^100))

-- No simple small prime in the entire product, one in every previously
-- excluded subinterval, and one in some term of every step-two triple.
def smallHit (k x : ℕ) : Prop := ∃ p < k, simple p x

def residueChecks (a k : ℕ) : Prop :=
  ¬ smallHit k (window a k) ∧
  ∀ d : ℕ, (d = 1 ∨ d = 2) →
    (∀ x s : ℕ, 3 ≤ s → s ≤ 8 → a ≤ d*x → d*(x+s-1) ≤ lastTerm a k →
      smallHit k (window x s)) ∧
    (∀ x : ℕ, a ≤ d*x → d*(x+4) ≤ lastTerm a k →
      smallHit k x ∨ smallHit k (x+2) ∨ smallHit k (x+4))

-- E here is in whole bits. The last column splits the two search methods.
def rowLate (c t E B b₀ : ℕ) : Prop :=
  (c = 1 ∧ t = 5 ∧ E = 140 ∧ B = 7836395 ∧ b₀ = 100000) ∨
  (c = 1 ∧ t = 7 ∧ E = 146 ∧ B = 15013062 ∧ b₀ = 150000) ∨
  (c = 2 ∧ t = 3 ∧ E = 144 ∧ B = 10538837 ∧ b₀ = 9930005) ∨
  (c = 3 ∧ t = 1 ∧ E = 120 ∧ B = 709330 ∧ b₀ = 10000) ∨
  (c = 3 ∧ t = 5 ∧ E = 148 ∧ B = 15900800 ∧ b₀ = 200000) ∨
  (c = 6 ∧ t = 1 ∧ E = 133 ∧ B = 2559690 ∧ b₀ = 100000) ∨
  (c = 7 ∧ t = 1 ∧ E = 126 ∧ B = 1224203 ∧ b₀ = 8192) ∨
  (c = 14 ∧ t = 1 ∧ E = 139 ∧ B = 4417663 ∧ b₀ = 100000)

def lateCentre (D : Data) (a k d N c b h : ℕ) : Prop :=
  interior a k d N ∧ form N c b h ∧ residueChecks a k ∧
  D.chosen k (a % 88200) d (N - (a+d-1)/d) ∧
  ∃ t E B b₀ : ℕ, rowLate c t E B b₀ ∧
    ((P (N+1) = 1 ∧ P (N-1) = t) ∨ (P (N+1) = t ∧ P (N-1) = 1)) ∧
    b ≤ B ∧ weight N b < 2^(100*E) ∧
    (c = 1 → (N % 9 = 1 ∨ N % 9 = 8) ∧ ¬ 5 ∣ N ∧
      (t = 5 → 2 ≤ N % 7 ∧ N % 7 ≤ 5)) ∧
    (c = 6 → b ≤ b₀ → (c*b % 5 = 2 ∨ c*b % 5 = 3) →
      weight N b < (20 * 2^128)^100)

def shortened (N c b h : ℕ) : Prop :=
  c = 1 →
    (P (N+1) * P (N-1) = 5 → 17 ≤ h ∧ b ≤ 3282021) ∧
    (P (N+1) * P (N-1) = 7 → 8 ≤ h ∧ b ≤ 8322039)

def earlier (k : ℕ) : Prop := ∀ j : ℕ, 3 ≤ j → j < k → ∀ a, ¬ bad a j

def «select» (D : Data) : Prop :=
  ∀ a k : ℕ, bad a k → large a k → earlier k →
    ((k = 6 ∨ k = 8) → ∃ N c b h, oldCentre a k N c b h) ∧
    ((k = 9 ∨ k = 10) → ∃ d N c b h, lateCentre D a k d N c b h)

-- (3),(4) Searches themselves do not assume a powerful interval.
def oldList (D : Data) : Prop :=
  ∀ a k N c b h : ℕ, 1 ≤ a → (k = 6 ∨ k = 8) → large a k →
  oldCentre a k N c b h → N ∈ D.old ∨ hit (window a k)

def filtered (D : Data) : Prop :=
  ∀ a k d N c b h : ℕ, 1 ≤ a → (k = 9 ∨ k = 10) → large a k →
  lateCentre D a k d N c b h → shortened N c b h → hit (window a k)

-- (5)–(8) Positions x,y are values in the interval, with no ordering imposed
-- on their kernels until the search. Distances are measured in the integers.
def pairAt (a k r x y : ℕ) : Prop :=
  a ≤ x ∧ x ≤ lastTerm a k ∧ a ≤ y ∧ y ≤ lastTerm a k ∧
  1 ≤ Nat.dist x y ∧ Nat.dist x y ≤ r

def distinctPair (r x y : ℕ) : Prop :=
  K x < K y ∧ ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ x = K x * u^2 ∧ y = K y * v^2 ∧
    (Nat.gcd u v)^2 ≤ r

def pairBound : Prop := ∀ a k : ℕ, 12 ≤ k → k ≤ 28 → 500000000 < a →
  large a k → bad a k → lastTerm a k < 2^208 ∧
  ∃ x y, pairAt a k 8 x y ∧ K x * K y ≤ 64999999

def test1 : Prop := ∀ a k x y : ℕ, 12 ≤ k → k ≤ 28 → 500000000 < a →
  large a k → lastTerm a k < 2^208 → pairAt a k 8 x y →
  K x * K y ≤ 64999999 → distinctPair 8 x y → hit (window a k)

def dichotomy : Prop := ∀ a k : ℕ, 29 ≤ k → k ≤ 32 → large a k → bad a k →
  lastTerm a k < 31*10^16 ∨
  (lastTerm a k < 2^90 ∧ ∃ x y, pairAt a k 31 x y ∧ K x ≤ 3000 ∧ K y ≤ 3000)

def test2 : Prop := ∀ a k x y : ℕ, 1 ≤ a → 29 ≤ k → k ≤ 32 →
  31*10^16 ≤ lastTerm a k → lastTerm a k < 2^90 → pairAt a k 31 x y →
  K x ≤ 3000 → K y ≤ 3000 → distinctPair 31 x y → hit (window a k)

-- (9),(10) Only the first three columns constrain the search assertion.
def cubeRow (k U count : ℕ) : Prop :=
  (29 ≤ k ∧ k ≤ 32 ∧ U = 31*10^16 ∧ count = 4) ∨
  (k = 33 ∧ U = 106*10^17 ∧ count = 4) ∨
  (k = 34 ∧ U = 15*10^17 ∧ count = 4) ∨
  (35 ≤ k ∧ k ≤ 39 ∧ U = 64*10^15 ∧ count = 4) ∨
  (40 ≤ k ∧ k ≤ 43 ∧ U = 11*10^15 ∧ count = 4) ∨
  (44 ≤ k ∧ k ≤ 48 ∧ U = 11*10^15 ∧ count = 3) ∨
  (49 ≤ k ∧ k ≤ 60 ∧ U = 93*10^14 ∧ count = 4) ∨
  (61 ≤ k ∧ k ≤ 75 ∧ U = 68*10^15 ∧ count = 5) ∨
  (76 ≤ k ∧ k ≤ 90 ∧ U = 44*10^16 ∧ count = 6) ∨
  (91 ≤ k ∧ k ≤ 104 ∧ U = 24*10^17 ∧ count = 8) ∨
  (105 ≤ k ∧ k ≤ 123 ∧ U = 175*10^17 ∧ count = 8) ∨
  (124 ≤ k ∧ k ≤ 139 ∧ U = 65*10^16 ∧ count = 9) ∨
  (140 ≤ k ∧ k ≤ 359 ∧ U = 36*10^14 ∧ count = 9)

def midBound : Prop := ∀ a k U count : ℕ, 33 ≤ k → cubeRow k U count →
  large a k → bad a k → lastTerm a k < U

def carriers (a k count : ℕ) : Prop :=
  count ≤ ((Finset.range k).filter
    (fun i => ∃ p ≥ k, Nat.Prime p ∧ p^3 ∣ a+i)).card

def multiSieve : Prop := ∀ a k U count : ℕ, 1 ≤ a → cubeRow k U count →
  lastTerm a k < U → carriers a k count → hit (window a k)

-- (11),(12) There are seven rows with a search. Higher finite k have
-- the direct contradiction H < 3 log k.
def sieveRow (l u U : ℕ) : Prop :=
  (l = 360 ∧ u = 439 ∧ U = 12*10^16) ∨
  (l = 440 ∧ u = 449 ∧ U = 10^17) ∨
  (l = 450 ∧ u = 459 ∧ U = 17*10^15) ∨
  (l = 460 ∧ u = 479 ∧ U = 45*10^14) ∨
  (l = 480 ∧ u = 509 ∧ U = 13*10^14) ∨
  (l = 510 ∧ u = 599 ∧ U = 6*10^14) ∨
  (l = 600 ∧ u = 1049 ∧ U = 2*10^13)

def H (a k : ℕ) : ℝ := Real.log (lastTerm a k : ℝ)

def finite : Prop := ∀ a k : ℕ, 360 ≤ k → k < 12000 → large a k → bad a k →
  (∀ l u U, sieveRow l u U → l ≤ k → k ≤ u → H a k < Real.log (U : ℝ)) ∧
  (1050 ≤ k → H a k < 3 * Real.log (k : ℝ))

def sieve : Prop := ∀ l u U p t : ℕ, sieveRow l u U → p.Prime → l ≤ p →
  0 < t → t ≤ U → p^3 ∣ t →
  (∃ i ≤ (l-1)/2, hit (t-i) u) ∧ (∃ i ≤ (l-1)/2, hit (t+i) u)

-- (13) Last row d=120, L=32, J=x₀=975. Both signs are always available.
-- Use coprime numerator/denominator pairs and a Bool sign as shift indices.
def slopes : Finset (ℕ × ℕ) :=
  ((Finset.range 32).product (Finset.range 32)).filter (fun z =>
    1 ≤ z.1 ∧ z.1 < z.2 ∧ Nat.Coprime z.1 z.2 ∧ z.1*z.2 ∣ 120 ∧
    z.1^2+z.2^2 < 32^2 ∧ 120*(z.1^2+z.2^2) ≤ 975*(z.1*z.2))

abbrev Target := (ℕ × ℕ) × Bool

def targets : Finset Target := slopes.product Finset.univ

def shift (j : Target) : ℤ :=
  let u := j.1.1
  let v := j.1.2
  let n : ℕ := 120 * (u^2+v^2) / (u*v)
  if j.2 then (n : ℤ) else -(n : ℤ)

def blocked (j : Target) (p : ℕ) : Prop :=
  p ∣ 120 * (j.1.2^2 - j.1.1^2) ∨
    ∃ i ∈ targets, shift i ≠ shift j ∧ (p : ℤ)^2 ∣ shift j - shift i

def gain (j : Target) : ℝ :=
  let h := Real.sqrt ((j.1.1 : ℝ)^2 + (j.1.2 : ℝ)^2)
  let g : ℝ := if 3*h ≤ 32 then (2 * Real.sqrt (24/h) - 2)/31
                else (32/h - 1)/62
  (⌊10000000 * g⌋₊ : ℝ) / 10000000

def Ucost (j : Target) (X : ℕ) : ℝ :=
  let y := ((X : ℤ) + shift j).toNat
  ∑ p ∈ y.primeFactors.filter (fun p => ¬ blocked j p ∧ 2 ≤ y.factorization p),
    (y.factorization p : ℝ) * Real.log (p : ℝ)

def branchPart (y : ℕ) : ℕ :=
  ∏ p ∈ y.primeFactors.filter (fun p => ¬ p ∣ 120 ∧ ¬ p^2 ∣ y), p

def saving (X : ℕ) : ℝ :=
  (∑ p ∈ (Nat.gcd X 120).primeFactors.filter (fun p => Odd p), Real.log (p : ℝ)) / 2
  + (if 2 ∣ X then Real.log 2 else 0)

-- Euler's constant as the supremum of the lower harmonic approximants.
def gamma : ℝ := sSup (Set.range (fun n : ℕ =>
  (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ)+1)) - Real.log ((n : ℝ)+1)))

def theta32 : ℝ :=
  (32 * (1 - gamma + Real.log (32/31)) + Real.log 31) / 62
    - Real.log (2 * Real.pi * Real.exp 1) / 2

def centreCost (a k X : ℕ) : Prop :=
  (∑ j ∈ targets, gain j * Ucost j X) <
    H a k + 2 * Real.log 32 + Real.log 2 + 4*theta32 - saving X
    + Real.log ((branchPart (X-240) : ℝ) * (branchPart (X+240) : ℝ)) / 2
    + 1/1000

def localBound : Prop := ∀ a k : ℕ, 12000 ≤ k → large a k → bad a k →
  ∀ x : ℕ, 975 ≤ x → x < k-975 → centreCost a k (a+x)

def reduced (D : Data) : Prop :=
  «first» D → «select» D → oldList D → filtered D → pairBound → test1 →
  dichotomy → test2 → midBound → multiSieve → finite → sieve → localBound → conclusion

-- The headline names external theorems, as opposed to the thirteen
-- consequences above. Here the five arguments stand for those exact
-- external statements with the paper's normalizations. They are fixed
-- parameters, never intended to be quantified over arbitrary assumptions.
def headline (EMW11 EMW35 EMW153 EMW27 EMW1512 : Prop) : Prop :=
  EMW11 → EMW35 → EMW153 → EMW27 → EMW1512 →
  arithmeticLower → arithmeticOdd → conclusion

end
end PaperRead
