import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

namespace Paper.Table1Threshold17AliasInteger

abbrev Counts := Fin 10 × Fin 9

def highCount : ℕ :=
  (List.range (17+1)).foldl (fun acc i => if 10 ≤ i then acc + Nat.fast_choose 17 i else acc) 0

def denominator : ℕ :=
  2740946218059307605908520960000000 *
    ((2^17-highCount)*20404066139399312202792960000000 +
      highCount*55464002213405654539818183437977)

def numerator (z : Counts) : ℕ :=
  (9 : ℕ).choose z.1.val * (8 : ℕ).choose z.2.val * 20404066139399312202792960000000 *
    (if 10 ≤ z.1.val+z.2.val then 7450664297334159593182242641834911
      else 2740946218059307605908520960000000)

def moment (c : Counts → ℕ) (k A B : ℕ) : ℕ :=
  ∑ z, numerator z * (A^(c z) * B^(k-c z))

theorem denominator_pos : 0 < denominator := by decide +kernel

theorem firstAxisMassCertificate :
    (moment (fun z => z.1.val) 9 55621 50000 *
      moment (fun z => z.1.val) 9 50000 55621) * 10^18 ≤
      1026172277713792210 * (denominator^2 * (55621*50000)^9) := by
  decide +kernel

theorem secondAxisMassCertificate :
    (moment (fun z => z.2.val) 8 112681 100000 *
      moment (fun z => z.2.val) 8 100000 112681) * 10^18 ≤
      1029177607818534134 * (denominator^2 * (112681*100000)^8) := by
  decide +kernel

theorem firstAxisPowerCertificate :
    (2*1026172277713792210^500*50000^256)*10^18 ≤
      1165089073044*((10^18)^500*55621^256) := by
  decide +kernel

theorem secondAxisPowerCertificate :
    (2*1029177607818534134^500*100000^256)*10^18 ≤
      187247910616*((10^18)^500*112681^256) := by
  decide +kernel

end Paper.Table1Threshold17AliasInteger