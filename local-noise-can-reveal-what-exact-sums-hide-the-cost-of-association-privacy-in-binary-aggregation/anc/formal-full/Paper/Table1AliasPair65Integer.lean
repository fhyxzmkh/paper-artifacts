import Paper.Table1AliasIntegerKernel
import Paper.Table1PairwiseRows

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

namespace Paper.Table1AliasInteger

namespace table1Pair65Budget1Sample1000

def numerator : ℕ → ℕ → ℕ :=
  pairNumerator 65 33 32 table1PairwiseData1.densityNumerator

def denominator : ℕ :=
  table1PairwiseData1.denominator * 2^65

theorem denominator_pos : 0 < denominator := by decide +kernel

theorem firstMassCertificate :
    (firstMoment 33 32 numerator 106221 100000 *
      firstMoment 33 32 numerator 100000 106221) * 10^18 ≤
      1030432561061475653 * (denominator^2 * (106221*100000)^33) := by
  decide +kernel

theorem firstPowerCertificate :
    (2*1030432561061475653^500*100000^512)*10^18 ≤
      246093056627*((10^18)^500*106221^512) := by
  decide +kernel

theorem secondMassCertificate :
    (secondMoment 33 32 numerator 21283 20000 *
      secondMoment 33 32 numerator 20000 21283) * 10^18 ≤
      1031335133675201787 * (denominator^2 * (21283*20000)^32) := by
  decide +kernel

theorem secondPowerCertificate :
    (2*1031335133675201787^500*20000^512)*10^18 ≤
      149788165531*((10^18)^500*21283^512) := by
  decide +kernel

end table1Pair65Budget1Sample1000

namespace table1Pair65Budget2Sample1000

def numerator : ℕ → ℕ → ℕ :=
  pairNumerator 65 33 32 table1PairwiseData2.densityNumerator

def denominator : ℕ :=
  table1PairwiseData2.denominator * 2^65

theorem denominator_pos : 0 < denominator := by decide +kernel

theorem firstMassCertificate :
    (firstMoment 33 32 numerator 21253 20000 *
      firstMoment 33 32 numerator 20000 21253) * 10^18 ≤
      1030650210185606793 * (denominator^2 * (21253*20000)^33) := by
  decide +kernel

theorem firstPowerCertificate :
    (2*1030650210185606793^500*20000^512)*10^18 ≤
      221244172681*((10^18)^500*21253^512) := by
  decide +kernel

theorem secondMassCertificate :
    (secondMoment 33 32 numerator 106461 100000 *
      secondMoment 33 32 numerator 100000 106461) * 10^18 ≤
      1031564563965011308 * (denominator^2 * (106461*100000)^32) := by
  decide +kernel

theorem secondPowerCertificate :
    (2*1031564563965011308^500*100000^512)*10^18 ≤
      134177705463*((10^18)^500*106461^512) := by
  decide +kernel

end table1Pair65Budget2Sample1000

namespace table1Pair65Budget4Sample1000

def numerator : ℕ → ℕ → ℕ :=
  pairNumerator 65 33 32 table1PairwiseData4.densityNumerator

def denominator : ℕ :=
  table1PairwiseData4.denominator * 2^65

theorem denominator_pos : 0 < denominator := by decide +kernel

theorem firstMassCertificate :
    (firstMoment 33 32 numerator 53213 50000 *
      firstMoment 33 32 numerator 50000 53213) * 10^18 ≤
      1031472757444669076 * (denominator^2 * (53213*50000)^33) := by
  decide +kernel

theorem firstPowerCertificate :
    (2*1031472757444669076^500*50000^512)*10^18 ≤
      151868748097*((10^18)^500*53213^512) := by
  decide +kernel

theorem secondMassCertificate :
    (secondMoment 33 32 numerator 53313 50000 *
      secondMoment 33 32 numerator 50000 53313) * 10^18 ≤
      1032398350549888919 * (denominator^2 * (53313*50000)^32) := by
  decide +kernel

theorem secondPowerCertificate :
    (2*1032398350549888919^500*50000^512)*10^18 ≤
      90942096564*((10^18)^500*53313^512) := by
  decide +kernel

end table1Pair65Budget4Sample1000

end Paper.Table1AliasInteger
