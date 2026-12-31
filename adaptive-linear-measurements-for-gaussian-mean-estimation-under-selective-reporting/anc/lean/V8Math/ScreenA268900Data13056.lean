import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows13056_13088 : List CellEndpoint := [
  ⟨3401289,3695889⟩,
  ⟨3401246,3695850⟩,
  ⟨3401203,3695811⟩,
  ⟨3401159,3695772⟩,
  ⟨3401116,3695733⟩,
  ⟨3401072,3695694⟩,
  ⟨3401029,3695656⟩,
  ⟨3400986,3695617⟩,
  ⟨3400942,3695578⟩,
  ⟨3400899,3695539⟩,
  ⟨3400855,3695500⟩,
  ⟨3400812,3695461⟩,
  ⟨3400769,3695422⟩,
  ⟨3400725,3695383⟩,
  ⟨3400682,3695344⟩,
  ⟨3400639,3695306⟩,
  ⟨3400595,3695267⟩,
  ⟨3400552,3695228⟩,
  ⟨3400509,3695189⟩,
  ⟨3400465,3695150⟩,
  ⟨3400422,3695111⟩,
  ⟨3400378,3695072⟩,
  ⟨3400335,3695034⟩,
  ⟨3400292,3694995⟩,
  ⟨3400248,3694956⟩,
  ⟨3400205,3694917⟩,
  ⟨3400162,3694878⟩,
  ⟨3400118,3694839⟩,
  ⟨3400075,3694800⟩,
  ⟨3400032,3694762⟩,
  ⟨3399988,3694723⟩,
  ⟨3399945,3694684⟩
]

theorem screenA268900Block13056_13088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13056 screenA268900Boundary13088 screenA268900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13056 screenA268900Rows13056_13088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13088_13120 : List CellEndpoint := [
  ⟨3399902,3694645⟩,
  ⟨3399858,3694606⟩,
  ⟨3399815,3694567⟩,
  ⟨3399772,3694529⟩,
  ⟨3399729,3694490⟩,
  ⟨3399685,3694451⟩,
  ⟨3399642,3694412⟩,
  ⟨3399599,3694373⟩,
  ⟨3399555,3694335⟩,
  ⟨3399512,3694296⟩,
  ⟨3399469,3694257⟩,
  ⟨3399425,3694218⟩,
  ⟨3399382,3694179⟩,
  ⟨3399339,3694141⟩,
  ⟨3399296,3694102⟩,
  ⟨3399252,3694063⟩,
  ⟨3399209,3694024⟩,
  ⟨3399166,3693985⟩,
  ⟨3399122,3693947⟩,
  ⟨3399079,3693908⟩,
  ⟨3399036,3693869⟩,
  ⟨3398993,3693830⟩,
  ⟨3398949,3693791⟩,
  ⟨3398906,3693753⟩,
  ⟨3398863,3693714⟩,
  ⟨3398820,3693675⟩,
  ⟨3398776,3693636⟩,
  ⟨3398733,3693598⟩,
  ⟨3398690,3693559⟩,
  ⟨3398647,3693520⟩,
  ⟨3398603,3693481⟩,
  ⟨3398560,3693443⟩
]

theorem screenA268900Block13088_13120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13088 screenA268900Boundary13120 screenA268900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13088 screenA268900Rows13088_13120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13120_13152 : List CellEndpoint := [
  ⟨3398517,3693404⟩,
  ⟨3398474,3693365⟩,
  ⟨3398430,3693326⟩,
  ⟨3398387,3693288⟩,
  ⟨3398344,3693249⟩,
  ⟨3398301,3693210⟩,
  ⟨3398257,3693171⟩,
  ⟨3398214,3693133⟩,
  ⟨3398171,3693094⟩,
  ⟨3398128,3693055⟩,
  ⟨3398085,3693017⟩,
  ⟨3398041,3692978⟩,
  ⟨3397998,3692939⟩,
  ⟨3397955,3692900⟩,
  ⟨3397912,3692862⟩,
  ⟨3397869,3692823⟩,
  ⟨3397825,3692784⟩,
  ⟨3397782,3692746⟩,
  ⟨3397739,3692707⟩,
  ⟨3397696,3692668⟩,
  ⟨3397653,3692629⟩,
  ⟨3397609,3692591⟩,
  ⟨3397566,3692552⟩,
  ⟨3397523,3692513⟩,
  ⟨3397480,3692475⟩,
  ⟨3397437,3692436⟩,
  ⟨3397394,3692397⟩,
  ⟨3397350,3692359⟩,
  ⟨3397307,3692320⟩,
  ⟨3397264,3692281⟩,
  ⟨3397221,3692243⟩,
  ⟨3397178,3692204⟩
]

theorem screenA268900Block13120_13152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13120 screenA268900Boundary13152 screenA268900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13120 screenA268900Rows13120_13152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13152_13184 : List CellEndpoint := [
  ⟨3397135,3692165⟩,
  ⟨3397091,3692127⟩,
  ⟨3397048,3692088⟩,
  ⟨3397005,3692049⟩,
  ⟨3396962,3692011⟩,
  ⟨3396919,3691972⟩,
  ⟨3396876,3691933⟩,
  ⟨3396832,3691895⟩,
  ⟨3396789,3691856⟩,
  ⟨3396746,3691817⟩,
  ⟨3396703,3691779⟩,
  ⟨3396660,3691740⟩,
  ⟨3396617,3691701⟩,
  ⟨3396574,3691663⟩,
  ⟨3396531,3691624⟩,
  ⟨3396487,3691586⟩,
  ⟨3396444,3691547⟩,
  ⟨3396401,3691508⟩,
  ⟨3396358,3691470⟩,
  ⟨3396315,3691431⟩,
  ⟨3396272,3691392⟩,
  ⟨3396229,3691354⟩,
  ⟨3396186,3691315⟩,
  ⟨3396143,3691277⟩,
  ⟨3396099,3691238⟩,
  ⟨3396056,3691199⟩,
  ⟨3396013,3691161⟩,
  ⟨3395970,3691122⟩,
  ⟨3395927,3691084⟩,
  ⟨3395884,3691045⟩,
  ⟨3395841,3691006⟩,
  ⟨3395798,3690968⟩
]

theorem screenA268900Block13152_13184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13152 screenA268900Boundary13184 screenA268900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13152 screenA268900Rows13152_13184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13184_13216 : List CellEndpoint := [
  ⟨3395755,3690929⟩,
  ⟨3395712,3690891⟩,
  ⟨3395669,3690852⟩,
  ⟨3395626,3690814⟩,
  ⟨3395583,3690775⟩,
  ⟨3395539,3690736⟩,
  ⟨3395496,3690698⟩,
  ⟨3395453,3690659⟩,
  ⟨3395410,3690621⟩,
  ⟨3395367,3690582⟩,
  ⟨3395324,3690544⟩,
  ⟨3395281,3690505⟩,
  ⟨3395238,3690467⟩,
  ⟨3395195,3690428⟩,
  ⟨3395152,3690389⟩,
  ⟨3395109,3690351⟩,
  ⟨3395066,3690312⟩,
  ⟨3395023,3690274⟩,
  ⟨3394980,3690235⟩,
  ⟨3394937,3690197⟩,
  ⟨3394894,3690158⟩,
  ⟨3394851,3690120⟩,
  ⟨3394808,3690081⟩,
  ⟨3394765,3690043⟩,
  ⟨3394722,3690004⟩,
  ⟨3394679,3689966⟩,
  ⟨3394636,3689927⟩,
  ⟨3394593,3689889⟩,
  ⟨3394550,3689850⟩,
  ⟨3394507,3689812⟩,
  ⟨3394464,3689773⟩,
  ⟨3394421,3689735⟩
]

theorem screenA268900Block13184_13216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13184 screenA268900Boundary13216 screenA268900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13184 screenA268900Rows13184_13216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13216_13248 : List CellEndpoint := [
  ⟨3394378,3689696⟩,
  ⟨3394335,3689658⟩,
  ⟨3394292,3689619⟩,
  ⟨3394249,3689581⟩,
  ⟨3394206,3689542⟩,
  ⟨3394163,3689504⟩,
  ⟨3394120,3689465⟩,
  ⟨3394077,3689427⟩,
  ⟨3394034,3689388⟩,
  ⟨3393991,3689350⟩,
  ⟨3393948,3689311⟩,
  ⟨3393905,3689273⟩,
  ⟨3393862,3689234⟩,
  ⟨3393819,3689196⟩,
  ⟨3393776,3689157⟩,
  ⟨3393733,3689119⟩,
  ⟨3393690,3689080⟩,
  ⟨3393647,3689042⟩,
  ⟨3393604,3689003⟩,
  ⟨3393561,3688965⟩,
  ⟨3393518,3688927⟩,
  ⟨3393475,3688888⟩,
  ⟨3393432,3688850⟩,
  ⟨3393389,3688811⟩,
  ⟨3393346,3688773⟩,
  ⟨3393303,3688734⟩,
  ⟨3393260,3688696⟩,
  ⟨3393218,3688657⟩,
  ⟨3393175,3688619⟩,
  ⟨3393132,3688581⟩,
  ⟨3393089,3688542⟩,
  ⟨3393046,3688504⟩
]

theorem screenA268900Block13216_13248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13216 screenA268900Boundary13248 screenA268900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13216 screenA268900Rows13216_13248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13248_13280 : List CellEndpoint := [
  ⟨3393003,3688465⟩,
  ⟨3392960,3688427⟩,
  ⟨3392917,3688388⟩,
  ⟨3392874,3688350⟩,
  ⟨3392831,3688312⟩,
  ⟨3392788,3688273⟩,
  ⟨3392745,3688235⟩,
  ⟨3392703,3688196⟩,
  ⟨3392660,3688158⟩,
  ⟨3392617,3688120⟩,
  ⟨3392574,3688081⟩,
  ⟨3392531,3688043⟩,
  ⟨3392488,3688004⟩,
  ⟨3392445,3687966⟩,
  ⟨3392402,3687928⟩,
  ⟨3392359,3687889⟩,
  ⟨3392317,3687851⟩,
  ⟨3392274,3687813⟩,
  ⟨3392231,3687774⟩,
  ⟨3392188,3687736⟩,
  ⟨3392145,3687697⟩,
  ⟨3392102,3687659⟩,
  ⟨3392059,3687621⟩,
  ⟨3392017,3687582⟩,
  ⟨3391974,3687544⟩,
  ⟨3391931,3687506⟩,
  ⟨3391888,3687467⟩,
  ⟨3391845,3687429⟩,
  ⟨3391802,3687391⟩,
  ⟨3391759,3687352⟩,
  ⟨3391717,3687314⟩,
  ⟨3391674,3687276⟩
]

theorem screenA268900Block13248_13280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13248 screenA268900Boundary13280 screenA268900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13248 screenA268900Rows13248_13280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13280_13312 : List CellEndpoint := [
  ⟨3391631,3687237⟩,
  ⟨3391588,3687199⟩,
  ⟨3391545,3687161⟩,
  ⟨3391502,3687122⟩,
  ⟨3391460,3687084⟩,
  ⟨3391417,3687046⟩,
  ⟨3391374,3687007⟩,
  ⟨3391331,3686969⟩,
  ⟨3391288,3686931⟩,
  ⟨3391245,3686892⟩,
  ⟨3391203,3686854⟩,
  ⟨3391160,3686816⟩,
  ⟨3391117,3686777⟩,
  ⟨3391074,3686739⟩,
  ⟨3391031,3686701⟩,
  ⟨3390989,3686662⟩,
  ⟨3390946,3686624⟩,
  ⟨3390903,3686586⟩,
  ⟨3390860,3686548⟩,
  ⟨3390817,3686509⟩,
  ⟨3390775,3686471⟩,
  ⟨3390732,3686433⟩,
  ⟨3390689,3686394⟩,
  ⟨3390646,3686356⟩,
  ⟨3390603,3686318⟩,
  ⟨3390561,3686280⟩,
  ⟨3390518,3686241⟩,
  ⟨3390475,3686203⟩,
  ⟨3390432,3686165⟩,
  ⟨3390390,3686127⟩,
  ⟨3390347,3686088⟩,
  ⟨3390304,3686050⟩
]

theorem screenA268900Block13280_13312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13280 screenA268900Boundary13312 screenA268900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13280 screenA268900Rows13280_13312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13056_13120 : List CellEndpoint := screenA268900Rows13056_13088++screenA268900Rows13088_13120
theorem screenA268900Block13056_13120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13056 screenA268900Boundary13120 screenA268900Rows13056_13120 :=
  screenA268900Block13056_13088.append screenA268900Block13088_13120

def screenA268900Rows13120_13184 : List CellEndpoint := screenA268900Rows13120_13152++screenA268900Rows13152_13184
theorem screenA268900Block13120_13184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13120 screenA268900Boundary13184 screenA268900Rows13120_13184 :=
  screenA268900Block13120_13152.append screenA268900Block13152_13184

def screenA268900Rows13056_13184 : List CellEndpoint := screenA268900Rows13056_13120++screenA268900Rows13120_13184
theorem screenA268900Block13056_13184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13056 screenA268900Boundary13184 screenA268900Rows13056_13184 :=
  screenA268900Block13056_13120.append screenA268900Block13120_13184

def screenA268900Rows13184_13248 : List CellEndpoint := screenA268900Rows13184_13216++screenA268900Rows13216_13248
theorem screenA268900Block13184_13248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13184 screenA268900Boundary13248 screenA268900Rows13184_13248 :=
  screenA268900Block13184_13216.append screenA268900Block13216_13248

def screenA268900Rows13248_13312 : List CellEndpoint := screenA268900Rows13248_13280++screenA268900Rows13280_13312
theorem screenA268900Block13248_13312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13248 screenA268900Boundary13312 screenA268900Rows13248_13312 :=
  screenA268900Block13248_13280.append screenA268900Block13280_13312

def screenA268900Rows13184_13312 : List CellEndpoint := screenA268900Rows13184_13248++screenA268900Rows13248_13312
theorem screenA268900Block13184_13312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13184 screenA268900Boundary13312 screenA268900Rows13184_13312 :=
  screenA268900Block13184_13248.append screenA268900Block13248_13312

def screenA268900Rows13056_13312 : List CellEndpoint := screenA268900Rows13056_13184++screenA268900Rows13184_13312
theorem screenA268900Block13056_13312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13056 screenA268900Boundary13312 screenA268900Rows13056_13312 :=
  screenA268900Block13056_13184.append screenA268900Block13184_13312

end V8.RealModel.ScreenGrid
