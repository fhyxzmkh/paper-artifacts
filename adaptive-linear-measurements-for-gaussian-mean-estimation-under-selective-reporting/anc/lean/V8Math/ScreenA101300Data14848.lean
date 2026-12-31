import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows14848_14880 : List CellEndpoint := [
  ⟨3022784,3355048⟩,
  ⟨3022740,3355011⟩,
  ⟨3022696,3354974⟩,
  ⟨3022653,3354936⟩,
  ⟨3022609,3354899⟩,
  ⟨3022566,3354862⟩,
  ⟨3022522,3354825⟩,
  ⟨3022478,3354787⟩,
  ⟨3022435,3354750⟩,
  ⟨3022391,3354713⟩,
  ⟨3022348,3354676⟩,
  ⟨3022304,3354638⟩,
  ⟨3022261,3354601⟩,
  ⟨3022217,3354564⟩,
  ⟨3022174,3354527⟩,
  ⟨3022130,3354489⟩,
  ⟨3022086,3354452⟩,
  ⟨3022043,3354415⟩,
  ⟨3021999,3354378⟩,
  ⟨3021956,3354341⟩,
  ⟨3021912,3354303⟩,
  ⟨3021869,3354266⟩,
  ⟨3021825,3354229⟩,
  ⟨3021782,3354192⟩,
  ⟨3021738,3354154⟩,
  ⟨3021695,3354117⟩,
  ⟨3021651,3354080⟩,
  ⟨3021608,3354043⟩,
  ⟨3021564,3354006⟩,
  ⟨3021521,3353968⟩,
  ⟨3021477,3353931⟩,
  ⟨3021434,3353894⟩
]

theorem screenA101300Block14848_14880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14848 screenA101300Boundary14880 screenA101300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14848 screenA101300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14880_14912 : List CellEndpoint := [
  ⟨3021390,3353857⟩,
  ⟨3021346,3353820⟩,
  ⟨3021303,3353783⟩,
  ⟨3021259,3353745⟩,
  ⟨3021216,3353708⟩,
  ⟨3021172,3353671⟩,
  ⟨3021129,3353634⟩,
  ⟨3021085,3353597⟩,
  ⟨3021042,3353559⟩,
  ⟨3020998,3353522⟩,
  ⟨3020955,3353485⟩,
  ⟨3020911,3353448⟩,
  ⟨3020868,3353411⟩,
  ⟨3020824,3353374⟩,
  ⟨3020781,3353336⟩,
  ⟨3020738,3353299⟩,
  ⟨3020694,3353262⟩,
  ⟨3020651,3353225⟩,
  ⟨3020607,3353188⟩,
  ⟨3020564,3353151⟩,
  ⟨3020520,3353113⟩,
  ⟨3020477,3353076⟩,
  ⟨3020433,3353039⟩,
  ⟨3020390,3353002⟩,
  ⟨3020346,3352965⟩,
  ⟨3020303,3352928⟩,
  ⟨3020259,3352891⟩,
  ⟨3020216,3352853⟩,
  ⟨3020172,3352816⟩,
  ⟨3020129,3352779⟩,
  ⟨3020085,3352742⟩,
  ⟨3020042,3352705⟩
]

theorem screenA101300Block14880_14912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14880 screenA101300Boundary14912 screenA101300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14880 screenA101300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14912_14944 : List CellEndpoint := [
  ⟨3019999,3352668⟩,
  ⟨3019955,3352631⟩,
  ⟨3019912,3352594⟩,
  ⟨3019868,3352556⟩,
  ⟨3019825,3352519⟩,
  ⟨3019781,3352482⟩,
  ⟨3019738,3352445⟩,
  ⟨3019694,3352408⟩,
  ⟨3019651,3352371⟩,
  ⟨3019608,3352334⟩,
  ⟨3019564,3352297⟩,
  ⟨3019521,3352260⟩,
  ⟨3019477,3352222⟩,
  ⟨3019434,3352185⟩,
  ⟨3019391,3352148⟩,
  ⟨3019347,3352111⟩,
  ⟨3019304,3352074⟩,
  ⟨3019260,3352037⟩,
  ⟨3019217,3352000⟩,
  ⟨3019173,3351963⟩,
  ⟨3019130,3351926⟩,
  ⟨3019087,3351889⟩,
  ⟨3019043,3351852⟩,
  ⟨3019000,3351815⟩,
  ⟨3018956,3351777⟩,
  ⟨3018913,3351740⟩,
  ⟨3018870,3351703⟩,
  ⟨3018826,3351666⟩,
  ⟨3018783,3351629⟩,
  ⟨3018739,3351592⟩,
  ⟨3018696,3351555⟩,
  ⟨3018653,3351518⟩
]

theorem screenA101300Block14912_14944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14912 screenA101300Boundary14944 screenA101300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14912 screenA101300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14944_14976 : List CellEndpoint := [
  ⟨3018609,3351481⟩,
  ⟨3018566,3351444⟩,
  ⟨3018523,3351407⟩,
  ⟨3018479,3351370⟩,
  ⟨3018436,3351333⟩,
  ⟨3018392,3351296⟩,
  ⟨3018349,3351259⟩,
  ⟨3018306,3351222⟩,
  ⟨3018262,3351185⟩,
  ⟨3018219,3351147⟩,
  ⟨3018176,3351110⟩,
  ⟨3018132,3351073⟩,
  ⟨3018089,3351036⟩,
  ⟨3018045,3350999⟩,
  ⟨3018002,3350962⟩,
  ⟨3017959,3350925⟩,
  ⟨3017915,3350888⟩,
  ⟨3017872,3350851⟩,
  ⟨3017829,3350814⟩,
  ⟨3017785,3350777⟩,
  ⟨3017742,3350740⟩,
  ⟨3017699,3350703⟩,
  ⟨3017655,3350666⟩,
  ⟨3017612,3350629⟩,
  ⟨3017569,3350592⟩,
  ⟨3017525,3350555⟩,
  ⟨3017482,3350518⟩,
  ⟨3017439,3350481⟩,
  ⟨3017395,3350444⟩,
  ⟨3017352,3350407⟩,
  ⟨3017309,3350370⟩,
  ⟨3017265,3350333⟩
]

theorem screenA101300Block14944_14976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14944 screenA101300Boundary14976 screenA101300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14944 screenA101300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14976_15008 : List CellEndpoint := [
  ⟨3017222,3350296⟩,
  ⟨3017179,3350259⟩,
  ⟨3017135,3350222⟩,
  ⟨3017092,3350185⟩,
  ⟨3017049,3350148⟩,
  ⟨3017005,3350111⟩,
  ⟨3016962,3350074⟩,
  ⟨3016919,3350037⟩,
  ⟨3016875,3350000⟩,
  ⟨3016832,3349963⟩,
  ⟨3016789,3349926⟩,
  ⟨3016746,3349889⟩,
  ⟨3016702,3349852⟩,
  ⟨3016659,3349816⟩,
  ⟨3016616,3349779⟩,
  ⟨3016572,3349742⟩,
  ⟨3016529,3349705⟩,
  ⟨3016486,3349668⟩,
  ⟨3016443,3349631⟩,
  ⟨3016399,3349594⟩,
  ⟨3016356,3349557⟩,
  ⟨3016313,3349520⟩,
  ⟨3016269,3349483⟩,
  ⟨3016226,3349446⟩,
  ⟨3016183,3349409⟩,
  ⟨3016140,3349372⟩,
  ⟨3016096,3349335⟩,
  ⟨3016053,3349298⟩,
  ⟨3016010,3349261⟩,
  ⟨3015967,3349224⟩,
  ⟨3015923,3349187⟩,
  ⟨3015880,3349151⟩
]

theorem screenA101300Block14976_15008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14976 screenA101300Boundary15008 screenA101300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14976 screenA101300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15008_15040 : List CellEndpoint := [
  ⟨3015837,3349114⟩,
  ⟨3015794,3349077⟩,
  ⟨3015750,3349040⟩,
  ⟨3015707,3349003⟩,
  ⟨3015664,3348966⟩,
  ⟨3015620,3348929⟩,
  ⟨3015577,3348892⟩,
  ⟨3015534,3348855⟩,
  ⟨3015491,3348818⟩,
  ⟨3015448,3348781⟩,
  ⟨3015404,3348745⟩,
  ⟨3015361,3348708⟩,
  ⟨3015318,3348671⟩,
  ⟨3015275,3348634⟩,
  ⟨3015231,3348597⟩,
  ⟨3015188,3348560⟩,
  ⟨3015145,3348523⟩,
  ⟨3015102,3348486⟩,
  ⟨3015058,3348449⟩,
  ⟨3015015,3348413⟩,
  ⟨3014972,3348376⟩,
  ⟨3014929,3348339⟩,
  ⟨3014886,3348302⟩,
  ⟨3014842,3348265⟩,
  ⟨3014799,3348228⟩,
  ⟨3014756,3348191⟩,
  ⟨3014713,3348154⟩,
  ⟨3014670,3348118⟩,
  ⟨3014626,3348081⟩,
  ⟨3014583,3348044⟩,
  ⟨3014540,3348007⟩,
  ⟨3014497,3347970⟩
]

theorem screenA101300Block15008_15040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15008 screenA101300Boundary15040 screenA101300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15008 screenA101300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15040_15072 : List CellEndpoint := [
  ⟨3014454,3347933⟩,
  ⟨3014410,3347896⟩,
  ⟨3014367,3347860⟩,
  ⟨3014324,3347823⟩,
  ⟨3014281,3347786⟩,
  ⟨3014238,3347749⟩,
  ⟨3014194,3347712⟩,
  ⟨3014151,3347675⟩,
  ⟨3014108,3347638⟩,
  ⟨3014065,3347602⟩,
  ⟨3014022,3347565⟩,
  ⟨3013979,3347528⟩,
  ⟨3013935,3347491⟩,
  ⟨3013892,3347454⟩,
  ⟨3013849,3347417⟩,
  ⟨3013806,3347381⟩,
  ⟨3013763,3347344⟩,
  ⟨3013720,3347307⟩,
  ⟨3013676,3347270⟩,
  ⟨3013633,3347233⟩,
  ⟨3013590,3347197⟩,
  ⟨3013547,3347160⟩,
  ⟨3013504,3347123⟩,
  ⟨3013461,3347086⟩,
  ⟨3013417,3347049⟩,
  ⟨3013374,3347013⟩,
  ⟨3013331,3346976⟩,
  ⟨3013288,3346939⟩,
  ⟨3013245,3346902⟩,
  ⟨3013202,3346865⟩,
  ⟨3013159,3346829⟩,
  ⟨3013115,3346792⟩
]

theorem screenA101300Block15040_15072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15040 screenA101300Boundary15072 screenA101300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15040 screenA101300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15072_15104 : List CellEndpoint := [
  ⟨3013072,3346755⟩,
  ⟨3013029,3346718⟩,
  ⟨3012986,3346681⟩,
  ⟨3012943,3346645⟩,
  ⟨3012900,3346608⟩,
  ⟨3012857,3346571⟩,
  ⟨3012814,3346534⟩,
  ⟨3012771,3346498⟩,
  ⟨3012727,3346461⟩,
  ⟨3012684,3346424⟩,
  ⟨3012641,3346387⟩,
  ⟨3012598,3346350⟩,
  ⟨3012555,3346314⟩,
  ⟨3012512,3346277⟩,
  ⟨3012469,3346240⟩,
  ⟨3012426,3346203⟩,
  ⟨3012383,3346167⟩,
  ⟨3012340,3346130⟩,
  ⟨3012296,3346093⟩,
  ⟨3012253,3346056⟩,
  ⟨3012210,3346020⟩,
  ⟨3012167,3345983⟩,
  ⟨3012124,3345946⟩,
  ⟨3012081,3345909⟩,
  ⟨3012038,3345873⟩,
  ⟨3011995,3345836⟩,
  ⟨3011952,3345799⟩,
  ⟨3011909,3345762⟩,
  ⟨3011866,3345726⟩,
  ⟨3011823,3345689⟩,
  ⟨3011780,3345652⟩,
  ⟨3011736,3345616⟩
]

theorem screenA101300Block15072_15104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15072 screenA101300Boundary15104 screenA101300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15072 screenA101300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15104_15136 : List CellEndpoint := [
  ⟨3011693,3345579⟩,
  ⟨3011650,3345542⟩,
  ⟨3011607,3345505⟩,
  ⟨3011564,3345469⟩,
  ⟨3011521,3345432⟩,
  ⟨3011478,3345395⟩,
  ⟨3011435,3345359⟩,
  ⟨3011392,3345322⟩,
  ⟨3011349,3345285⟩,
  ⟨3011306,3345248⟩,
  ⟨3011263,3345212⟩,
  ⟨3011220,3345175⟩,
  ⟨3011177,3345138⟩,
  ⟨3011134,3345102⟩,
  ⟨3011091,3345065⟩,
  ⟨3011048,3345028⟩,
  ⟨3011005,3344992⟩,
  ⟨3010962,3344955⟩,
  ⟨3010919,3344918⟩,
  ⟨3010876,3344882⟩,
  ⟨3010832,3344845⟩,
  ⟨3010789,3344808⟩,
  ⟨3010746,3344772⟩,
  ⟨3010703,3344735⟩,
  ⟨3010660,3344698⟩,
  ⟨3010617,3344661⟩,
  ⟨3010574,3344625⟩,
  ⟨3010531,3344588⟩,
  ⟨3010488,3344552⟩,
  ⟨3010445,3344515⟩,
  ⟨3010402,3344478⟩,
  ⟨3010359,3344442⟩
]

theorem screenA101300Block15104_15136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15104 screenA101300Boundary15136 screenA101300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15104 screenA101300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15136_15168 : List CellEndpoint := [
  ⟨3010316,3344405⟩,
  ⟨3010273,3344368⟩,
  ⟨3010230,3344332⟩,
  ⟨3010187,3344295⟩,
  ⟨3010144,3344258⟩,
  ⟨3010101,3344222⟩,
  ⟨3010058,3344185⟩,
  ⟨3010015,3344148⟩,
  ⟨3009972,3344112⟩,
  ⟨3009929,3344075⟩,
  ⟨3009886,3344038⟩,
  ⟨3009843,3344002⟩,
  ⟨3009800,3343965⟩,
  ⟨3009757,3343929⟩,
  ⟨3009714,3343892⟩,
  ⟨3009671,3343855⟩,
  ⟨3009628,3343819⟩,
  ⟨3009585,3343782⟩,
  ⟨3009542,3343745⟩,
  ⟨3009499,3343709⟩,
  ⟨3009457,3343672⟩,
  ⟨3009414,3343636⟩,
  ⟨3009371,3343599⟩,
  ⟨3009328,3343562⟩,
  ⟨3009285,3343526⟩,
  ⟨3009242,3343489⟩,
  ⟨3009199,3343453⟩,
  ⟨3009156,3343416⟩,
  ⟨3009113,3343379⟩,
  ⟨3009070,3343343⟩,
  ⟨3009027,3343306⟩,
  ⟨3008984,3343270⟩
]

theorem screenA101300Block15136_15168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15136 screenA101300Boundary15168 screenA101300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15136 screenA101300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15168_15200 : List CellEndpoint := [
  ⟨3008941,3343233⟩,
  ⟨3008898,3343196⟩,
  ⟨3008855,3343160⟩,
  ⟨3008812,3343123⟩,
  ⟨3008769,3343087⟩,
  ⟨3008726,3343050⟩,
  ⟨3008683,3343014⟩,
  ⟨3008641,3342977⟩,
  ⟨3008598,3342940⟩,
  ⟨3008555,3342904⟩,
  ⟨3008512,3342867⟩,
  ⟨3008469,3342831⟩,
  ⟨3008426,3342794⟩,
  ⟨3008383,3342758⟩,
  ⟨3008340,3342721⟩,
  ⟨3008297,3342684⟩,
  ⟨3008254,3342648⟩,
  ⟨3008211,3342611⟩,
  ⟨3008168,3342575⟩,
  ⟨3008126,3342538⟩,
  ⟨3008083,3342502⟩,
  ⟨3008040,3342465⟩,
  ⟨3007997,3342429⟩,
  ⟨3007954,3342392⟩,
  ⟨3007911,3342355⟩,
  ⟨3007868,3342319⟩,
  ⟨3007825,3342282⟩,
  ⟨3007782,3342246⟩,
  ⟨3007740,3342209⟩,
  ⟨3007697,3342173⟩,
  ⟨3007654,3342136⟩,
  ⟨3007611,3342100⟩
]

theorem screenA101300Block15168_15200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15168 screenA101300Boundary15200 screenA101300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15168 screenA101300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15200_15232 : List CellEndpoint := [
  ⟨3007568,3342063⟩,
  ⟨3007525,3342027⟩,
  ⟨3007482,3341990⟩,
  ⟨3007439,3341954⟩,
  ⟨3007396,3341917⟩,
  ⟨3007354,3341881⟩,
  ⟨3007311,3341844⟩,
  ⟨3007268,3341808⟩,
  ⟨3007225,3341771⟩,
  ⟨3007182,3341735⟩,
  ⟨3007139,3341698⟩,
  ⟨3007096,3341662⟩,
  ⟨3007054,3341625⟩,
  ⟨3007011,3341589⟩,
  ⟨3006968,3341552⟩,
  ⟨3006925,3341516⟩,
  ⟨3006882,3341479⟩,
  ⟨3006839,3341443⟩,
  ⟨3006797,3341406⟩,
  ⟨3006754,3341370⟩,
  ⟨3006711,3341333⟩,
  ⟨3006668,3341297⟩,
  ⟨3006625,3341260⟩,
  ⟨3006582,3341224⟩,
  ⟨3006540,3341187⟩,
  ⟨3006497,3341151⟩,
  ⟨3006454,3341114⟩,
  ⟨3006411,3341078⟩,
  ⟨3006368,3341041⟩,
  ⟨3006325,3341005⟩,
  ⟨3006283,3340969⟩,
  ⟨3006240,3340932⟩
]

theorem screenA101300Block15200_15232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15200 screenA101300Boundary15232 screenA101300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15200 screenA101300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15232_15264 : List CellEndpoint := [
  ⟨3006197,3340896⟩,
  ⟨3006154,3340859⟩,
  ⟨3006111,3340823⟩,
  ⟨3006069,3340786⟩,
  ⟨3006026,3340750⟩,
  ⟨3005983,3340713⟩,
  ⟨3005940,3340677⟩,
  ⟨3005897,3340640⟩,
  ⟨3005855,3340604⟩,
  ⟨3005812,3340568⟩,
  ⟨3005769,3340531⟩,
  ⟨3005726,3340495⟩,
  ⟨3005683,3340458⟩,
  ⟨3005641,3340422⟩,
  ⟨3005598,3340385⟩,
  ⟨3005555,3340349⟩,
  ⟨3005512,3340313⟩,
  ⟨3005469,3340276⟩,
  ⟨3005427,3340240⟩,
  ⟨3005384,3340203⟩,
  ⟨3005341,3340167⟩,
  ⟨3005298,3340130⟩,
  ⟨3005256,3340094⟩,
  ⟨3005213,3340058⟩,
  ⟨3005170,3340021⟩,
  ⟨3005127,3339985⟩,
  ⟨3005085,3339948⟩,
  ⟨3005042,3339912⟩,
  ⟨3004999,3339876⟩,
  ⟨3004956,3339839⟩,
  ⟨3004913,3339803⟩,
  ⟨3004871,3339766⟩
]

theorem screenA101300Block15232_15264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15232 screenA101300Boundary15264 screenA101300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15232 screenA101300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15264_15296 : List CellEndpoint := [
  ⟨3004828,3339730⟩,
  ⟨3004785,3339694⟩,
  ⟨3004742,3339657⟩,
  ⟨3004700,3339621⟩,
  ⟨3004657,3339585⟩,
  ⟨3004614,3339548⟩,
  ⟨3004571,3339512⟩,
  ⟨3004529,3339475⟩,
  ⟨3004486,3339439⟩,
  ⟨3004443,3339403⟩,
  ⟨3004400,3339366⟩,
  ⟨3004358,3339330⟩,
  ⟨3004315,3339294⟩,
  ⟨3004272,3339257⟩,
  ⟨3004230,3339221⟩,
  ⟨3004187,3339184⟩,
  ⟨3004144,3339148⟩,
  ⟨3004101,3339112⟩,
  ⟨3004059,3339075⟩,
  ⟨3004016,3339039⟩,
  ⟨3003973,3339003⟩,
  ⟨3003930,3338966⟩,
  ⟨3003888,3338930⟩,
  ⟨3003845,3338894⟩,
  ⟨3003802,3338857⟩,
  ⟨3003760,3338821⟩,
  ⟨3003717,3338785⟩,
  ⟨3003674,3338748⟩,
  ⟨3003632,3338712⟩,
  ⟨3003589,3338676⟩,
  ⟨3003546,3338639⟩,
  ⟨3003503,3338603⟩
]

theorem screenA101300Block15264_15296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15264 screenA101300Boundary15296 screenA101300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15264 screenA101300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15296_15328 : List CellEndpoint := [
  ⟨3003461,3338567⟩,
  ⟨3003418,3338530⟩,
  ⟨3003375,3338494⟩,
  ⟨3003333,3338458⟩,
  ⟨3003290,3338421⟩,
  ⟨3003247,3338385⟩,
  ⟨3003205,3338349⟩,
  ⟨3003162,3338312⟩,
  ⟨3003119,3338276⟩,
  ⟨3003077,3338240⟩,
  ⟨3003034,3338203⟩,
  ⟨3002991,3338167⟩,
  ⟨3002949,3338131⟩,
  ⟨3002906,3338095⟩,
  ⟨3002863,3338058⟩,
  ⟨3002821,3338022⟩,
  ⟨3002778,3337986⟩,
  ⟨3002735,3337949⟩,
  ⟨3002693,3337913⟩,
  ⟨3002650,3337877⟩,
  ⟨3002607,3337840⟩,
  ⟨3002565,3337804⟩,
  ⟨3002522,3337768⟩,
  ⟨3002479,3337732⟩,
  ⟨3002437,3337695⟩,
  ⟨3002394,3337659⟩,
  ⟨3002351,3337623⟩,
  ⟨3002309,3337587⟩,
  ⟨3002266,3337550⟩,
  ⟨3002223,3337514⟩,
  ⟨3002181,3337478⟩,
  ⟨3002138,3337441⟩
]

theorem screenA101300Block15296_15328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15296 screenA101300Boundary15328 screenA101300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15296 screenA101300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15328_15360 : List CellEndpoint := [
  ⟨3002096,3337405⟩,
  ⟨3002053,3337369⟩,
  ⟨3002010,3337333⟩,
  ⟨3001968,3337296⟩,
  ⟨3001925,3337260⟩,
  ⟨3001882,3337224⟩,
  ⟨3001840,3337188⟩,
  ⟨3001797,3337151⟩,
  ⟨3001755,3337115⟩,
  ⟨3001712,3337079⟩,
  ⟨3001669,3337043⟩,
  ⟨3001627,3337006⟩,
  ⟨3001584,3336970⟩,
  ⟨3001542,3336934⟩,
  ⟨3001499,3336898⟩,
  ⟨3001456,3336862⟩,
  ⟨3001414,3336825⟩,
  ⟨3001371,3336789⟩,
  ⟨3001329,3336753⟩,
  ⟨3001286,3336717⟩,
  ⟨3001243,3336680⟩,
  ⟨3001201,3336644⟩,
  ⟨3001158,3336608⟩,
  ⟨3001116,3336572⟩,
  ⟨3001073,3336536⟩,
  ⟨3001030,3336499⟩,
  ⟨3000988,3336463⟩,
  ⟨3000945,3336427⟩,
  ⟨3000903,3336391⟩,
  ⟨3000860,3336354⟩,
  ⟨3000818,3336318⟩,
  ⟨3000775,3336282⟩
]

theorem screenA101300Block15328_15360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15328 screenA101300Boundary15360 screenA101300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15328 screenA101300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14848_14912 : List CellEndpoint := screenA101300Rows14848_14880++screenA101300Rows14880_14912
theorem screenA101300Block14848_14912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14848 screenA101300Boundary14912 screenA101300Rows14848_14912 :=
  screenA101300Block14848_14880.append screenA101300Block14880_14912

def screenA101300Rows14912_14976 : List CellEndpoint := screenA101300Rows14912_14944++screenA101300Rows14944_14976
theorem screenA101300Block14912_14976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14912 screenA101300Boundary14976 screenA101300Rows14912_14976 :=
  screenA101300Block14912_14944.append screenA101300Block14944_14976

def screenA101300Rows14848_14976 : List CellEndpoint := screenA101300Rows14848_14912++screenA101300Rows14912_14976
theorem screenA101300Block14848_14976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14848 screenA101300Boundary14976 screenA101300Rows14848_14976 :=
  screenA101300Block14848_14912.append screenA101300Block14912_14976

def screenA101300Rows14976_15040 : List CellEndpoint := screenA101300Rows14976_15008++screenA101300Rows15008_15040
theorem screenA101300Block14976_15040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14976 screenA101300Boundary15040 screenA101300Rows14976_15040 :=
  screenA101300Block14976_15008.append screenA101300Block15008_15040

def screenA101300Rows15040_15104 : List CellEndpoint := screenA101300Rows15040_15072++screenA101300Rows15072_15104
theorem screenA101300Block15040_15104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15040 screenA101300Boundary15104 screenA101300Rows15040_15104 :=
  screenA101300Block15040_15072.append screenA101300Block15072_15104

def screenA101300Rows14976_15104 : List CellEndpoint := screenA101300Rows14976_15040++screenA101300Rows15040_15104
theorem screenA101300Block14976_15104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14976 screenA101300Boundary15104 screenA101300Rows14976_15104 :=
  screenA101300Block14976_15040.append screenA101300Block15040_15104

def screenA101300Rows14848_15104 : List CellEndpoint := screenA101300Rows14848_14976++screenA101300Rows14976_15104
theorem screenA101300Block14848_15104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14848 screenA101300Boundary15104 screenA101300Rows14848_15104 :=
  screenA101300Block14848_14976.append screenA101300Block14976_15104

def screenA101300Rows15104_15168 : List CellEndpoint := screenA101300Rows15104_15136++screenA101300Rows15136_15168
theorem screenA101300Block15104_15168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15104 screenA101300Boundary15168 screenA101300Rows15104_15168 :=
  screenA101300Block15104_15136.append screenA101300Block15136_15168

def screenA101300Rows15168_15232 : List CellEndpoint := screenA101300Rows15168_15200++screenA101300Rows15200_15232
theorem screenA101300Block15168_15232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15168 screenA101300Boundary15232 screenA101300Rows15168_15232 :=
  screenA101300Block15168_15200.append screenA101300Block15200_15232

def screenA101300Rows15104_15232 : List CellEndpoint := screenA101300Rows15104_15168++screenA101300Rows15168_15232
theorem screenA101300Block15104_15232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15104 screenA101300Boundary15232 screenA101300Rows15104_15232 :=
  screenA101300Block15104_15168.append screenA101300Block15168_15232

def screenA101300Rows15232_15296 : List CellEndpoint := screenA101300Rows15232_15264++screenA101300Rows15264_15296
theorem screenA101300Block15232_15296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15232 screenA101300Boundary15296 screenA101300Rows15232_15296 :=
  screenA101300Block15232_15264.append screenA101300Block15264_15296

def screenA101300Rows15296_15360 : List CellEndpoint := screenA101300Rows15296_15328++screenA101300Rows15328_15360
theorem screenA101300Block15296_15360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15296 screenA101300Boundary15360 screenA101300Rows15296_15360 :=
  screenA101300Block15296_15328.append screenA101300Block15328_15360

def screenA101300Rows15232_15360 : List CellEndpoint := screenA101300Rows15232_15296++screenA101300Rows15296_15360
theorem screenA101300Block15232_15360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15232 screenA101300Boundary15360 screenA101300Rows15232_15360 :=
  screenA101300Block15232_15296.append screenA101300Block15296_15360

def screenA101300Rows15104_15360 : List CellEndpoint := screenA101300Rows15104_15232++screenA101300Rows15232_15360
theorem screenA101300Block15104_15360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15104 screenA101300Boundary15360 screenA101300Rows15104_15360 :=
  screenA101300Block15104_15232.append screenA101300Block15232_15360

def screenA101300Rows14848_15360 : List CellEndpoint := screenA101300Rows14848_15104++screenA101300Rows15104_15360
theorem screenA101300Block14848_15360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14848 screenA101300Boundary15360 screenA101300Rows14848_15360 :=
  screenA101300Block14848_15104.append screenA101300Block15104_15360

end V8.RealModel.ScreenGrid
