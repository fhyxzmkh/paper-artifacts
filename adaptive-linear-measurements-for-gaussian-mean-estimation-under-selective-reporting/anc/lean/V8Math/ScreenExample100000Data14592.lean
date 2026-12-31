import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows14592_14624 : List CellEndpoint := [
  ⟨3029683,3360953⟩,
  ⟨3029639,3360915⟩,
  ⟨3029594,3360877⟩,
  ⟨3029550,3360839⟩,
  ⟨3029506,3360801⟩,
  ⟨3029462,3360763⟩,
  ⟨3029418,3360725⟩,
  ⟨3029374,3360688⟩,
  ⟨3029329,3360650⟩,
  ⟨3029285,3360612⟩,
  ⟨3029241,3360574⟩,
  ⟨3029197,3360536⟩,
  ⟨3029153,3360498⟩,
  ⟨3029108,3360461⟩,
  ⟨3029064,3360423⟩,
  ⟨3029020,3360385⟩,
  ⟨3028976,3360347⟩,
  ⟨3028932,3360309⟩,
  ⟨3028888,3360271⟩,
  ⟨3028843,3360234⟩,
  ⟨3028799,3360196⟩,
  ⟨3028755,3360158⟩,
  ⟨3028711,3360120⟩,
  ⟨3028667,3360082⟩,
  ⟨3028623,3360045⟩,
  ⟨3028578,3360007⟩,
  ⟨3028534,3359969⟩,
  ⟨3028490,3359931⟩,
  ⟨3028446,3359893⟩,
  ⟨3028402,3359856⟩,
  ⟨3028358,3359818⟩,
  ⟨3028314,3359780⟩
]

theorem screenExample100000Block14592_14624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14592 screenExample100000Boundary14624 screenExample100000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14592 screenExample100000Rows14592_14624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14624_14656 : List CellEndpoint := [
  ⟨3028269,3359742⟩,
  ⟨3028225,3359704⟩,
  ⟨3028181,3359667⟩,
  ⟨3028137,3359629⟩,
  ⟨3028093,3359591⟩,
  ⟨3028049,3359553⟩,
  ⟨3028005,3359516⟩,
  ⟨3027961,3359478⟩,
  ⟨3027916,3359440⟩,
  ⟨3027872,3359402⟩,
  ⟨3027828,3359365⟩,
  ⟨3027784,3359327⟩,
  ⟨3027740,3359289⟩,
  ⟨3027696,3359251⟩,
  ⟨3027652,3359213⟩,
  ⟨3027608,3359176⟩,
  ⟨3027564,3359138⟩,
  ⟨3027520,3359100⟩,
  ⟨3027475,3359062⟩,
  ⟨3027431,3359025⟩,
  ⟨3027387,3358987⟩,
  ⟨3027343,3358949⟩,
  ⟨3027299,3358912⟩,
  ⟨3027255,3358874⟩,
  ⟨3027211,3358836⟩,
  ⟨3027167,3358798⟩,
  ⟨3027123,3358761⟩,
  ⟨3027079,3358723⟩,
  ⟨3027035,3358685⟩,
  ⟨3026991,3358647⟩,
  ⟨3026946,3358610⟩,
  ⟨3026902,3358572⟩
]

theorem screenExample100000Block14624_14656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14624 screenExample100000Boundary14656 screenExample100000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14624 screenExample100000Rows14624_14656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14656_14688 : List CellEndpoint := [
  ⟨3026858,3358534⟩,
  ⟨3026814,3358497⟩,
  ⟨3026770,3358459⟩,
  ⟨3026726,3358421⟩,
  ⟨3026682,3358383⟩,
  ⟨3026638,3358346⟩,
  ⟨3026594,3358308⟩,
  ⟨3026550,3358270⟩,
  ⟨3026506,3358233⟩,
  ⟨3026462,3358195⟩,
  ⟨3026418,3358157⟩,
  ⟨3026374,3358120⟩,
  ⟨3026330,3358082⟩,
  ⟨3026286,3358044⟩,
  ⟨3026242,3358006⟩,
  ⟨3026198,3357969⟩,
  ⟨3026154,3357931⟩,
  ⟨3026110,3357893⟩,
  ⟨3026066,3357856⟩,
  ⟨3026022,3357818⟩,
  ⟨3025978,3357780⟩,
  ⟨3025933,3357743⟩,
  ⟨3025889,3357705⟩,
  ⟨3025845,3357667⟩,
  ⟨3025801,3357630⟩,
  ⟨3025757,3357592⟩,
  ⟨3025713,3357554⟩,
  ⟨3025669,3357517⟩,
  ⟨3025625,3357479⟩,
  ⟨3025581,3357441⟩,
  ⟨3025537,3357404⟩,
  ⟨3025493,3357366⟩
]

theorem screenExample100000Block14656_14688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14656 screenExample100000Boundary14688 screenExample100000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14656 screenExample100000Rows14656_14688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14688_14720 : List CellEndpoint := [
  ⟨3025449,3357328⟩,
  ⟨3025405,3357291⟩,
  ⟨3025361,3357253⟩,
  ⟨3025317,3357216⟩,
  ⟨3025273,3357178⟩,
  ⟨3025229,3357140⟩,
  ⟨3025185,3357103⟩,
  ⟨3025141,3357065⟩,
  ⟨3025097,3357027⟩,
  ⟨3025053,3356990⟩,
  ⟨3025010,3356952⟩,
  ⟨3024966,3356915⟩,
  ⟨3024922,3356877⟩,
  ⟨3024878,3356839⟩,
  ⟨3024834,3356802⟩,
  ⟨3024790,3356764⟩,
  ⟨3024746,3356726⟩,
  ⟨3024702,3356689⟩,
  ⟨3024658,3356651⟩,
  ⟨3024614,3356614⟩,
  ⟨3024570,3356576⟩,
  ⟨3024526,3356538⟩,
  ⟨3024482,3356501⟩,
  ⟨3024438,3356463⟩,
  ⟨3024394,3356426⟩,
  ⟨3024350,3356388⟩,
  ⟨3024306,3356350⟩,
  ⟨3024262,3356313⟩,
  ⟨3024218,3356275⟩,
  ⟨3024174,3356238⟩,
  ⟨3024130,3356200⟩,
  ⟨3024086,3356163⟩
]

theorem screenExample100000Block14688_14720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14688 screenExample100000Boundary14720 screenExample100000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14688 screenExample100000Rows14688_14720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14720_14752 : List CellEndpoint := [
  ⟨3024042,3356125⟩,
  ⟨3023999,3356087⟩,
  ⟨3023955,3356050⟩,
  ⟨3023911,3356012⟩,
  ⟨3023867,3355975⟩,
  ⟨3023823,3355937⟩,
  ⟨3023779,3355900⟩,
  ⟨3023735,3355862⟩,
  ⟨3023691,3355824⟩,
  ⟨3023647,3355787⟩,
  ⟨3023603,3355749⟩,
  ⟨3023559,3355712⟩,
  ⟨3023515,3355674⟩,
  ⟨3023471,3355637⟩,
  ⟨3023428,3355599⟩,
  ⟨3023384,3355562⟩,
  ⟨3023340,3355524⟩,
  ⟨3023296,3355486⟩,
  ⟨3023252,3355449⟩,
  ⟨3023208,3355411⟩,
  ⟨3023164,3355374⟩,
  ⟨3023120,3355336⟩,
  ⟨3023076,3355299⟩,
  ⟨3023033,3355261⟩,
  ⟨3022989,3355224⟩,
  ⟨3022945,3355186⟩,
  ⟨3022901,3355149⟩,
  ⟨3022857,3355111⟩,
  ⟨3022813,3355074⟩,
  ⟨3022769,3355036⟩,
  ⟨3022725,3354999⟩,
  ⟨3022681,3354961⟩
]

theorem screenExample100000Block14720_14752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14720 screenExample100000Boundary14752 screenExample100000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14720 screenExample100000Rows14720_14752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14752_14784 : List CellEndpoint := [
  ⟨3022638,3354924⟩,
  ⟨3022594,3354886⟩,
  ⟨3022550,3354849⟩,
  ⟨3022506,3354811⟩,
  ⟨3022462,3354774⟩,
  ⟨3022418,3354736⟩,
  ⟨3022374,3354699⟩,
  ⟨3022331,3354661⟩,
  ⟨3022287,3354624⟩,
  ⟨3022243,3354586⟩,
  ⟨3022199,3354549⟩,
  ⟨3022155,3354511⟩,
  ⟨3022111,3354474⟩,
  ⟨3022068,3354436⟩,
  ⟨3022024,3354399⟩,
  ⟨3021980,3354361⟩,
  ⟨3021936,3354324⟩,
  ⟨3021892,3354286⟩,
  ⟨3021848,3354249⟩,
  ⟨3021805,3354211⟩,
  ⟨3021761,3354174⟩,
  ⟨3021717,3354137⟩,
  ⟨3021673,3354099⟩,
  ⟨3021629,3354062⟩,
  ⟨3021585,3354024⟩,
  ⟨3021542,3353987⟩,
  ⟨3021498,3353949⟩,
  ⟨3021454,3353912⟩,
  ⟨3021410,3353874⟩,
  ⟨3021366,3353837⟩,
  ⟨3021323,3353799⟩,
  ⟨3021279,3353762⟩
]

theorem screenExample100000Block14752_14784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14752 screenExample100000Boundary14784 screenExample100000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14752 screenExample100000Rows14752_14784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14784_14816 : List CellEndpoint := [
  ⟨3021235,3353725⟩,
  ⟨3021191,3353687⟩,
  ⟨3021147,3353650⟩,
  ⟨3021104,3353612⟩,
  ⟨3021060,3353575⟩,
  ⟨3021016,3353537⟩,
  ⟨3020972,3353500⟩,
  ⟨3020928,3353463⟩,
  ⟨3020885,3353425⟩,
  ⟨3020841,3353388⟩,
  ⟨3020797,3353350⟩,
  ⟨3020753,3353313⟩,
  ⟨3020710,3353276⟩,
  ⟨3020666,3353238⟩,
  ⟨3020622,3353201⟩,
  ⟨3020578,3353163⟩,
  ⟨3020534,3353126⟩,
  ⟨3020491,3353089⟩,
  ⟨3020447,3353051⟩,
  ⟨3020403,3353014⟩,
  ⟨3020359,3352976⟩,
  ⟨3020316,3352939⟩,
  ⟨3020272,3352902⟩,
  ⟨3020228,3352864⟩,
  ⟨3020184,3352827⟩,
  ⟨3020141,3352789⟩,
  ⟨3020097,3352752⟩,
  ⟨3020053,3352715⟩,
  ⟨3020009,3352677⟩,
  ⟨3019966,3352640⟩,
  ⟨3019922,3352603⟩,
  ⟨3019878,3352565⟩
]

theorem screenExample100000Block14784_14816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14784 screenExample100000Boundary14816 screenExample100000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14784 screenExample100000Rows14784_14816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14816_14848 : List CellEndpoint := [
  ⟨3019834,3352528⟩,
  ⟨3019791,3352490⟩,
  ⟨3019747,3352453⟩,
  ⟨3019703,3352416⟩,
  ⟨3019659,3352378⟩,
  ⟨3019616,3352341⟩,
  ⟨3019572,3352304⟩,
  ⟨3019528,3352266⟩,
  ⟨3019485,3352229⟩,
  ⟨3019441,3352192⟩,
  ⟨3019397,3352154⟩,
  ⟨3019353,3352117⟩,
  ⟨3019310,3352080⟩,
  ⟨3019266,3352042⟩,
  ⟨3019222,3352005⟩,
  ⟨3019179,3351968⟩,
  ⟨3019135,3351930⟩,
  ⟨3019091,3351893⟩,
  ⟨3019048,3351856⟩,
  ⟨3019004,3351818⟩,
  ⟨3018960,3351781⟩,
  ⟨3018916,3351744⟩,
  ⟨3018873,3351706⟩,
  ⟨3018829,3351669⟩,
  ⟨3018785,3351632⟩,
  ⟨3018742,3351594⟩,
  ⟨3018698,3351557⟩,
  ⟨3018654,3351520⟩,
  ⟨3018611,3351482⟩,
  ⟨3018567,3351445⟩,
  ⟨3018523,3351408⟩,
  ⟨3018480,3351370⟩
]

theorem screenExample100000Block14816_14848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14816 screenExample100000Boundary14848 screenExample100000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 14816 screenExample100000Rows14816_14848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows14592_14656 : List CellEndpoint := screenExample100000Rows14592_14624++screenExample100000Rows14624_14656
theorem screenExample100000Block14592_14656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14592 screenExample100000Boundary14656 screenExample100000Rows14592_14656 :=
  screenExample100000Block14592_14624.append screenExample100000Block14624_14656

def screenExample100000Rows14656_14720 : List CellEndpoint := screenExample100000Rows14656_14688++screenExample100000Rows14688_14720
theorem screenExample100000Block14656_14720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14656 screenExample100000Boundary14720 screenExample100000Rows14656_14720 :=
  screenExample100000Block14656_14688.append screenExample100000Block14688_14720

def screenExample100000Rows14592_14720 : List CellEndpoint := screenExample100000Rows14592_14656++screenExample100000Rows14656_14720
theorem screenExample100000Block14592_14720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14592 screenExample100000Boundary14720 screenExample100000Rows14592_14720 :=
  screenExample100000Block14592_14656.append screenExample100000Block14656_14720

def screenExample100000Rows14720_14784 : List CellEndpoint := screenExample100000Rows14720_14752++screenExample100000Rows14752_14784
theorem screenExample100000Block14720_14784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14720 screenExample100000Boundary14784 screenExample100000Rows14720_14784 :=
  screenExample100000Block14720_14752.append screenExample100000Block14752_14784

def screenExample100000Rows14784_14848 : List CellEndpoint := screenExample100000Rows14784_14816++screenExample100000Rows14816_14848
theorem screenExample100000Block14784_14848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14784 screenExample100000Boundary14848 screenExample100000Rows14784_14848 :=
  screenExample100000Block14784_14816.append screenExample100000Block14816_14848

def screenExample100000Rows14720_14848 : List CellEndpoint := screenExample100000Rows14720_14784++screenExample100000Rows14784_14848
theorem screenExample100000Block14720_14848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14720 screenExample100000Boundary14848 screenExample100000Rows14720_14848 :=
  screenExample100000Block14720_14784.append screenExample100000Block14784_14848

def screenExample100000Rows14592_14848 : List CellEndpoint := screenExample100000Rows14592_14720++screenExample100000Rows14720_14848
theorem screenExample100000Block14592_14848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary14592 screenExample100000Boundary14848 screenExample100000Rows14592_14848 :=
  screenExample100000Block14592_14720.append screenExample100000Block14720_14848

end V8.RealModel.ScreenGrid
