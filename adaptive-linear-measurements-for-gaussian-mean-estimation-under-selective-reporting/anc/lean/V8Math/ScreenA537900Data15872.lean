import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows15872_15904 : List CellEndpoint := [
  ⟨3490774,3783631⟩,
  ⟨3490739,3783599⟩,
  ⟨3490703,3783568⟩,
  ⟨3490668,3783537⟩,
  ⟨3490633,3783505⟩,
  ⟨3490597,3783474⟩,
  ⟨3490562,3783443⟩,
  ⟨3490526,3783411⟩,
  ⟨3490491,3783380⟩,
  ⟨3490455,3783349⟩,
  ⟨3490420,3783317⟩,
  ⟨3490384,3783286⟩,
  ⟨3490349,3783255⟩,
  ⟨3490313,3783223⟩,
  ⟨3490278,3783192⟩,
  ⟨3490242,3783161⟩,
  ⟨3490207,3783129⟩,
  ⟨3490171,3783098⟩,
  ⟨3490136,3783067⟩,
  ⟨3490101,3783035⟩,
  ⟨3490065,3783004⟩,
  ⟨3490030,3782973⟩,
  ⟨3489994,3782941⟩,
  ⟨3489959,3782910⟩,
  ⟨3489923,3782879⟩,
  ⟨3489888,3782848⟩,
  ⟨3489852,3782816⟩,
  ⟨3489817,3782785⟩,
  ⟨3489782,3782754⟩,
  ⟨3489746,3782722⟩,
  ⟨3489711,3782691⟩,
  ⟨3489675,3782660⟩
]

theorem screenA537900Block15872_15904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15872 screenA537900Boundary15904 screenA537900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15872 screenA537900Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15904_15936 : List CellEndpoint := [
  ⟨3489640,3782628⟩,
  ⟨3489604,3782597⟩,
  ⟨3489569,3782566⟩,
  ⟨3489534,3782535⟩,
  ⟨3489498,3782503⟩,
  ⟨3489463,3782472⟩,
  ⟨3489427,3782441⟩,
  ⟨3489392,3782409⟩,
  ⟨3489356,3782378⟩,
  ⟨3489321,3782347⟩,
  ⟨3489286,3782316⟩,
  ⟨3489250,3782284⟩,
  ⟨3489215,3782253⟩,
  ⟨3489179,3782222⟩,
  ⟨3489144,3782191⟩,
  ⟨3489109,3782159⟩,
  ⟨3489073,3782128⟩,
  ⟨3489038,3782097⟩,
  ⟨3489002,3782065⟩,
  ⟨3488967,3782034⟩,
  ⟨3488932,3782003⟩,
  ⟨3488896,3781972⟩,
  ⟨3488861,3781940⟩,
  ⟨3488825,3781909⟩,
  ⟨3488790,3781878⟩,
  ⟨3488755,3781847⟩,
  ⟨3488719,3781815⟩,
  ⟨3488684,3781784⟩,
  ⟨3488648,3781753⟩,
  ⟨3488613,3781722⟩,
  ⟨3488578,3781690⟩,
  ⟨3488542,3781659⟩
]

theorem screenA537900Block15904_15936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15904 screenA537900Boundary15936 screenA537900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15904 screenA537900Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15936_15968 : List CellEndpoint := [
  ⟨3488507,3781628⟩,
  ⟨3488472,3781597⟩,
  ⟨3488436,3781566⟩,
  ⟨3488401,3781534⟩,
  ⟨3488365,3781503⟩,
  ⟨3488330,3781472⟩,
  ⟨3488295,3781441⟩,
  ⟨3488259,3781409⟩,
  ⟨3488224,3781378⟩,
  ⟨3488189,3781347⟩,
  ⟨3488153,3781316⟩,
  ⟨3488118,3781285⟩,
  ⟨3488083,3781253⟩,
  ⟨3488047,3781222⟩,
  ⟨3488012,3781191⟩,
  ⟨3487976,3781160⟩,
  ⟨3487941,3781128⟩,
  ⟨3487906,3781097⟩,
  ⟨3487870,3781066⟩,
  ⟨3487835,3781035⟩,
  ⟨3487800,3781004⟩,
  ⟨3487764,3780972⟩,
  ⟨3487729,3780941⟩,
  ⟨3487694,3780910⟩,
  ⟨3487658,3780879⟩,
  ⟨3487623,3780848⟩,
  ⟨3487588,3780816⟩,
  ⟨3487552,3780785⟩,
  ⟨3487517,3780754⟩,
  ⟨3487482,3780723⟩,
  ⟨3487446,3780692⟩,
  ⟨3487411,3780661⟩
]

theorem screenA537900Block15936_15968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15936 screenA537900Boundary15968 screenA537900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15936 screenA537900Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15968_16000 : List CellEndpoint := [
  ⟨3487376,3780629⟩,
  ⟨3487340,3780598⟩,
  ⟨3487305,3780567⟩,
  ⟨3487270,3780536⟩,
  ⟨3487234,3780505⟩,
  ⟨3487199,3780473⟩,
  ⟨3487164,3780442⟩,
  ⟨3487128,3780411⟩,
  ⟨3487093,3780380⟩,
  ⟨3487058,3780349⟩,
  ⟨3487023,3780318⟩,
  ⟨3486987,3780286⟩,
  ⟨3486952,3780255⟩,
  ⟨3486917,3780224⟩,
  ⟨3486881,3780193⟩,
  ⟨3486846,3780162⟩,
  ⟨3486811,3780131⟩,
  ⟨3486775,3780100⟩,
  ⟨3486740,3780068⟩,
  ⟨3486705,3780037⟩,
  ⟨3486670,3780006⟩,
  ⟨3486634,3779975⟩,
  ⟨3486599,3779944⟩,
  ⟨3486564,3779913⟩,
  ⟨3486528,3779881⟩,
  ⟨3486493,3779850⟩,
  ⟨3486458,3779819⟩,
  ⟨3486423,3779788⟩,
  ⟨3486387,3779757⟩,
  ⟨3486352,3779726⟩,
  ⟨3486317,3779695⟩,
  ⟨3486281,3779664⟩
]

theorem screenA537900Block15968_16000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15968 screenA537900Boundary16000 screenA537900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15968 screenA537900Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16000_16032 : List CellEndpoint := [
  ⟨3486246,3779632⟩,
  ⟨3486211,3779601⟩,
  ⟨3486176,3779570⟩,
  ⟨3486140,3779539⟩,
  ⟨3486105,3779508⟩,
  ⟨3486070,3779477⟩,
  ⟨3486035,3779446⟩,
  ⟨3485999,3779415⟩,
  ⟨3485964,3779383⟩,
  ⟨3485929,3779352⟩,
  ⟨3485894,3779321⟩,
  ⟨3485858,3779290⟩,
  ⟨3485823,3779259⟩,
  ⟨3485788,3779228⟩,
  ⟨3485753,3779197⟩,
  ⟨3485717,3779166⟩,
  ⟨3485682,3779135⟩,
  ⟨3485647,3779104⟩,
  ⟨3485612,3779072⟩,
  ⟨3485576,3779041⟩,
  ⟨3485541,3779010⟩,
  ⟨3485506,3778979⟩,
  ⟨3485471,3778948⟩,
  ⟨3485435,3778917⟩,
  ⟨3485400,3778886⟩,
  ⟨3485365,3778855⟩,
  ⟨3485330,3778824⟩,
  ⟨3485295,3778793⟩,
  ⟨3485259,3778762⟩,
  ⟨3485224,3778731⟩,
  ⟨3485189,3778699⟩,
  ⟨3485154,3778668⟩
]

theorem screenA537900Block16000_16032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16000 screenA537900Boundary16032 screenA537900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16000 screenA537900Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16032_16064 : List CellEndpoint := [
  ⟨3485118,3778637⟩,
  ⟨3485083,3778606⟩,
  ⟨3485048,3778575⟩,
  ⟨3485013,3778544⟩,
  ⟨3484978,3778513⟩,
  ⟨3484942,3778482⟩,
  ⟨3484907,3778451⟩,
  ⟨3484872,3778420⟩,
  ⟨3484837,3778389⟩,
  ⟨3484802,3778358⟩,
  ⟨3484766,3778327⟩,
  ⟨3484731,3778296⟩,
  ⟨3484696,3778265⟩,
  ⟨3484661,3778234⟩,
  ⟨3484626,3778202⟩,
  ⟨3484590,3778171⟩,
  ⟨3484555,3778140⟩,
  ⟨3484520,3778109⟩,
  ⟨3484485,3778078⟩,
  ⟨3484450,3778047⟩,
  ⟨3484415,3778016⟩,
  ⟨3484379,3777985⟩,
  ⟨3484344,3777954⟩,
  ⟨3484309,3777923⟩,
  ⟨3484274,3777892⟩,
  ⟨3484239,3777861⟩,
  ⟨3484204,3777830⟩,
  ⟨3484168,3777799⟩,
  ⟨3484133,3777768⟩,
  ⟨3484098,3777737⟩,
  ⟨3484063,3777706⟩,
  ⟨3484028,3777675⟩
]

theorem screenA537900Block16032_16064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16032 screenA537900Boundary16064 screenA537900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16032 screenA537900Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16064_16096 : List CellEndpoint := [
  ⟨3483993,3777644⟩,
  ⟨3483957,3777613⟩,
  ⟨3483922,3777582⟩,
  ⟨3483887,3777551⟩,
  ⟨3483852,3777520⟩,
  ⟨3483817,3777489⟩,
  ⟨3483782,3777458⟩,
  ⟨3483746,3777427⟩,
  ⟨3483711,3777396⟩,
  ⟨3483676,3777365⟩,
  ⟨3483641,3777334⟩,
  ⟨3483606,3777303⟩,
  ⟨3483571,3777272⟩,
  ⟨3483536,3777241⟩,
  ⟨3483500,3777210⟩,
  ⟨3483465,3777179⟩,
  ⟨3483430,3777148⟩,
  ⟨3483395,3777117⟩,
  ⟨3483360,3777086⟩,
  ⟨3483325,3777055⟩,
  ⟨3483290,3777024⟩,
  ⟨3483255,3776993⟩,
  ⟨3483219,3776962⟩,
  ⟨3483184,3776931⟩,
  ⟨3483149,3776900⟩,
  ⟨3483114,3776869⟩,
  ⟨3483079,3776838⟩,
  ⟨3483044,3776807⟩,
  ⟨3483009,3776776⟩,
  ⟨3482974,3776745⟩,
  ⟨3482938,3776714⟩,
  ⟨3482903,3776683⟩
]

theorem screenA537900Block16064_16096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16064 screenA537900Boundary16096 screenA537900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16064 screenA537900Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16096_16128 : List CellEndpoint := [
  ⟨3482868,3776652⟩,
  ⟨3482833,3776621⟩,
  ⟨3482798,3776590⟩,
  ⟨3482763,3776559⟩,
  ⟨3482728,3776528⟩,
  ⟨3482693,3776497⟩,
  ⟨3482658,3776467⟩,
  ⟨3482623,3776436⟩,
  ⟨3482587,3776405⟩,
  ⟨3482552,3776374⟩,
  ⟨3482517,3776343⟩,
  ⟨3482482,3776312⟩,
  ⟨3482447,3776281⟩,
  ⟨3482412,3776250⟩,
  ⟨3482377,3776219⟩,
  ⟨3482342,3776188⟩,
  ⟨3482307,3776157⟩,
  ⟨3482272,3776126⟩,
  ⟨3482237,3776095⟩,
  ⟨3482202,3776064⟩,
  ⟨3482166,3776033⟩,
  ⟨3482131,3776002⟩,
  ⟨3482096,3775971⟩,
  ⟨3482061,3775941⟩,
  ⟨3482026,3775910⟩,
  ⟨3481991,3775879⟩,
  ⟨3481956,3775848⟩,
  ⟨3481921,3775817⟩,
  ⟨3481886,3775786⟩,
  ⟨3481851,3775755⟩,
  ⟨3481816,3775724⟩,
  ⟨3481781,3775693⟩
]

theorem screenA537900Block16096_16128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16096 screenA537900Boundary16128 screenA537900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16096 screenA537900Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16128_16160 : List CellEndpoint := [
  ⟨3481746,3775662⟩,
  ⟨3481711,3775631⟩,
  ⟨3481676,3775601⟩,
  ⟨3481641,3775570⟩,
  ⟨3481606,3775539⟩,
  ⟨3481570,3775508⟩,
  ⟨3481535,3775477⟩,
  ⟨3481500,3775446⟩,
  ⟨3481465,3775415⟩,
  ⟨3481430,3775384⟩,
  ⟨3481395,3775353⟩,
  ⟨3481360,3775322⟩,
  ⟨3481325,3775292⟩,
  ⟨3481290,3775261⟩,
  ⟨3481255,3775230⟩,
  ⟨3481220,3775199⟩,
  ⟨3481185,3775168⟩,
  ⟨3481150,3775137⟩,
  ⟨3481115,3775106⟩,
  ⟨3481080,3775075⟩,
  ⟨3481045,3775045⟩,
  ⟨3481010,3775014⟩,
  ⟨3480975,3774983⟩,
  ⟨3480940,3774952⟩,
  ⟨3480905,3774921⟩,
  ⟨3480870,3774890⟩,
  ⟨3480835,3774859⟩,
  ⟨3480800,3774828⟩,
  ⟨3480765,3774798⟩,
  ⟨3480730,3774767⟩,
  ⟨3480695,3774736⟩,
  ⟨3480660,3774705⟩
]

theorem screenA537900Block16128_16160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16128 screenA537900Boundary16160 screenA537900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16128 screenA537900Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16160_16192 : List CellEndpoint := [
  ⟨3480625,3774674⟩,
  ⟨3480590,3774643⟩,
  ⟨3480555,3774612⟩,
  ⟨3480520,3774582⟩,
  ⟨3480485,3774551⟩,
  ⟨3480450,3774520⟩,
  ⟨3480415,3774489⟩,
  ⟨3480380,3774458⟩,
  ⟨3480345,3774427⟩,
  ⟨3480310,3774397⟩,
  ⟨3480275,3774366⟩,
  ⟨3480240,3774335⟩,
  ⟨3480205,3774304⟩,
  ⟨3480170,3774273⟩,
  ⟨3480135,3774242⟩,
  ⟨3480100,3774212⟩,
  ⟨3480065,3774181⟩,
  ⟨3480030,3774150⟩,
  ⟨3479995,3774119⟩,
  ⟨3479960,3774088⟩,
  ⟨3479925,3774057⟩,
  ⟨3479890,3774027⟩,
  ⟨3479855,3773996⟩,
  ⟨3479820,3773965⟩,
  ⟨3479785,3773934⟩,
  ⟨3479750,3773903⟩,
  ⟨3479715,3773873⟩,
  ⟨3479680,3773842⟩,
  ⟨3479646,3773811⟩,
  ⟨3479611,3773780⟩,
  ⟨3479576,3773749⟩,
  ⟨3479541,3773718⟩
]

theorem screenA537900Block16160_16192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16160 screenA537900Boundary16192 screenA537900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16160 screenA537900Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16192_16224 : List CellEndpoint := [
  ⟨3479506,3773688⟩,
  ⟨3479471,3773657⟩,
  ⟨3479436,3773626⟩,
  ⟨3479401,3773595⟩,
  ⟨3479366,3773565⟩,
  ⟨3479331,3773534⟩,
  ⟨3479296,3773503⟩,
  ⟨3479261,3773472⟩,
  ⟨3479226,3773441⟩,
  ⟨3479191,3773411⟩,
  ⟨3479156,3773380⟩,
  ⟨3479121,3773349⟩,
  ⟨3479086,3773318⟩,
  ⟨3479052,3773287⟩,
  ⟨3479017,3773257⟩,
  ⟨3478982,3773226⟩,
  ⟨3478947,3773195⟩,
  ⟨3478912,3773164⟩,
  ⟨3478877,3773134⟩,
  ⟨3478842,3773103⟩,
  ⟨3478807,3773072⟩,
  ⟨3478772,3773041⟩,
  ⟨3478737,3773011⟩,
  ⟨3478702,3772980⟩,
  ⟨3478667,3772949⟩,
  ⟨3478633,3772918⟩,
  ⟨3478598,3772887⟩,
  ⟨3478563,3772857⟩,
  ⟨3478528,3772826⟩,
  ⟨3478493,3772795⟩,
  ⟨3478458,3772764⟩,
  ⟨3478423,3772734⟩
]

theorem screenA537900Block16192_16224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16192 screenA537900Boundary16224 screenA537900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16192 screenA537900Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16224_16256 : List CellEndpoint := [
  ⟨3478388,3772703⟩,
  ⟨3478353,3772672⟩,
  ⟨3478319,3772641⟩,
  ⟨3478284,3772611⟩,
  ⟨3478249,3772580⟩,
  ⟨3478214,3772549⟩,
  ⟨3478179,3772519⟩,
  ⟨3478144,3772488⟩,
  ⟨3478109,3772457⟩,
  ⟨3478074,3772426⟩,
  ⟨3478039,3772396⟩,
  ⟨3478005,3772365⟩,
  ⟨3477970,3772334⟩,
  ⟨3477935,3772303⟩,
  ⟨3477900,3772273⟩,
  ⟨3477865,3772242⟩,
  ⟨3477830,3772211⟩,
  ⟨3477795,3772181⟩,
  ⟨3477760,3772150⟩,
  ⟨3477726,3772119⟩,
  ⟨3477691,3772088⟩,
  ⟨3477656,3772058⟩,
  ⟨3477621,3772027⟩,
  ⟨3477586,3771996⟩,
  ⟨3477551,3771966⟩,
  ⟨3477516,3771935⟩,
  ⟨3477482,3771904⟩,
  ⟨3477447,3771873⟩,
  ⟨3477412,3771843⟩,
  ⟨3477377,3771812⟩,
  ⟨3477342,3771781⟩,
  ⟨3477307,3771751⟩
]

theorem screenA537900Block16224_16256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16224 screenA537900Boundary16256 screenA537900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16224 screenA537900Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16256_16288 : List CellEndpoint := [
  ⟨3477273,3771720⟩,
  ⟨3477238,3771689⟩,
  ⟨3477203,3771659⟩,
  ⟨3477168,3771628⟩,
  ⟨3477133,3771597⟩,
  ⟨3477098,3771566⟩,
  ⟨3477063,3771536⟩,
  ⟨3477029,3771505⟩,
  ⟨3476994,3771474⟩,
  ⟨3476959,3771444⟩,
  ⟨3476924,3771413⟩,
  ⟨3476889,3771382⟩,
  ⟨3476854,3771352⟩,
  ⟨3476820,3771321⟩,
  ⟨3476785,3771290⟩,
  ⟨3476750,3771260⟩,
  ⟨3476715,3771229⟩,
  ⟨3476680,3771198⟩,
  ⟨3476646,3771168⟩,
  ⟨3476611,3771137⟩,
  ⟨3476576,3771106⟩,
  ⟨3476541,3771076⟩,
  ⟨3476506,3771045⟩,
  ⟨3476472,3771014⟩,
  ⟨3476437,3770984⟩,
  ⟨3476402,3770953⟩,
  ⟨3476367,3770922⟩,
  ⟨3476332,3770892⟩,
  ⟨3476298,3770861⟩,
  ⟨3476263,3770831⟩,
  ⟨3476228,3770800⟩,
  ⟨3476193,3770769⟩
]

theorem screenA537900Block16256_16288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16256 screenA537900Boundary16288 screenA537900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16256 screenA537900Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16288_16320 : List CellEndpoint := [
  ⟨3476158,3770739⟩,
  ⟨3476124,3770708⟩,
  ⟨3476089,3770677⟩,
  ⟨3476054,3770647⟩,
  ⟨3476019,3770616⟩,
  ⟨3475984,3770585⟩,
  ⟨3475950,3770555⟩,
  ⟨3475915,3770524⟩,
  ⟨3475880,3770494⟩,
  ⟨3475845,3770463⟩,
  ⟨3475811,3770432⟩,
  ⟨3475776,3770402⟩,
  ⟨3475741,3770371⟩,
  ⟨3475706,3770340⟩,
  ⟨3475671,3770310⟩,
  ⟨3475637,3770279⟩,
  ⟨3475602,3770249⟩,
  ⟨3475567,3770218⟩,
  ⟨3475532,3770187⟩,
  ⟨3475498,3770157⟩,
  ⟨3475463,3770126⟩,
  ⟨3475428,3770096⟩,
  ⟨3475393,3770065⟩,
  ⟨3475359,3770034⟩,
  ⟨3475324,3770004⟩,
  ⟨3475289,3769973⟩,
  ⟨3475254,3769943⟩,
  ⟨3475220,3769912⟩,
  ⟨3475185,3769881⟩,
  ⟨3475150,3769851⟩,
  ⟨3475115,3769820⟩,
  ⟨3475081,3769790⟩
]

theorem screenA537900Block16288_16320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16288 screenA537900Boundary16320 screenA537900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16288 screenA537900Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16320_16352 : List CellEndpoint := [
  ⟨3475046,3769759⟩,
  ⟨3475011,3769728⟩,
  ⟨3474977,3769698⟩,
  ⟨3474942,3769667⟩,
  ⟨3474907,3769637⟩,
  ⟨3474872,3769606⟩,
  ⟨3474838,3769575⟩,
  ⟨3474803,3769545⟩,
  ⟨3474768,3769514⟩,
  ⟨3474733,3769484⟩,
  ⟨3474699,3769453⟩,
  ⟨3474664,3769423⟩,
  ⟨3474629,3769392⟩,
  ⟨3474595,3769361⟩,
  ⟨3474560,3769331⟩,
  ⟨3474525,3769300⟩,
  ⟨3474490,3769270⟩,
  ⟨3474456,3769239⟩,
  ⟨3474421,3769209⟩,
  ⟨3474386,3769178⟩,
  ⟨3474352,3769148⟩,
  ⟨3474317,3769117⟩,
  ⟨3474282,3769086⟩,
  ⟨3474248,3769056⟩,
  ⟨3474213,3769025⟩,
  ⟨3474178,3768995⟩,
  ⟨3474143,3768964⟩,
  ⟨3474109,3768934⟩,
  ⟨3474074,3768903⟩,
  ⟨3474039,3768873⟩,
  ⟨3474005,3768842⟩,
  ⟨3473970,3768812⟩
]

theorem screenA537900Block16320_16352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16320 screenA537900Boundary16352 screenA537900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16320 screenA537900Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows16352_16384 : List CellEndpoint := [
  ⟨3473935,3768781⟩,
  ⟨3473901,3768751⟩,
  ⟨3473866,3768720⟩,
  ⟨3473831,3768689⟩,
  ⟨3473797,3768659⟩,
  ⟨3473762,3768628⟩,
  ⟨3473727,3768598⟩,
  ⟨3473693,3768567⟩,
  ⟨3473658,3768537⟩,
  ⟨3473623,3768506⟩,
  ⟨3473589,3768476⟩,
  ⟨3473554,3768445⟩,
  ⟨3473519,3768415⟩,
  ⟨3473485,3768384⟩,
  ⟨3473450,3768354⟩,
  ⟨3473415,3768323⟩,
  ⟨3473381,3768293⟩,
  ⟨3473346,3768262⟩,
  ⟨3473311,3768232⟩,
  ⟨3473277,3768201⟩,
  ⟨3473242,3768171⟩,
  ⟨3473207,3768140⟩,
  ⟨3473173,3768110⟩,
  ⟨3473138,3768079⟩,
  ⟨3473103,3768049⟩,
  ⟨3473069,3768018⟩,
  ⟨3473034,3767988⟩,
  ⟨3473000,3767957⟩,
  ⟨3472965,3767927⟩,
  ⟨3472930,3767896⟩,
  ⟨3472896,3767866⟩,
  ⟨3472861,3767835⟩
]

theorem screenA537900Block16352_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16352 screenA537900Boundary16384 screenA537900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 16352 screenA537900Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15872_15936 : List CellEndpoint := screenA537900Rows15872_15904++screenA537900Rows15904_15936
theorem screenA537900Block15872_15936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15872 screenA537900Boundary15936 screenA537900Rows15872_15936 :=
  screenA537900Block15872_15904.append screenA537900Block15904_15936

def screenA537900Rows15936_16000 : List CellEndpoint := screenA537900Rows15936_15968++screenA537900Rows15968_16000
theorem screenA537900Block15936_16000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15936 screenA537900Boundary16000 screenA537900Rows15936_16000 :=
  screenA537900Block15936_15968.append screenA537900Block15968_16000

def screenA537900Rows15872_16000 : List CellEndpoint := screenA537900Rows15872_15936++screenA537900Rows15936_16000
theorem screenA537900Block15872_16000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15872 screenA537900Boundary16000 screenA537900Rows15872_16000 :=
  screenA537900Block15872_15936.append screenA537900Block15936_16000

def screenA537900Rows16000_16064 : List CellEndpoint := screenA537900Rows16000_16032++screenA537900Rows16032_16064
theorem screenA537900Block16000_16064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16000 screenA537900Boundary16064 screenA537900Rows16000_16064 :=
  screenA537900Block16000_16032.append screenA537900Block16032_16064

def screenA537900Rows16064_16128 : List CellEndpoint := screenA537900Rows16064_16096++screenA537900Rows16096_16128
theorem screenA537900Block16064_16128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16064 screenA537900Boundary16128 screenA537900Rows16064_16128 :=
  screenA537900Block16064_16096.append screenA537900Block16096_16128

def screenA537900Rows16000_16128 : List CellEndpoint := screenA537900Rows16000_16064++screenA537900Rows16064_16128
theorem screenA537900Block16000_16128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16000 screenA537900Boundary16128 screenA537900Rows16000_16128 :=
  screenA537900Block16000_16064.append screenA537900Block16064_16128

def screenA537900Rows15872_16128 : List CellEndpoint := screenA537900Rows15872_16000++screenA537900Rows16000_16128
theorem screenA537900Block15872_16128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15872 screenA537900Boundary16128 screenA537900Rows15872_16128 :=
  screenA537900Block15872_16000.append screenA537900Block16000_16128

def screenA537900Rows16128_16192 : List CellEndpoint := screenA537900Rows16128_16160++screenA537900Rows16160_16192
theorem screenA537900Block16128_16192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16128 screenA537900Boundary16192 screenA537900Rows16128_16192 :=
  screenA537900Block16128_16160.append screenA537900Block16160_16192

def screenA537900Rows16192_16256 : List CellEndpoint := screenA537900Rows16192_16224++screenA537900Rows16224_16256
theorem screenA537900Block16192_16256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16192 screenA537900Boundary16256 screenA537900Rows16192_16256 :=
  screenA537900Block16192_16224.append screenA537900Block16224_16256

def screenA537900Rows16128_16256 : List CellEndpoint := screenA537900Rows16128_16192++screenA537900Rows16192_16256
theorem screenA537900Block16128_16256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16128 screenA537900Boundary16256 screenA537900Rows16128_16256 :=
  screenA537900Block16128_16192.append screenA537900Block16192_16256

def screenA537900Rows16256_16320 : List CellEndpoint := screenA537900Rows16256_16288++screenA537900Rows16288_16320
theorem screenA537900Block16256_16320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16256 screenA537900Boundary16320 screenA537900Rows16256_16320 :=
  screenA537900Block16256_16288.append screenA537900Block16288_16320

def screenA537900Rows16320_16384 : List CellEndpoint := screenA537900Rows16320_16352++screenA537900Rows16352_16384
theorem screenA537900Block16320_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16320 screenA537900Boundary16384 screenA537900Rows16320_16384 :=
  screenA537900Block16320_16352.append screenA537900Block16352_16384

def screenA537900Rows16256_16384 : List CellEndpoint := screenA537900Rows16256_16320++screenA537900Rows16320_16384
theorem screenA537900Block16256_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16256 screenA537900Boundary16384 screenA537900Rows16256_16384 :=
  screenA537900Block16256_16320.append screenA537900Block16320_16384

def screenA537900Rows16128_16384 : List CellEndpoint := screenA537900Rows16128_16256++screenA537900Rows16256_16384
theorem screenA537900Block16128_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary16128 screenA537900Boundary16384 screenA537900Rows16128_16384 :=
  screenA537900Block16128_16256.append screenA537900Block16256_16384

def screenA537900Rows15872_16384 : List CellEndpoint := screenA537900Rows15872_16128++screenA537900Rows16128_16384
theorem screenA537900Block15872_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15872 screenA537900Boundary16384 screenA537900Rows15872_16384 :=
  screenA537900Block15872_16128.append screenA537900Block16128_16384

end V8.RealModel.ScreenGrid
