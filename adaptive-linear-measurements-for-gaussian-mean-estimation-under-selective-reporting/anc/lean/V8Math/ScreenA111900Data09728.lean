import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows09728_09760 : List CellEndpoint := [
  ⟨3310036,3608658⟩,
  ⟨3309977,3608605⟩,
  ⟨3309919,3608551⟩,
  ⟨3309860,3608498⟩,
  ⟨3309801,3608445⟩,
  ⟨3309742,3608391⟩,
  ⟨3309684,3608338⟩,
  ⟨3309625,3608285⟩,
  ⟨3309566,3608231⟩,
  ⟨3309507,3608178⟩,
  ⟨3309449,3608125⟩,
  ⟨3309390,3608071⟩,
  ⟨3309331,3608018⟩,
  ⟨3309272,3607965⟩,
  ⟨3309214,3607912⟩,
  ⟨3309155,3607858⟩,
  ⟨3309096,3607805⟩,
  ⟨3309038,3607752⟩,
  ⟨3308979,3607699⟩,
  ⟨3308920,3607645⟩,
  ⟨3308862,3607592⟩,
  ⟨3308803,3607539⟩,
  ⟨3308744,3607486⟩,
  ⟨3308686,3607432⟩,
  ⟨3308627,3607379⟩,
  ⟨3308568,3607326⟩,
  ⟨3308510,3607273⟩,
  ⟨3308451,3607219⟩,
  ⟨3308392,3607166⟩,
  ⟨3308334,3607113⟩,
  ⟨3308275,3607060⟩,
  ⟨3308216,3607007⟩
]

theorem screenA111900Block09728_09760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09728 screenA111900Boundary09760 screenA111900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9728 screenA111900Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09760_09792 : List CellEndpoint := [
  ⟨3308158,3606953⟩,
  ⟨3308099,3606900⟩,
  ⟨3308041,3606847⟩,
  ⟨3307982,3606794⟩,
  ⟨3307923,3606741⟩,
  ⟨3307865,3606687⟩,
  ⟨3307806,3606634⟩,
  ⟨3307748,3606581⟩,
  ⟨3307689,3606528⟩,
  ⟨3307631,3606475⟩,
  ⟨3307572,3606422⟩,
  ⟨3307513,3606369⟩,
  ⟨3307455,3606315⟩,
  ⟨3307396,3606262⟩,
  ⟨3307338,3606209⟩,
  ⟨3307279,3606156⟩,
  ⟨3307221,3606103⟩,
  ⟨3307162,3606050⟩,
  ⟨3307104,3605997⟩,
  ⟨3307045,3605944⟩,
  ⟨3306987,3605890⟩,
  ⟨3306928,3605837⟩,
  ⟨3306870,3605784⟩,
  ⟨3306811,3605731⟩,
  ⟨3306753,3605678⟩,
  ⟨3306694,3605625⟩,
  ⟨3306636,3605572⟩,
  ⟨3306577,3605519⟩,
  ⟨3306519,3605466⟩,
  ⟨3306460,3605413⟩,
  ⟨3306402,3605360⟩,
  ⟨3306343,3605307⟩
]

theorem screenA111900Block09760_09792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09760 screenA111900Boundary09792 screenA111900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9760 screenA111900Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09792_09824 : List CellEndpoint := [
  ⟨3306285,3605254⟩,
  ⟨3306226,3605201⟩,
  ⟨3306168,3605148⟩,
  ⟨3306109,3605095⟩,
  ⟨3306051,3605042⟩,
  ⟨3305992,3604988⟩,
  ⟨3305934,3604935⟩,
  ⟨3305876,3604882⟩,
  ⟨3305817,3604829⟩,
  ⟨3305759,3604776⟩,
  ⟨3305700,3604723⟩,
  ⟨3305642,3604670⟩,
  ⟨3305583,3604617⟩,
  ⟨3305525,3604565⟩,
  ⟨3305467,3604512⟩,
  ⟨3305408,3604459⟩,
  ⟨3305350,3604406⟩,
  ⟨3305291,3604353⟩,
  ⟨3305233,3604300⟩,
  ⟨3305175,3604247⟩,
  ⟨3305116,3604194⟩,
  ⟨3305058,3604141⟩,
  ⟨3305000,3604088⟩,
  ⟨3304941,3604035⟩,
  ⟨3304883,3603982⟩,
  ⟨3304825,3603929⟩,
  ⟨3304766,3603876⟩,
  ⟨3304708,3603823⟩,
  ⟨3304650,3603770⟩,
  ⟨3304591,3603717⟩,
  ⟨3304533,3603665⟩,
  ⟨3304475,3603612⟩
]

theorem screenA111900Block09792_09824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09792 screenA111900Boundary09824 screenA111900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9792 screenA111900Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09824_09856 : List CellEndpoint := [
  ⟨3304416,3603559⟩,
  ⟨3304358,3603506⟩,
  ⟨3304300,3603453⟩,
  ⟨3304241,3603400⟩,
  ⟨3304183,3603347⟩,
  ⟨3304125,3603294⟩,
  ⟨3304066,3603241⟩,
  ⟨3304008,3603189⟩,
  ⟨3303950,3603136⟩,
  ⟨3303891,3603083⟩,
  ⟨3303833,3603030⟩,
  ⟨3303775,3602977⟩,
  ⟨3303717,3602924⟩,
  ⟨3303658,3602872⟩,
  ⟨3303600,3602819⟩,
  ⟨3303542,3602766⟩,
  ⟨3303484,3602713⟩,
  ⟨3303425,3602660⟩,
  ⟨3303367,3602607⟩,
  ⟨3303309,3602555⟩,
  ⟨3303251,3602502⟩,
  ⟨3303192,3602449⟩,
  ⟨3303134,3602396⟩,
  ⟨3303076,3602344⟩,
  ⟨3303018,3602291⟩,
  ⟨3302960,3602238⟩,
  ⟨3302901,3602185⟩,
  ⟨3302843,3602132⟩,
  ⟨3302785,3602080⟩,
  ⟨3302727,3602027⟩,
  ⟨3302669,3601974⟩,
  ⟨3302610,3601921⟩
]

theorem screenA111900Block09824_09856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09824 screenA111900Boundary09856 screenA111900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9824 screenA111900Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09856_09888 : List CellEndpoint := [
  ⟨3302552,3601869⟩,
  ⟨3302494,3601816⟩,
  ⟨3302436,3601763⟩,
  ⟨3302378,3601710⟩,
  ⟨3302320,3601658⟩,
  ⟨3302261,3601605⟩,
  ⟨3302203,3601552⟩,
  ⟨3302145,3601500⟩,
  ⟨3302087,3601447⟩,
  ⟨3302029,3601394⟩,
  ⟨3301971,3601342⟩,
  ⟨3301913,3601289⟩,
  ⟨3301854,3601236⟩,
  ⟨3301796,3601183⟩,
  ⟨3301738,3601131⟩,
  ⟨3301680,3601078⟩,
  ⟨3301622,3601025⟩,
  ⟨3301564,3600973⟩,
  ⟨3301506,3600920⟩,
  ⟨3301448,3600867⟩,
  ⟨3301390,3600815⟩,
  ⟨3301332,3600762⟩,
  ⟨3301274,3600710⟩,
  ⟨3301216,3600657⟩,
  ⟨3301157,3600604⟩,
  ⟨3301099,3600552⟩,
  ⟨3301041,3600499⟩,
  ⟨3300983,3600446⟩,
  ⟨3300925,3600394⟩,
  ⟨3300867,3600341⟩,
  ⟨3300809,3600289⟩,
  ⟨3300751,3600236⟩
]

theorem screenA111900Block09856_09888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09856 screenA111900Boundary09888 screenA111900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9856 screenA111900Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09888_09920 : List CellEndpoint := [
  ⟨3300693,3600183⟩,
  ⟨3300635,3600131⟩,
  ⟨3300577,3600078⟩,
  ⟨3300519,3600026⟩,
  ⟨3300461,3599973⟩,
  ⟨3300403,3599920⟩,
  ⟨3300345,3599868⟩,
  ⟨3300287,3599815⟩,
  ⟨3300229,3599763⟩,
  ⟨3300171,3599710⟩,
  ⟨3300113,3599658⟩,
  ⟨3300055,3599605⟩,
  ⟨3299997,3599553⟩,
  ⟨3299939,3599500⟩,
  ⟨3299881,3599448⟩,
  ⟨3299823,3599395⟩,
  ⟨3299765,3599343⟩,
  ⟨3299707,3599290⟩,
  ⟨3299649,3599237⟩,
  ⟨3299592,3599185⟩,
  ⟨3299534,3599132⟩,
  ⟨3299476,3599080⟩,
  ⟨3299418,3599027⟩,
  ⟨3299360,3598975⟩,
  ⟨3299302,3598923⟩,
  ⟨3299244,3598870⟩,
  ⟨3299186,3598818⟩,
  ⟨3299128,3598765⟩,
  ⟨3299070,3598713⟩,
  ⟨3299012,3598660⟩,
  ⟨3298955,3598608⟩,
  ⟨3298897,3598555⟩
]

theorem screenA111900Block09888_09920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09888 screenA111900Boundary09920 screenA111900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9888 screenA111900Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09920_09952 : List CellEndpoint := [
  ⟨3298839,3598503⟩,
  ⟨3298781,3598450⟩,
  ⟨3298723,3598398⟩,
  ⟨3298665,3598346⟩,
  ⟨3298607,3598293⟩,
  ⟨3298550,3598241⟩,
  ⟨3298492,3598188⟩,
  ⟨3298434,3598136⟩,
  ⟨3298376,3598083⟩,
  ⟨3298318,3598031⟩,
  ⟨3298260,3597979⟩,
  ⟨3298202,3597926⟩,
  ⟨3298145,3597874⟩,
  ⟨3298087,3597821⟩,
  ⟨3298029,3597769⟩,
  ⟨3297971,3597717⟩,
  ⟨3297913,3597664⟩,
  ⟨3297856,3597612⟩,
  ⟨3297798,3597560⟩,
  ⟨3297740,3597507⟩,
  ⟨3297682,3597455⟩,
  ⟨3297624,3597403⟩,
  ⟨3297567,3597350⟩,
  ⟨3297509,3597298⟩,
  ⟨3297451,3597246⟩,
  ⟨3297393,3597193⟩,
  ⟨3297335,3597141⟩,
  ⟨3297278,3597089⟩,
  ⟨3297220,3597036⟩,
  ⟨3297162,3596984⟩,
  ⟨3297104,3596932⟩,
  ⟨3297047,3596879⟩
]

theorem screenA111900Block09920_09952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09920 screenA111900Boundary09952 screenA111900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9920 screenA111900Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09952_09984 : List CellEndpoint := [
  ⟨3296989,3596827⟩,
  ⟨3296931,3596775⟩,
  ⟨3296873,3596722⟩,
  ⟨3296816,3596670⟩,
  ⟨3296758,3596618⟩,
  ⟨3296700,3596566⟩,
  ⟨3296643,3596513⟩,
  ⟨3296585,3596461⟩,
  ⟨3296527,3596409⟩,
  ⟨3296469,3596357⟩,
  ⟨3296412,3596304⟩,
  ⟨3296354,3596252⟩,
  ⟨3296296,3596200⟩,
  ⟨3296239,3596148⟩,
  ⟨3296181,3596095⟩,
  ⟨3296123,3596043⟩,
  ⟨3296066,3595991⟩,
  ⟨3296008,3595939⟩,
  ⟨3295950,3595886⟩,
  ⟨3295893,3595834⟩,
  ⟨3295835,3595782⟩,
  ⟨3295777,3595730⟩,
  ⟨3295720,3595678⟩,
  ⟨3295662,3595625⟩,
  ⟨3295605,3595573⟩,
  ⟨3295547,3595521⟩,
  ⟨3295489,3595469⟩,
  ⟨3295432,3595417⟩,
  ⟨3295374,3595364⟩,
  ⟨3295316,3595312⟩,
  ⟨3295259,3595260⟩,
  ⟨3295201,3595208⟩
]

theorem screenA111900Block09952_09984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09952 screenA111900Boundary09984 screenA111900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9952 screenA111900Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09984_10016 : List CellEndpoint := [
  ⟨3295144,3595156⟩,
  ⟨3295086,3595104⟩,
  ⟨3295028,3595052⟩,
  ⟨3294971,3594999⟩,
  ⟨3294913,3594947⟩,
  ⟨3294856,3594895⟩,
  ⟨3294798,3594843⟩,
  ⟨3294741,3594791⟩,
  ⟨3294683,3594739⟩,
  ⟨3294626,3594687⟩,
  ⟨3294568,3594635⟩,
  ⟨3294510,3594582⟩,
  ⟨3294453,3594530⟩,
  ⟨3294395,3594478⟩,
  ⟨3294338,3594426⟩,
  ⟨3294280,3594374⟩,
  ⟨3294223,3594322⟩,
  ⟨3294165,3594270⟩,
  ⟨3294108,3594218⟩,
  ⟨3294050,3594166⟩,
  ⟨3293993,3594114⟩,
  ⟨3293935,3594062⟩,
  ⟨3293878,3594010⟩,
  ⟨3293820,3593958⟩,
  ⟨3293763,3593906⟩,
  ⟨3293705,3593854⟩,
  ⟨3293648,3593801⟩,
  ⟨3293590,3593749⟩,
  ⟨3293533,3593697⟩,
  ⟨3293475,3593645⟩,
  ⟨3293418,3593593⟩,
  ⟨3293361,3593541⟩
]

theorem screenA111900Block09984_10016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09984 screenA111900Boundary10016 screenA111900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9984 screenA111900Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10016_10048 : List CellEndpoint := [
  ⟨3293303,3593489⟩,
  ⟨3293246,3593437⟩,
  ⟨3293188,3593385⟩,
  ⟨3293131,3593333⟩,
  ⟨3293073,3593281⟩,
  ⟨3293016,3593229⟩,
  ⟨3292959,3593177⟩,
  ⟨3292901,3593125⟩,
  ⟨3292844,3593073⟩,
  ⟨3292786,3593022⟩,
  ⟨3292729,3592970⟩,
  ⟨3292672,3592918⟩,
  ⟨3292614,3592866⟩,
  ⟨3292557,3592814⟩,
  ⟨3292499,3592762⟩,
  ⟨3292442,3592710⟩,
  ⟨3292385,3592658⟩,
  ⟨3292327,3592606⟩,
  ⟨3292270,3592554⟩,
  ⟨3292212,3592502⟩,
  ⟨3292155,3592450⟩,
  ⟨3292098,3592398⟩,
  ⟨3292040,3592346⟩,
  ⟨3291983,3592294⟩,
  ⟨3291926,3592243⟩,
  ⟨3291868,3592191⟩,
  ⟨3291811,3592139⟩,
  ⟨3291754,3592087⟩,
  ⟨3291696,3592035⟩,
  ⟨3291639,3591983⟩,
  ⟨3291582,3591931⟩,
  ⟨3291524,3591879⟩
]

theorem screenA111900Block10016_10048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10016 screenA111900Boundary10048 screenA111900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10016 screenA111900Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10048_10080 : List CellEndpoint := [
  ⟨3291467,3591828⟩,
  ⟨3291410,3591776⟩,
  ⟨3291353,3591724⟩,
  ⟨3291295,3591672⟩,
  ⟨3291238,3591620⟩,
  ⟨3291181,3591568⟩,
  ⟨3291123,3591516⟩,
  ⟨3291066,3591465⟩,
  ⟨3291009,3591413⟩,
  ⟨3290952,3591361⟩,
  ⟨3290894,3591309⟩,
  ⟨3290837,3591257⟩,
  ⟨3290780,3591206⟩,
  ⟨3290723,3591154⟩,
  ⟨3290665,3591102⟩,
  ⟨3290608,3591050⟩,
  ⟨3290551,3590998⟩,
  ⟨3290494,3590947⟩,
  ⟨3290436,3590895⟩,
  ⟨3290379,3590843⟩,
  ⟨3290322,3590791⟩,
  ⟨3290265,3590739⟩,
  ⟨3290207,3590688⟩,
  ⟨3290150,3590636⟩,
  ⟨3290093,3590584⟩,
  ⟨3290036,3590532⟩,
  ⟨3289979,3590481⟩,
  ⟨3289921,3590429⟩,
  ⟨3289864,3590377⟩,
  ⟨3289807,3590325⟩,
  ⟨3289750,3590274⟩,
  ⟨3289693,3590222⟩
]

theorem screenA111900Block10048_10080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10048 screenA111900Boundary10080 screenA111900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10048 screenA111900Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10080_10112 : List CellEndpoint := [
  ⟨3289635,3590170⟩,
  ⟨3289578,3590119⟩,
  ⟨3289521,3590067⟩,
  ⟨3289464,3590015⟩,
  ⟨3289407,3589963⟩,
  ⟨3289350,3589912⟩,
  ⟨3289293,3589860⟩,
  ⟨3289235,3589808⟩,
  ⟨3289178,3589757⟩,
  ⟨3289121,3589705⟩,
  ⟨3289064,3589653⟩,
  ⟨3289007,3589602⟩,
  ⟨3288950,3589550⟩,
  ⟨3288893,3589498⟩,
  ⟨3288836,3589447⟩,
  ⟨3288778,3589395⟩,
  ⟨3288721,3589343⟩,
  ⟨3288664,3589292⟩,
  ⟨3288607,3589240⟩,
  ⟨3288550,3589188⟩,
  ⟨3288493,3589137⟩,
  ⟨3288436,3589085⟩,
  ⟨3288379,3589034⟩,
  ⟨3288322,3588982⟩,
  ⟨3288265,3588930⟩,
  ⟨3288208,3588879⟩,
  ⟨3288151,3588827⟩,
  ⟨3288094,3588776⟩,
  ⟨3288037,3588724⟩,
  ⟨3287980,3588672⟩,
  ⟨3287922,3588621⟩,
  ⟨3287865,3588569⟩
]

theorem screenA111900Block10080_10112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10080 screenA111900Boundary10112 screenA111900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10080 screenA111900Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10112_10144 : List CellEndpoint := [
  ⟨3287808,3588518⟩,
  ⟨3287751,3588466⟩,
  ⟨3287694,3588415⟩,
  ⟨3287637,3588363⟩,
  ⟨3287580,3588311⟩,
  ⟨3287523,3588260⟩,
  ⟨3287466,3588208⟩,
  ⟨3287409,3588157⟩,
  ⟨3287352,3588105⟩,
  ⟨3287295,3588054⟩,
  ⟨3287238,3588002⟩,
  ⟨3287181,3587951⟩,
  ⟨3287124,3587899⟩,
  ⟨3287067,3587848⟩,
  ⟨3287011,3587796⟩,
  ⟨3286954,3587745⟩,
  ⟨3286897,3587693⟩,
  ⟨3286840,3587642⟩,
  ⟨3286783,3587590⟩,
  ⟨3286726,3587539⟩,
  ⟨3286669,3587487⟩,
  ⟨3286612,3587436⟩,
  ⟨3286555,3587384⟩,
  ⟨3286498,3587333⟩,
  ⟨3286441,3587281⟩,
  ⟨3286384,3587230⟩,
  ⟨3286327,3587178⟩,
  ⟨3286270,3587127⟩,
  ⟨3286213,3587075⟩,
  ⟨3286157,3587024⟩,
  ⟨3286100,3586972⟩,
  ⟨3286043,3586921⟩
]

theorem screenA111900Block10112_10144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10112 screenA111900Boundary10144 screenA111900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10112 screenA111900Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10144_10176 : List CellEndpoint := [
  ⟨3285986,3586870⟩,
  ⟨3285929,3586818⟩,
  ⟨3285872,3586767⟩,
  ⟨3285815,3586715⟩,
  ⟨3285758,3586664⟩,
  ⟨3285701,3586612⟩,
  ⟨3285645,3586561⟩,
  ⟨3285588,3586510⟩,
  ⟨3285531,3586458⟩,
  ⟨3285474,3586407⟩,
  ⟨3285417,3586355⟩,
  ⟨3285360,3586304⟩,
  ⟨3285304,3586253⟩,
  ⟨3285247,3586201⟩,
  ⟨3285190,3586150⟩,
  ⟨3285133,3586099⟩,
  ⟨3285076,3586047⟩,
  ⟨3285019,3585996⟩,
  ⟨3284963,3585944⟩,
  ⟨3284906,3585893⟩,
  ⟨3284849,3585842⟩,
  ⟨3284792,3585790⟩,
  ⟨3284735,3585739⟩,
  ⟨3284679,3585688⟩,
  ⟨3284622,3585636⟩,
  ⟨3284565,3585585⟩,
  ⟨3284508,3585534⟩,
  ⟨3284452,3585482⟩,
  ⟨3284395,3585431⟩,
  ⟨3284338,3585380⟩,
  ⟨3284281,3585329⟩,
  ⟨3284224,3585277⟩
]

theorem screenA111900Block10144_10176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10144 screenA111900Boundary10176 screenA111900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10144 screenA111900Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10176_10208 : List CellEndpoint := [
  ⟨3284168,3585226⟩,
  ⟨3284111,3585175⟩,
  ⟨3284054,3585123⟩,
  ⟨3283998,3585072⟩,
  ⟨3283941,3585021⟩,
  ⟨3283884,3584970⟩,
  ⟨3283827,3584918⟩,
  ⟨3283771,3584867⟩,
  ⟨3283714,3584816⟩,
  ⟨3283657,3584765⟩,
  ⟨3283600,3584713⟩,
  ⟨3283544,3584662⟩,
  ⟨3283487,3584611⟩,
  ⟨3283430,3584560⟩,
  ⟨3283374,3584508⟩,
  ⟨3283317,3584457⟩,
  ⟨3283260,3584406⟩,
  ⟨3283204,3584355⟩,
  ⟨3283147,3584303⟩,
  ⟨3283090,3584252⟩,
  ⟨3283034,3584201⟩,
  ⟨3282977,3584150⟩,
  ⟨3282920,3584099⟩,
  ⟨3282864,3584047⟩,
  ⟨3282807,3583996⟩,
  ⟨3282750,3583945⟩,
  ⟨3282694,3583894⟩,
  ⟨3282637,3583843⟩,
  ⟨3282581,3583792⟩,
  ⟨3282524,3583740⟩,
  ⟨3282467,3583689⟩,
  ⟨3282411,3583638⟩
]

theorem screenA111900Block10176_10208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10176 screenA111900Boundary10208 screenA111900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10176 screenA111900Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10208_10240 : List CellEndpoint := [
  ⟨3282354,3583587⟩,
  ⟨3282297,3583536⟩,
  ⟨3282241,3583485⟩,
  ⟨3282184,3583433⟩,
  ⟨3282128,3583382⟩,
  ⟨3282071,3583331⟩,
  ⟨3282015,3583280⟩,
  ⟨3281958,3583229⟩,
  ⟨3281901,3583178⟩,
  ⟨3281845,3583127⟩,
  ⟨3281788,3583076⟩,
  ⟨3281732,3583024⟩,
  ⟨3281675,3582973⟩,
  ⟨3281619,3582922⟩,
  ⟨3281562,3582871⟩,
  ⟨3281505,3582820⟩,
  ⟨3281449,3582769⟩,
  ⟨3281392,3582718⟩,
  ⟨3281336,3582667⟩,
  ⟨3281279,3582616⟩,
  ⟨3281223,3582565⟩,
  ⟨3281166,3582514⟩,
  ⟨3281110,3582463⟩,
  ⟨3281053,3582412⟩,
  ⟨3280997,3582361⟩,
  ⟨3280940,3582309⟩,
  ⟨3280884,3582258⟩,
  ⟨3280827,3582207⟩,
  ⟨3280771,3582156⟩,
  ⟨3280714,3582105⟩,
  ⟨3280658,3582054⟩,
  ⟨3280601,3582003⟩
]

theorem screenA111900Block10208_10240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10208 screenA111900Boundary10240 screenA111900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10208 screenA111900Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09728_09792 : List CellEndpoint := screenA111900Rows09728_09760++screenA111900Rows09760_09792
theorem screenA111900Block09728_09792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09728 screenA111900Boundary09792 screenA111900Rows09728_09792 :=
  screenA111900Block09728_09760.append screenA111900Block09760_09792

def screenA111900Rows09792_09856 : List CellEndpoint := screenA111900Rows09792_09824++screenA111900Rows09824_09856
theorem screenA111900Block09792_09856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09792 screenA111900Boundary09856 screenA111900Rows09792_09856 :=
  screenA111900Block09792_09824.append screenA111900Block09824_09856

def screenA111900Rows09728_09856 : List CellEndpoint := screenA111900Rows09728_09792++screenA111900Rows09792_09856
theorem screenA111900Block09728_09856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09728 screenA111900Boundary09856 screenA111900Rows09728_09856 :=
  screenA111900Block09728_09792.append screenA111900Block09792_09856

def screenA111900Rows09856_09920 : List CellEndpoint := screenA111900Rows09856_09888++screenA111900Rows09888_09920
theorem screenA111900Block09856_09920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09856 screenA111900Boundary09920 screenA111900Rows09856_09920 :=
  screenA111900Block09856_09888.append screenA111900Block09888_09920

def screenA111900Rows09920_09984 : List CellEndpoint := screenA111900Rows09920_09952++screenA111900Rows09952_09984
theorem screenA111900Block09920_09984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09920 screenA111900Boundary09984 screenA111900Rows09920_09984 :=
  screenA111900Block09920_09952.append screenA111900Block09952_09984

def screenA111900Rows09856_09984 : List CellEndpoint := screenA111900Rows09856_09920++screenA111900Rows09920_09984
theorem screenA111900Block09856_09984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09856 screenA111900Boundary09984 screenA111900Rows09856_09984 :=
  screenA111900Block09856_09920.append screenA111900Block09920_09984

def screenA111900Rows09728_09984 : List CellEndpoint := screenA111900Rows09728_09856++screenA111900Rows09856_09984
theorem screenA111900Block09728_09984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09728 screenA111900Boundary09984 screenA111900Rows09728_09984 :=
  screenA111900Block09728_09856.append screenA111900Block09856_09984

def screenA111900Rows09984_10048 : List CellEndpoint := screenA111900Rows09984_10016++screenA111900Rows10016_10048
theorem screenA111900Block09984_10048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09984 screenA111900Boundary10048 screenA111900Rows09984_10048 :=
  screenA111900Block09984_10016.append screenA111900Block10016_10048

def screenA111900Rows10048_10112 : List CellEndpoint := screenA111900Rows10048_10080++screenA111900Rows10080_10112
theorem screenA111900Block10048_10112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10048 screenA111900Boundary10112 screenA111900Rows10048_10112 :=
  screenA111900Block10048_10080.append screenA111900Block10080_10112

def screenA111900Rows09984_10112 : List CellEndpoint := screenA111900Rows09984_10048++screenA111900Rows10048_10112
theorem screenA111900Block09984_10112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09984 screenA111900Boundary10112 screenA111900Rows09984_10112 :=
  screenA111900Block09984_10048.append screenA111900Block10048_10112

def screenA111900Rows10112_10176 : List CellEndpoint := screenA111900Rows10112_10144++screenA111900Rows10144_10176
theorem screenA111900Block10112_10176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10112 screenA111900Boundary10176 screenA111900Rows10112_10176 :=
  screenA111900Block10112_10144.append screenA111900Block10144_10176

def screenA111900Rows10176_10240 : List CellEndpoint := screenA111900Rows10176_10208++screenA111900Rows10208_10240
theorem screenA111900Block10176_10240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10176 screenA111900Boundary10240 screenA111900Rows10176_10240 :=
  screenA111900Block10176_10208.append screenA111900Block10208_10240

def screenA111900Rows10112_10240 : List CellEndpoint := screenA111900Rows10112_10176++screenA111900Rows10176_10240
theorem screenA111900Block10112_10240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10112 screenA111900Boundary10240 screenA111900Rows10112_10240 :=
  screenA111900Block10112_10176.append screenA111900Block10176_10240

def screenA111900Rows09984_10240 : List CellEndpoint := screenA111900Rows09984_10112++screenA111900Rows10112_10240
theorem screenA111900Block09984_10240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09984 screenA111900Boundary10240 screenA111900Rows09984_10240 :=
  screenA111900Block09984_10112.append screenA111900Block10112_10240

def screenA111900Rows09728_10240 : List CellEndpoint := screenA111900Rows09728_09984++screenA111900Rows09984_10240
theorem screenA111900Block09728_10240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09728 screenA111900Boundary10240 screenA111900Rows09728_10240 :=
  screenA111900Block09728_09984.append screenA111900Block09984_10240

end V8.RealModel.ScreenGrid
