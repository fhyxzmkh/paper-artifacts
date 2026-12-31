import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows09216_09248 : List CellEndpoint := [
  ⟨3722294,3992037⟩,
  ⟨3722239,3991986⟩,
  ⟨3722184,3991934⟩,
  ⟨3722128,3991883⟩,
  ⟨3722073,3991831⟩,
  ⟨3722017,3991780⟩,
  ⟨3721962,3991728⟩,
  ⟨3721906,3991677⟩,
  ⟨3721851,3991626⟩,
  ⟨3721796,3991574⟩,
  ⟨3721740,3991523⟩,
  ⟨3721685,3991471⟩,
  ⟨3721629,3991420⟩,
  ⟨3721574,3991369⟩,
  ⟨3721519,3991317⟩,
  ⟨3721463,3991266⟩,
  ⟨3721408,3991215⟩,
  ⟨3721352,3991163⟩,
  ⟨3721297,3991112⟩,
  ⟨3721242,3991060⟩,
  ⟨3721186,3991009⟩,
  ⟨3721131,3990958⟩,
  ⟨3721076,3990906⟩,
  ⟨3721020,3990855⟩,
  ⟨3720965,3990804⟩,
  ⟨3720910,3990752⟩,
  ⟨3720854,3990701⟩,
  ⟨3720799,3990650⟩,
  ⟨3720744,3990598⟩,
  ⟨3720688,3990547⟩,
  ⟨3720633,3990496⟩,
  ⟨3720578,3990445⟩
]

theorem screenA433200Block09216_09248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary09248 screenA433200Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9216 screenA433200Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09248_09280 : List CellEndpoint := [
  ⟨3720522,3990393⟩,
  ⟨3720467,3990342⟩,
  ⟨3720412,3990291⟩,
  ⟨3720356,3990239⟩,
  ⟨3720301,3990188⟩,
  ⟨3720246,3990137⟩,
  ⟨3720191,3990086⟩,
  ⟨3720135,3990034⟩,
  ⟨3720080,3989983⟩,
  ⟨3720025,3989932⟩,
  ⟨3719970,3989881⟩,
  ⟨3719914,3989829⟩,
  ⟨3719859,3989778⟩,
  ⟨3719804,3989727⟩,
  ⟨3719749,3989676⟩,
  ⟨3719693,3989624⟩,
  ⟨3719638,3989573⟩,
  ⟨3719583,3989522⟩,
  ⟨3719528,3989471⟩,
  ⟨3719473,3989420⟩,
  ⟨3719417,3989368⟩,
  ⟨3719362,3989317⟩,
  ⟨3719307,3989266⟩,
  ⟨3719252,3989215⟩,
  ⟨3719197,3989164⟩,
  ⟨3719141,3989113⟩,
  ⟨3719086,3989061⟩,
  ⟨3719031,3989010⟩,
  ⟨3718976,3988959⟩,
  ⟨3718921,3988908⟩,
  ⟨3718866,3988857⟩,
  ⟨3718811,3988806⟩
]

theorem screenA433200Block09248_09280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09248 screenA433200Boundary09280 screenA433200Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9248 screenA433200Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09280_09312 : List CellEndpoint := [
  ⟨3718755,3988754⟩,
  ⟨3718700,3988703⟩,
  ⟨3718645,3988652⟩,
  ⟨3718590,3988601⟩,
  ⟨3718535,3988550⟩,
  ⟨3718480,3988499⟩,
  ⟨3718425,3988448⟩,
  ⟨3718370,3988397⟩,
  ⟨3718315,3988346⟩,
  ⟨3718259,3988294⟩,
  ⟨3718204,3988243⟩,
  ⟨3718149,3988192⟩,
  ⟨3718094,3988141⟩,
  ⟨3718039,3988090⟩,
  ⟨3717984,3988039⟩,
  ⟨3717929,3987988⟩,
  ⟨3717874,3987937⟩,
  ⟨3717819,3987886⟩,
  ⟨3717764,3987835⟩,
  ⟨3717709,3987784⟩,
  ⟨3717654,3987733⟩,
  ⟨3717599,3987682⟩,
  ⟨3717544,3987631⟩,
  ⟨3717489,3987580⟩,
  ⟨3717434,3987529⟩,
  ⟨3717379,3987478⟩,
  ⟨3717324,3987427⟩,
  ⟨3717269,3987376⟩,
  ⟨3717214,3987325⟩,
  ⟨3717159,3987274⟩,
  ⟨3717103,3987223⟩,
  ⟨3717048,3987172⟩
]

theorem screenA433200Block09280_09312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09280 screenA433200Boundary09312 screenA433200Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9280 screenA433200Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09312_09344 : List CellEndpoint := [
  ⟨3716994,3987121⟩,
  ⟨3716939,3987070⟩,
  ⟨3716884,3987019⟩,
  ⟨3716829,3986968⟩,
  ⟨3716774,3986917⟩,
  ⟨3716719,3986866⟩,
  ⟨3716664,3986815⟩,
  ⟨3716609,3986764⟩,
  ⟨3716554,3986713⟩,
  ⟨3716499,3986662⟩,
  ⟨3716444,3986611⟩,
  ⟨3716389,3986560⟩,
  ⟨3716334,3986509⟩,
  ⟨3716279,3986458⟩,
  ⟨3716224,3986408⟩,
  ⟨3716169,3986357⟩,
  ⟨3716114,3986306⟩,
  ⟨3716059,3986255⟩,
  ⟨3716004,3986204⟩,
  ⟨3715950,3986153⟩,
  ⟨3715895,3986102⟩,
  ⟨3715840,3986051⟩,
  ⟨3715785,3986000⟩,
  ⟨3715730,3985950⟩,
  ⟨3715675,3985899⟩,
  ⟨3715620,3985848⟩,
  ⟨3715565,3985797⟩,
  ⟨3715511,3985746⟩,
  ⟨3715456,3985695⟩,
  ⟨3715401,3985645⟩,
  ⟨3715346,3985594⟩,
  ⟨3715291,3985543⟩
]

theorem screenA433200Block09312_09344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09312 screenA433200Boundary09344 screenA433200Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9312 screenA433200Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09344_09376 : List CellEndpoint := [
  ⟨3715236,3985492⟩,
  ⟨3715181,3985441⟩,
  ⟨3715127,3985390⟩,
  ⟨3715072,3985340⟩,
  ⟨3715017,3985289⟩,
  ⟨3714962,3985238⟩,
  ⟨3714907,3985187⟩,
  ⟨3714853,3985136⟩,
  ⟨3714798,3985086⟩,
  ⟨3714743,3985035⟩,
  ⟨3714688,3984984⟩,
  ⟨3714633,3984933⟩,
  ⟨3714579,3984883⟩,
  ⟨3714524,3984832⟩,
  ⟨3714469,3984781⟩,
  ⟨3714414,3984730⟩,
  ⟨3714360,3984680⟩,
  ⟨3714305,3984629⟩,
  ⟨3714250,3984578⟩,
  ⟨3714195,3984527⟩,
  ⟨3714141,3984477⟩,
  ⟨3714086,3984426⟩,
  ⟨3714031,3984375⟩,
  ⟨3713976,3984324⟩,
  ⟨3713922,3984274⟩,
  ⟨3713867,3984223⟩,
  ⟨3713812,3984172⟩,
  ⟨3713758,3984122⟩,
  ⟨3713703,3984071⟩,
  ⟨3713648,3984020⟩,
  ⟨3713593,3983970⟩,
  ⟨3713539,3983919⟩
]

theorem screenA433200Block09344_09376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09344 screenA433200Boundary09376 screenA433200Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9344 screenA433200Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09376_09408 : List CellEndpoint := [
  ⟨3713484,3983868⟩,
  ⟨3713429,3983818⟩,
  ⟨3713375,3983767⟩,
  ⟨3713320,3983716⟩,
  ⟨3713265,3983666⟩,
  ⟨3713211,3983615⟩,
  ⟨3713156,3983564⟩,
  ⟨3713101,3983514⟩,
  ⟨3713047,3983463⟩,
  ⟨3712992,3983413⟩,
  ⟨3712938,3983362⟩,
  ⟨3712883,3983311⟩,
  ⟨3712828,3983261⟩,
  ⟨3712774,3983210⟩,
  ⟨3712719,3983159⟩,
  ⟨3712665,3983109⟩,
  ⟨3712610,3983058⟩,
  ⟨3712555,3983008⟩,
  ⟨3712501,3982957⟩,
  ⟨3712446,3982907⟩,
  ⟨3712392,3982856⟩,
  ⟨3712337,3982805⟩,
  ⟨3712282,3982755⟩,
  ⟨3712228,3982704⟩,
  ⟨3712173,3982654⟩,
  ⟨3712119,3982603⟩,
  ⟨3712064,3982553⟩,
  ⟨3712010,3982502⟩,
  ⟨3711955,3982452⟩,
  ⟨3711901,3982401⟩,
  ⟨3711846,3982351⟩,
  ⟨3711792,3982300⟩
]

theorem screenA433200Block09376_09408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09376 screenA433200Boundary09408 screenA433200Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9376 screenA433200Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09408_09440 : List CellEndpoint := [
  ⟨3711737,3982249⟩,
  ⟨3711683,3982199⟩,
  ⟨3711628,3982148⟩,
  ⟨3711574,3982098⟩,
  ⟨3711519,3982047⟩,
  ⟨3711465,3981997⟩,
  ⟨3711410,3981947⟩,
  ⟨3711356,3981896⟩,
  ⟨3711301,3981846⟩,
  ⟨3711247,3981795⟩,
  ⟨3711192,3981745⟩,
  ⟨3711138,3981694⟩,
  ⟨3711083,3981644⟩,
  ⟨3711029,3981593⟩,
  ⟨3710974,3981543⟩,
  ⟨3710920,3981492⟩,
  ⟨3710865,3981442⟩,
  ⟨3710811,3981391⟩,
  ⟨3710756,3981341⟩,
  ⟨3710702,3981291⟩,
  ⟨3710648,3981240⟩,
  ⟨3710593,3981190⟩,
  ⟨3710539,3981139⟩,
  ⟨3710484,3981089⟩,
  ⟨3710430,3981039⟩,
  ⟨3710375,3980988⟩,
  ⟨3710321,3980938⟩,
  ⟨3710267,3980887⟩,
  ⟨3710212,3980837⟩,
  ⟨3710158,3980787⟩,
  ⟨3710103,3980736⟩,
  ⟨3710049,3980686⟩
]

theorem screenA433200Block09408_09440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09408 screenA433200Boundary09440 screenA433200Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9408 screenA433200Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09440_09472 : List CellEndpoint := [
  ⟨3709995,3980636⟩,
  ⟨3709940,3980585⟩,
  ⟨3709886,3980535⟩,
  ⟨3709832,3980485⟩,
  ⟨3709777,3980434⟩,
  ⟨3709723,3980384⟩,
  ⟨3709668,3980334⟩,
  ⟨3709614,3980283⟩,
  ⟨3709560,3980233⟩,
  ⟨3709505,3980183⟩,
  ⟨3709451,3980132⟩,
  ⟨3709397,3980082⟩,
  ⟨3709342,3980032⟩,
  ⟨3709288,3979981⟩,
  ⟨3709234,3979931⟩,
  ⟨3709179,3979881⟩,
  ⟨3709125,3979830⟩,
  ⟨3709071,3979780⟩,
  ⟨3709017,3979730⟩,
  ⟨3708962,3979680⟩,
  ⟨3708908,3979629⟩,
  ⟨3708854,3979579⟩,
  ⟨3708799,3979529⟩,
  ⟨3708745,3979479⟩,
  ⟨3708691,3979428⟩,
  ⟨3708637,3979378⟩,
  ⟨3708582,3979328⟩,
  ⟨3708528,3979278⟩,
  ⟨3708474,3979227⟩,
  ⟨3708420,3979177⟩,
  ⟨3708365,3979127⟩,
  ⟨3708311,3979077⟩
]

theorem screenA433200Block09440_09472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09440 screenA433200Boundary09472 screenA433200Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9440 screenA433200Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09472_09504 : List CellEndpoint := [
  ⟨3708257,3979027⟩,
  ⟨3708203,3978976⟩,
  ⟨3708148,3978926⟩,
  ⟨3708094,3978876⟩,
  ⟨3708040,3978826⟩,
  ⟨3707986,3978776⟩,
  ⟨3707932,3978725⟩,
  ⟨3707877,3978675⟩,
  ⟨3707823,3978625⟩,
  ⟨3707769,3978575⟩,
  ⟨3707715,3978525⟩,
  ⟨3707661,3978475⟩,
  ⟨3707607,3978424⟩,
  ⟨3707552,3978374⟩,
  ⟨3707498,3978324⟩,
  ⟨3707444,3978274⟩,
  ⟨3707390,3978224⟩,
  ⟨3707336,3978174⟩,
  ⟨3707282,3978124⟩,
  ⟨3707228,3978073⟩,
  ⟨3707173,3978023⟩,
  ⟨3707119,3977973⟩,
  ⟨3707065,3977923⟩,
  ⟨3707011,3977873⟩,
  ⟨3706957,3977823⟩,
  ⟨3706903,3977773⟩,
  ⟨3706849,3977723⟩,
  ⟨3706795,3977673⟩,
  ⟨3706741,3977623⟩,
  ⟨3706686,3977573⟩,
  ⟨3706632,3977522⟩,
  ⟨3706578,3977472⟩
]

theorem screenA433200Block09472_09504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09472 screenA433200Boundary09504 screenA433200Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9472 screenA433200Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09504_09536 : List CellEndpoint := [
  ⟨3706524,3977422⟩,
  ⟨3706470,3977372⟩,
  ⟨3706416,3977322⟩,
  ⟨3706362,3977272⟩,
  ⟨3706308,3977222⟩,
  ⟨3706254,3977172⟩,
  ⟨3706200,3977122⟩,
  ⟨3706146,3977072⟩,
  ⟨3706092,3977022⟩,
  ⟨3706038,3976972⟩,
  ⟨3705984,3976922⟩,
  ⟨3705930,3976872⟩,
  ⟨3705876,3976822⟩,
  ⟨3705822,3976772⟩,
  ⟨3705768,3976722⟩,
  ⟨3705714,3976672⟩,
  ⟨3705660,3976622⟩,
  ⟨3705606,3976572⟩,
  ⟨3705552,3976522⟩,
  ⟨3705498,3976472⟩,
  ⟨3705444,3976422⟩,
  ⟨3705390,3976372⟩,
  ⟨3705336,3976322⟩,
  ⟨3705282,3976272⟩,
  ⟨3705228,3976222⟩,
  ⟨3705174,3976172⟩,
  ⟨3705120,3976123⟩,
  ⟨3705066,3976073⟩,
  ⟨3705012,3976023⟩,
  ⟨3704958,3975973⟩,
  ⟨3704904,3975923⟩,
  ⟨3704850,3975873⟩
]

theorem screenA433200Block09504_09536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09504 screenA433200Boundary09536 screenA433200Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9504 screenA433200Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09536_09568 : List CellEndpoint := [
  ⟨3704797,3975823⟩,
  ⟨3704743,3975773⟩,
  ⟨3704689,3975723⟩,
  ⟨3704635,3975673⟩,
  ⟨3704581,3975623⟩,
  ⟨3704527,3975574⟩,
  ⟨3704473,3975524⟩,
  ⟨3704419,3975474⟩,
  ⟨3704365,3975424⟩,
  ⟨3704311,3975374⟩,
  ⟨3704257,3975324⟩,
  ⟨3704204,3975274⟩,
  ⟨3704150,3975224⟩,
  ⟨3704096,3975175⟩,
  ⟨3704042,3975125⟩,
  ⟨3703988,3975075⟩,
  ⟨3703934,3975025⟩,
  ⟨3703880,3974975⟩,
  ⟨3703826,3974925⟩,
  ⟨3703773,3974876⟩,
  ⟨3703719,3974826⟩,
  ⟨3703665,3974776⟩,
  ⟨3703611,3974726⟩,
  ⟨3703557,3974676⟩,
  ⟨3703503,3974627⟩,
  ⟨3703450,3974577⟩,
  ⟨3703396,3974527⟩,
  ⟨3703342,3974477⟩,
  ⟨3703288,3974427⟩,
  ⟨3703234,3974378⟩,
  ⟨3703181,3974328⟩,
  ⟨3703127,3974278⟩
]

theorem screenA433200Block09536_09568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09536 screenA433200Boundary09568 screenA433200Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9536 screenA433200Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09568_09600 : List CellEndpoint := [
  ⟨3703073,3974228⟩,
  ⟨3703019,3974179⟩,
  ⟨3702965,3974129⟩,
  ⟨3702912,3974079⟩,
  ⟨3702858,3974029⟩,
  ⟨3702804,3973980⟩,
  ⟨3702750,3973930⟩,
  ⟨3702697,3973880⟩,
  ⟨3702643,3973830⟩,
  ⟨3702589,3973781⟩,
  ⟨3702535,3973731⟩,
  ⟨3702482,3973681⟩,
  ⟨3702428,3973632⟩,
  ⟨3702374,3973582⟩,
  ⟨3702321,3973532⟩,
  ⟨3702267,3973483⟩,
  ⟨3702213,3973433⟩,
  ⟨3702159,3973383⟩,
  ⟨3702106,3973334⟩,
  ⟨3702052,3973284⟩,
  ⟨3701998,3973234⟩,
  ⟨3701945,3973185⟩,
  ⟨3701891,3973135⟩,
  ⟨3701837,3973085⟩,
  ⟨3701784,3973036⟩,
  ⟨3701730,3972986⟩,
  ⟨3701676,3972936⟩,
  ⟨3701623,3972887⟩,
  ⟨3701569,3972837⟩,
  ⟨3701515,3972787⟩,
  ⟨3701462,3972738⟩,
  ⟨3701408,3972688⟩
]

theorem screenA433200Block09568_09600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09568 screenA433200Boundary09600 screenA433200Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9568 screenA433200Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09600_09632 : List CellEndpoint := [
  ⟨3701354,3972639⟩,
  ⟨3701301,3972589⟩,
  ⟨3701247,3972539⟩,
  ⟨3701194,3972490⟩,
  ⟨3701140,3972440⟩,
  ⟨3701086,3972391⟩,
  ⟨3701033,3972341⟩,
  ⟨3700979,3972291⟩,
  ⟨3700925,3972242⟩,
  ⟨3700872,3972192⟩,
  ⟨3700818,3972143⟩,
  ⟨3700765,3972093⟩,
  ⟨3700711,3972044⟩,
  ⟨3700658,3971994⟩,
  ⟨3700604,3971944⟩,
  ⟨3700550,3971895⟩,
  ⟨3700497,3971845⟩,
  ⟨3700443,3971796⟩,
  ⟨3700390,3971746⟩,
  ⟨3700336,3971697⟩,
  ⟨3700283,3971647⟩,
  ⟨3700229,3971598⟩,
  ⟨3700176,3971548⟩,
  ⟨3700122,3971499⟩,
  ⟨3700069,3971449⟩,
  ⟨3700015,3971400⟩,
  ⟨3699962,3971350⟩,
  ⟨3699908,3971301⟩,
  ⟨3699855,3971251⟩,
  ⟨3699801,3971202⟩,
  ⟨3699748,3971152⟩,
  ⟨3699694,3971103⟩
]

theorem screenA433200Block09600_09632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09600 screenA433200Boundary09632 screenA433200Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9600 screenA433200Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09632_09664 : List CellEndpoint := [
  ⟨3699641,3971053⟩,
  ⟨3699587,3971004⟩,
  ⟨3699534,3970955⟩,
  ⟨3699480,3970905⟩,
  ⟨3699427,3970856⟩,
  ⟨3699373,3970806⟩,
  ⟨3699320,3970757⟩,
  ⟨3699266,3970707⟩,
  ⟨3699213,3970658⟩,
  ⟨3699160,3970608⟩,
  ⟨3699106,3970559⟩,
  ⟨3699053,3970510⟩,
  ⟨3698999,3970460⟩,
  ⟨3698946,3970411⟩,
  ⟨3698892,3970361⟩,
  ⟨3698839,3970312⟩,
  ⟨3698786,3970263⟩,
  ⟨3698732,3970213⟩,
  ⟨3698679,3970164⟩,
  ⟨3698625,3970114⟩,
  ⟨3698572,3970065⟩,
  ⟨3698518,3970016⟩,
  ⟨3698465,3969966⟩,
  ⟨3698412,3969917⟩,
  ⟨3698358,3969868⟩,
  ⟨3698305,3969818⟩,
  ⟨3698252,3969769⟩,
  ⟨3698198,3969720⟩,
  ⟨3698145,3969670⟩,
  ⟨3698091,3969621⟩,
  ⟨3698038,3969572⟩,
  ⟨3697985,3969522⟩
]

theorem screenA433200Block09632_09664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09632 screenA433200Boundary09664 screenA433200Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9632 screenA433200Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09664_09696 : List CellEndpoint := [
  ⟨3697931,3969473⟩,
  ⟨3697878,3969424⟩,
  ⟨3697825,3969374⟩,
  ⟨3697771,3969325⟩,
  ⟨3697718,3969276⟩,
  ⟨3697665,3969226⟩,
  ⟨3697611,3969177⟩,
  ⟨3697558,3969128⟩,
  ⟨3697505,3969079⟩,
  ⟨3697451,3969029⟩,
  ⟨3697398,3968980⟩,
  ⟨3697345,3968931⟩,
  ⟨3697292,3968882⟩,
  ⟨3697238,3968832⟩,
  ⟨3697185,3968783⟩,
  ⟨3697132,3968734⟩,
  ⟨3697078,3968685⟩,
  ⟨3697025,3968635⟩,
  ⟨3696972,3968586⟩,
  ⟨3696919,3968537⟩,
  ⟨3696865,3968488⟩,
  ⟨3696812,3968438⟩,
  ⟨3696759,3968389⟩,
  ⟨3696706,3968340⟩,
  ⟨3696652,3968291⟩,
  ⟨3696599,3968242⟩,
  ⟨3696546,3968192⟩,
  ⟨3696493,3968143⟩,
  ⟨3696439,3968094⟩,
  ⟨3696386,3968045⟩,
  ⟨3696333,3967996⟩,
  ⟨3696280,3967946⟩
]

theorem screenA433200Block09664_09696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09664 screenA433200Boundary09696 screenA433200Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9664 screenA433200Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09696_09728 : List CellEndpoint := [
  ⟨3696227,3967897⟩,
  ⟨3696173,3967848⟩,
  ⟨3696120,3967799⟩,
  ⟨3696067,3967750⟩,
  ⟨3696014,3967701⟩,
  ⟨3695961,3967651⟩,
  ⟨3695908,3967602⟩,
  ⟨3695854,3967553⟩,
  ⟨3695801,3967504⟩,
  ⟨3695748,3967455⟩,
  ⟨3695695,3967406⟩,
  ⟨3695642,3967357⟩,
  ⟨3695589,3967307⟩,
  ⟨3695535,3967258⟩,
  ⟨3695482,3967209⟩,
  ⟨3695429,3967160⟩,
  ⟨3695376,3967111⟩,
  ⟨3695323,3967062⟩,
  ⟨3695270,3967013⟩,
  ⟨3695217,3966964⟩,
  ⟨3695164,3966915⟩,
  ⟨3695110,3966866⟩,
  ⟨3695057,3966817⟩,
  ⟨3695004,3966767⟩,
  ⟨3694951,3966718⟩,
  ⟨3694898,3966669⟩,
  ⟨3694845,3966620⟩,
  ⟨3694792,3966571⟩,
  ⟨3694739,3966522⟩,
  ⟨3694686,3966473⟩,
  ⟨3694633,3966424⟩,
  ⟨3694580,3966375⟩
]

theorem screenA433200Block09696_09728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09696 screenA433200Boundary09728 screenA433200Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9696 screenA433200Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09216_09280 : List CellEndpoint := screenA433200Rows09216_09248++screenA433200Rows09248_09280
theorem screenA433200Block09216_09280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary09280 screenA433200Rows09216_09280 :=
  screenA433200Block09216_09248.append screenA433200Block09248_09280

def screenA433200Rows09280_09344 : List CellEndpoint := screenA433200Rows09280_09312++screenA433200Rows09312_09344
theorem screenA433200Block09280_09344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09280 screenA433200Boundary09344 screenA433200Rows09280_09344 :=
  screenA433200Block09280_09312.append screenA433200Block09312_09344

def screenA433200Rows09216_09344 : List CellEndpoint := screenA433200Rows09216_09280++screenA433200Rows09280_09344
theorem screenA433200Block09216_09344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary09344 screenA433200Rows09216_09344 :=
  screenA433200Block09216_09280.append screenA433200Block09280_09344

def screenA433200Rows09344_09408 : List CellEndpoint := screenA433200Rows09344_09376++screenA433200Rows09376_09408
theorem screenA433200Block09344_09408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09344 screenA433200Boundary09408 screenA433200Rows09344_09408 :=
  screenA433200Block09344_09376.append screenA433200Block09376_09408

def screenA433200Rows09408_09472 : List CellEndpoint := screenA433200Rows09408_09440++screenA433200Rows09440_09472
theorem screenA433200Block09408_09472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09408 screenA433200Boundary09472 screenA433200Rows09408_09472 :=
  screenA433200Block09408_09440.append screenA433200Block09440_09472

def screenA433200Rows09344_09472 : List CellEndpoint := screenA433200Rows09344_09408++screenA433200Rows09408_09472
theorem screenA433200Block09344_09472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09344 screenA433200Boundary09472 screenA433200Rows09344_09472 :=
  screenA433200Block09344_09408.append screenA433200Block09408_09472

def screenA433200Rows09216_09472 : List CellEndpoint := screenA433200Rows09216_09344++screenA433200Rows09344_09472
theorem screenA433200Block09216_09472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary09472 screenA433200Rows09216_09472 :=
  screenA433200Block09216_09344.append screenA433200Block09344_09472

def screenA433200Rows09472_09536 : List CellEndpoint := screenA433200Rows09472_09504++screenA433200Rows09504_09536
theorem screenA433200Block09472_09536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09472 screenA433200Boundary09536 screenA433200Rows09472_09536 :=
  screenA433200Block09472_09504.append screenA433200Block09504_09536

def screenA433200Rows09536_09600 : List CellEndpoint := screenA433200Rows09536_09568++screenA433200Rows09568_09600
theorem screenA433200Block09536_09600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09536 screenA433200Boundary09600 screenA433200Rows09536_09600 :=
  screenA433200Block09536_09568.append screenA433200Block09568_09600

def screenA433200Rows09472_09600 : List CellEndpoint := screenA433200Rows09472_09536++screenA433200Rows09536_09600
theorem screenA433200Block09472_09600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09472 screenA433200Boundary09600 screenA433200Rows09472_09600 :=
  screenA433200Block09472_09536.append screenA433200Block09536_09600

def screenA433200Rows09600_09664 : List CellEndpoint := screenA433200Rows09600_09632++screenA433200Rows09632_09664
theorem screenA433200Block09600_09664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09600 screenA433200Boundary09664 screenA433200Rows09600_09664 :=
  screenA433200Block09600_09632.append screenA433200Block09632_09664

def screenA433200Rows09664_09728 : List CellEndpoint := screenA433200Rows09664_09696++screenA433200Rows09696_09728
theorem screenA433200Block09664_09728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09664 screenA433200Boundary09728 screenA433200Rows09664_09728 :=
  screenA433200Block09664_09696.append screenA433200Block09696_09728

def screenA433200Rows09600_09728 : List CellEndpoint := screenA433200Rows09600_09664++screenA433200Rows09664_09728
theorem screenA433200Block09600_09728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09600 screenA433200Boundary09728 screenA433200Rows09600_09728 :=
  screenA433200Block09600_09664.append screenA433200Block09664_09728

def screenA433200Rows09472_09728 : List CellEndpoint := screenA433200Rows09472_09600++screenA433200Rows09600_09728
theorem screenA433200Block09472_09728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09472 screenA433200Boundary09728 screenA433200Rows09472_09728 :=
  screenA433200Block09472_09600.append screenA433200Block09600_09728

def screenA433200Rows09216_09728 : List CellEndpoint := screenA433200Rows09216_09472++screenA433200Rows09472_09728
theorem screenA433200Block09216_09728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary09728 screenA433200Rows09216_09728 :=
  screenA433200Block09216_09472.append screenA433200Block09472_09728

end V8.RealModel.ScreenGrid
