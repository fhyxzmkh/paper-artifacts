import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows05120_05152 : List CellEndpoint := [
  ⟨3656231,3929115⟩,
  ⟨3656131,3929021⟩,
  ⟨3656030,3928927⟩,
  ⟨3655930,3928833⟩,
  ⟨3655830,3928740⟩,
  ⟨3655730,3928646⟩,
  ⟨3655630,3928552⟩,
  ⟨3655529,3928458⟩,
  ⟨3655429,3928364⟩,
  ⟨3655329,3928270⟩,
  ⟨3655229,3928177⟩,
  ⟨3655129,3928083⟩,
  ⟨3655029,3927989⟩,
  ⟨3654929,3927895⟩,
  ⟨3654829,3927802⟩,
  ⟨3654729,3927708⟩,
  ⟨3654629,3927614⟩,
  ⟨3654529,3927521⟩,
  ⟨3654429,3927427⟩,
  ⟨3654329,3927333⟩,
  ⟨3654229,3927240⟩,
  ⟨3654129,3927146⟩,
  ⟨3654029,3927052⟩,
  ⟨3653929,3926959⟩,
  ⟨3653830,3926865⟩,
  ⟨3653730,3926772⟩,
  ⟨3653630,3926678⟩,
  ⟨3653530,3926585⟩,
  ⟨3653430,3926491⟩,
  ⟨3653330,3926398⟩,
  ⟨3653231,3926304⟩,
  ⟨3653131,3926211⟩
]

theorem screenA111900Block05120_05152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05120 screenA111900Boundary05152 screenA111900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5120 screenA111900Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05152_05184 : List CellEndpoint := [
  ⟨3653031,3926117⟩,
  ⟨3652932,3926024⟩,
  ⟨3652832,3925931⟩,
  ⟨3652732,3925837⟩,
  ⟨3652633,3925744⟩,
  ⟨3652533,3925650⟩,
  ⟨3652433,3925557⟩,
  ⟨3652334,3925464⟩,
  ⟨3652234,3925370⟩,
  ⟨3652134,3925277⟩,
  ⟨3652035,3925184⟩,
  ⟨3651935,3925091⟩,
  ⟨3651836,3924997⟩,
  ⟨3651736,3924904⟩,
  ⟨3651637,3924811⟩,
  ⟨3651537,3924718⟩,
  ⟨3651438,3924625⟩,
  ⟨3651338,3924531⟩,
  ⟨3651239,3924438⟩,
  ⟨3651140,3924345⟩,
  ⟨3651040,3924252⟩,
  ⟨3650941,3924159⟩,
  ⟨3650841,3924066⟩,
  ⟨3650742,3923973⟩,
  ⟨3650643,3923880⟩,
  ⟨3650543,3923787⟩,
  ⟨3650444,3923694⟩,
  ⟨3650345,3923601⟩,
  ⟨3650246,3923508⟩,
  ⟨3650146,3923415⟩,
  ⟨3650047,3923322⟩,
  ⟨3649948,3923229⟩
]

theorem screenA111900Block05152_05184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05152 screenA111900Boundary05184 screenA111900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5152 screenA111900Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05184_05216 : List CellEndpoint := [
  ⟨3649849,3923136⟩,
  ⟨3649750,3923043⟩,
  ⟨3649650,3922950⟩,
  ⟨3649551,3922857⟩,
  ⟨3649452,3922764⟩,
  ⟨3649353,3922672⟩,
  ⟨3649254,3922579⟩,
  ⟨3649155,3922486⟩,
  ⟨3649056,3922393⟩,
  ⟨3648957,3922300⟩,
  ⟨3648858,3922208⟩,
  ⟨3648759,3922115⟩,
  ⟨3648660,3922022⟩,
  ⟨3648561,3921929⟩,
  ⟨3648462,3921837⟩,
  ⟨3648363,3921744⟩,
  ⟨3648264,3921651⟩,
  ⟨3648165,3921559⟩,
  ⟨3648066,3921466⟩,
  ⟨3647967,3921374⟩,
  ⟨3647868,3921281⟩,
  ⟨3647769,3921188⟩,
  ⟨3647671,3921096⟩,
  ⟨3647572,3921003⟩,
  ⟨3647473,3920911⟩,
  ⟨3647374,3920818⟩,
  ⟨3647275,3920726⟩,
  ⟨3647177,3920633⟩,
  ⟨3647078,3920541⟩,
  ⟨3646979,3920448⟩,
  ⟨3646881,3920356⟩,
  ⟨3646782,3920263⟩
]

theorem screenA111900Block05184_05216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05184 screenA111900Boundary05216 screenA111900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5184 screenA111900Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05216_05248 : List CellEndpoint := [
  ⟨3646683,3920171⟩,
  ⟨3646585,3920079⟩,
  ⟨3646486,3919986⟩,
  ⟨3646387,3919894⟩,
  ⟨3646289,3919801⟩,
  ⟨3646190,3919709⟩,
  ⟨3646092,3919617⟩,
  ⟨3645993,3919525⟩,
  ⟨3645895,3919432⟩,
  ⟨3645796,3919340⟩,
  ⟨3645698,3919248⟩,
  ⟨3645599,3919155⟩,
  ⟨3645501,3919063⟩,
  ⟨3645402,3918971⟩,
  ⟨3645304,3918879⟩,
  ⟨3645205,3918787⟩,
  ⟨3645107,3918695⟩,
  ⟨3645008,3918602⟩,
  ⟨3644910,3918510⟩,
  ⟨3644812,3918418⟩,
  ⟨3644713,3918326⟩,
  ⟨3644615,3918234⟩,
  ⟨3644517,3918142⟩,
  ⟨3644419,3918050⟩,
  ⟨3644320,3917958⟩,
  ⟨3644222,3917866⟩,
  ⟨3644124,3917774⟩,
  ⟨3644026,3917682⟩,
  ⟨3643927,3917590⟩,
  ⟨3643829,3917498⟩,
  ⟨3643731,3917406⟩,
  ⟨3643633,3917314⟩
]

theorem screenA111900Block05216_05248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05216 screenA111900Boundary05248 screenA111900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5216 screenA111900Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05248_05280 : List CellEndpoint := [
  ⟨3643535,3917222⟩,
  ⟨3643437,3917130⟩,
  ⟨3643338,3917038⟩,
  ⟨3643240,3916946⟩,
  ⟨3643142,3916855⟩,
  ⟨3643044,3916763⟩,
  ⟨3642946,3916671⟩,
  ⟨3642848,3916579⟩,
  ⟨3642750,3916487⟩,
  ⟨3642652,3916396⟩,
  ⟨3642554,3916304⟩,
  ⟨3642456,3916212⟩,
  ⟨3642358,3916120⟩,
  ⟨3642260,3916029⟩,
  ⟨3642162,3915937⟩,
  ⟨3642065,3915845⟩,
  ⟨3641967,3915754⟩,
  ⟨3641869,3915662⟩,
  ⟨3641771,3915570⟩,
  ⟨3641673,3915479⟩,
  ⟨3641575,3915387⟩,
  ⟨3641477,3915296⟩,
  ⟨3641380,3915204⟩,
  ⟨3641282,3915112⟩,
  ⟨3641184,3915021⟩,
  ⟨3641086,3914929⟩,
  ⟨3640989,3914838⟩,
  ⟨3640891,3914746⟩,
  ⟨3640793,3914655⟩,
  ⟨3640696,3914563⟩,
  ⟨3640598,3914472⟩,
  ⟨3640500,3914381⟩
]

theorem screenA111900Block05248_05280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05248 screenA111900Boundary05280 screenA111900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5248 screenA111900Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05280_05312 : List CellEndpoint := [
  ⟨3640403,3914289⟩,
  ⟨3640305,3914198⟩,
  ⟨3640207,3914106⟩,
  ⟨3640110,3914015⟩,
  ⟨3640012,3913924⟩,
  ⟨3639915,3913832⟩,
  ⟨3639817,3913741⟩,
  ⟨3639720,3913650⟩,
  ⟨3639622,3913558⟩,
  ⟨3639525,3913467⟩,
  ⟨3639427,3913376⟩,
  ⟨3639330,3913285⟩,
  ⟨3639232,3913193⟩,
  ⟨3639135,3913102⟩,
  ⟨3639038,3913011⟩,
  ⟨3638940,3912920⟩,
  ⟨3638843,3912829⟩,
  ⟨3638745,3912737⟩,
  ⟨3638648,3912646⟩,
  ⟨3638551,3912555⟩,
  ⟨3638453,3912464⟩,
  ⟨3638356,3912373⟩,
  ⟨3638259,3912282⟩,
  ⟨3638162,3912191⟩,
  ⟨3638064,3912100⟩,
  ⟨3637967,3912009⟩,
  ⟨3637870,3911918⟩,
  ⟨3637773,3911827⟩,
  ⟨3637676,3911736⟩,
  ⟨3637578,3911645⟩,
  ⟨3637481,3911554⟩,
  ⟨3637384,3911463⟩
]

theorem screenA111900Block05280_05312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05280 screenA111900Boundary05312 screenA111900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5280 screenA111900Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05312_05344 : List CellEndpoint := [
  ⟨3637287,3911372⟩,
  ⟨3637190,3911281⟩,
  ⟨3637093,3911190⟩,
  ⟨3636996,3911099⟩,
  ⟨3636899,3911008⟩,
  ⟨3636802,3910918⟩,
  ⟨3636705,3910827⟩,
  ⟨3636608,3910736⟩,
  ⟨3636511,3910645⟩,
  ⟨3636414,3910554⟩,
  ⟨3636317,3910464⟩,
  ⟨3636220,3910373⟩,
  ⟨3636123,3910282⟩,
  ⟨3636026,3910191⟩,
  ⟨3635929,3910101⟩,
  ⟨3635832,3910010⟩,
  ⟨3635735,3909919⟩,
  ⟨3635638,3909829⟩,
  ⟨3635542,3909738⟩,
  ⟨3635445,3909647⟩,
  ⟨3635348,3909557⟩,
  ⟨3635251,3909466⟩,
  ⟨3635154,3909375⟩,
  ⟨3635058,3909285⟩,
  ⟨3634961,3909194⟩,
  ⟨3634864,3909104⟩,
  ⟨3634768,3909013⟩,
  ⟨3634671,3908923⟩,
  ⟨3634574,3908832⟩,
  ⟨3634478,3908742⟩,
  ⟨3634381,3908651⟩,
  ⟨3634284,3908561⟩
]

theorem screenA111900Block05312_05344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05312 screenA111900Boundary05344 screenA111900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5312 screenA111900Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05344_05376 : List CellEndpoint := [
  ⟨3634188,3908470⟩,
  ⟨3634091,3908380⟩,
  ⟨3633994,3908290⟩,
  ⟨3633898,3908199⟩,
  ⟨3633801,3908109⟩,
  ⟨3633705,3908018⟩,
  ⟨3633608,3907928⟩,
  ⟨3633512,3907838⟩,
  ⟨3633415,3907747⟩,
  ⟨3633319,3907657⟩,
  ⟨3633222,3907567⟩,
  ⟨3633126,3907477⟩,
  ⟨3633030,3907386⟩,
  ⟨3632933,3907296⟩,
  ⟨3632837,3907206⟩,
  ⟨3632740,3907116⟩,
  ⟨3632644,3907025⟩,
  ⟨3632548,3906935⟩,
  ⟨3632451,3906845⟩,
  ⟨3632355,3906755⟩,
  ⟨3632259,3906665⟩,
  ⟨3632162,3906575⟩,
  ⟨3632066,3906484⟩,
  ⟨3631970,3906394⟩,
  ⟨3631874,3906304⟩,
  ⟨3631777,3906214⟩,
  ⟨3631681,3906124⟩,
  ⟨3631585,3906034⟩,
  ⟨3631489,3905944⟩,
  ⟨3631393,3905854⟩,
  ⟨3631297,3905764⟩,
  ⟨3631200,3905674⟩
]

theorem screenA111900Block05344_05376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05344 screenA111900Boundary05376 screenA111900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5344 screenA111900Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05376_05408 : List CellEndpoint := [
  ⟨3631104,3905584⟩,
  ⟨3631008,3905494⟩,
  ⟨3630912,3905404⟩,
  ⟨3630816,3905314⟩,
  ⟨3630720,3905224⟩,
  ⟨3630624,3905135⟩,
  ⟨3630528,3905045⟩,
  ⟨3630432,3904955⟩,
  ⟨3630336,3904865⟩,
  ⟨3630240,3904775⟩,
  ⟨3630144,3904685⟩,
  ⟨3630048,3904596⟩,
  ⟨3629952,3904506⟩,
  ⟨3629856,3904416⟩,
  ⟨3629760,3904326⟩,
  ⟨3629664,3904237⟩,
  ⟨3629569,3904147⟩,
  ⟨3629473,3904057⟩,
  ⟨3629377,3903967⟩,
  ⟨3629281,3903878⟩,
  ⟨3629185,3903788⟩,
  ⟨3629089,3903698⟩,
  ⟨3628994,3903609⟩,
  ⟨3628898,3903519⟩,
  ⟨3628802,3903430⟩,
  ⟨3628706,3903340⟩,
  ⟨3628611,3903250⟩,
  ⟨3628515,3903161⟩,
  ⟨3628419,3903071⟩,
  ⟨3628324,3902982⟩,
  ⟨3628228,3902892⟩,
  ⟨3628132,3902803⟩
]

theorem screenA111900Block05376_05408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05376 screenA111900Boundary05408 screenA111900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5376 screenA111900Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05408_05440 : List CellEndpoint := [
  ⟨3628037,3902713⟩,
  ⟨3627941,3902624⟩,
  ⟨3627846,3902534⟩,
  ⟨3627750,3902445⟩,
  ⟨3627654,3902355⟩,
  ⟨3627559,3902266⟩,
  ⟨3627463,3902177⟩,
  ⟨3627368,3902087⟩,
  ⟨3627272,3901998⟩,
  ⟨3627177,3901908⟩,
  ⟨3627081,3901819⟩,
  ⟨3626986,3901730⟩,
  ⟨3626890,3901640⟩,
  ⟨3626795,3901551⟩,
  ⟨3626700,3901462⟩,
  ⟨3626604,3901373⟩,
  ⟨3626509,3901283⟩,
  ⟨3626414,3901194⟩,
  ⟨3626318,3901105⟩,
  ⟨3626223,3901016⟩,
  ⟨3626128,3900927⟩,
  ⟨3626032,3900837⟩,
  ⟨3625937,3900748⟩,
  ⟨3625842,3900659⟩,
  ⟨3625746,3900570⟩,
  ⟨3625651,3900481⟩,
  ⟨3625556,3900392⟩,
  ⟨3625461,3900303⟩,
  ⟨3625366,3900213⟩,
  ⟨3625270,3900124⟩,
  ⟨3625175,3900035⟩,
  ⟨3625080,3899946⟩
]

theorem screenA111900Block05408_05440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05408 screenA111900Boundary05440 screenA111900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5408 screenA111900Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05440_05472 : List CellEndpoint := [
  ⟨3624985,3899857⟩,
  ⟨3624890,3899768⟩,
  ⟨3624795,3899679⟩,
  ⟨3624700,3899590⟩,
  ⟨3624605,3899501⟩,
  ⟨3624510,3899412⟩,
  ⟨3624414,3899323⟩,
  ⟨3624319,3899235⟩,
  ⟨3624224,3899146⟩,
  ⟨3624129,3899057⟩,
  ⟨3624034,3898968⟩,
  ⟨3623939,3898879⟩,
  ⟨3623845,3898790⟩,
  ⟨3623750,3898701⟩,
  ⟨3623655,3898613⟩,
  ⟨3623560,3898524⟩,
  ⟨3623465,3898435⟩,
  ⟨3623370,3898346⟩,
  ⟨3623275,3898257⟩,
  ⟨3623180,3898169⟩,
  ⟨3623085,3898080⟩,
  ⟨3622991,3897991⟩,
  ⟨3622896,3897902⟩,
  ⟨3622801,3897814⟩,
  ⟨3622706,3897725⟩,
  ⟨3622612,3897636⟩,
  ⟨3622517,3897548⟩,
  ⟨3622422,3897459⟩,
  ⟨3622327,3897371⟩,
  ⟨3622233,3897282⟩,
  ⟨3622138,3897193⟩,
  ⟨3622043,3897105⟩
]

theorem screenA111900Block05440_05472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05440 screenA111900Boundary05472 screenA111900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5440 screenA111900Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05472_05504 : List CellEndpoint := [
  ⟨3621949,3897016⟩,
  ⟨3621854,3896928⟩,
  ⟨3621759,3896839⟩,
  ⟨3621665,3896751⟩,
  ⟨3621570,3896662⟩,
  ⟨3621476,3896574⟩,
  ⟨3621381,3896485⟩,
  ⟨3621286,3896397⟩,
  ⟨3621192,3896308⟩,
  ⟨3621097,3896220⟩,
  ⟨3621003,3896131⟩,
  ⟨3620908,3896043⟩,
  ⟨3620814,3895955⟩,
  ⟨3620719,3895866⟩,
  ⟨3620625,3895778⟩,
  ⟨3620531,3895690⟩,
  ⟨3620436,3895601⟩,
  ⟨3620342,3895513⟩,
  ⟨3620247,3895425⟩,
  ⟨3620153,3895336⟩,
  ⟨3620059,3895248⟩,
  ⟨3619964,3895160⟩,
  ⟨3619870,3895072⟩,
  ⟨3619776,3894983⟩,
  ⟨3619681,3894895⟩,
  ⟨3619587,3894807⟩,
  ⟨3619493,3894719⟩,
  ⟨3619399,3894631⟩,
  ⟨3619304,3894542⟩,
  ⟨3619210,3894454⟩,
  ⟨3619116,3894366⟩,
  ⟨3619022,3894278⟩
]

theorem screenA111900Block05472_05504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05472 screenA111900Boundary05504 screenA111900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5472 screenA111900Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05504_05536 : List CellEndpoint := [
  ⟨3618928,3894190⟩,
  ⟨3618833,3894102⟩,
  ⟨3618739,3894014⟩,
  ⟨3618645,3893926⟩,
  ⟨3618551,3893838⟩,
  ⟨3618457,3893750⟩,
  ⟨3618363,3893662⟩,
  ⟨3618269,3893574⟩,
  ⟨3618175,3893486⟩,
  ⟨3618081,3893398⟩,
  ⟨3617987,3893310⟩,
  ⟨3617893,3893222⟩,
  ⟨3617799,3893134⟩,
  ⟨3617705,3893046⟩,
  ⟨3617611,3892958⟩,
  ⟨3617517,3892870⟩,
  ⟨3617423,3892782⟩,
  ⟨3617329,3892694⟩,
  ⟨3617235,3892607⟩,
  ⟨3617141,3892519⟩,
  ⟨3617047,3892431⟩,
  ⟨3616953,3892343⟩,
  ⟨3616859,3892255⟩,
  ⟨3616766,3892168⟩,
  ⟨3616672,3892080⟩,
  ⟨3616578,3891992⟩,
  ⟨3616484,3891904⟩,
  ⟨3616390,3891817⟩,
  ⟨3616297,3891729⟩,
  ⟨3616203,3891641⟩,
  ⟨3616109,3891554⟩,
  ⟨3616015,3891466⟩
]

theorem screenA111900Block05504_05536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05504 screenA111900Boundary05536 screenA111900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5504 screenA111900Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05536_05568 : List CellEndpoint := [
  ⟨3615922,3891378⟩,
  ⟨3615828,3891291⟩,
  ⟨3615734,3891203⟩,
  ⟨3615641,3891115⟩,
  ⟨3615547,3891028⟩,
  ⟨3615453,3890940⟩,
  ⟨3615360,3890853⟩,
  ⟨3615266,3890765⟩,
  ⟨3615173,3890678⟩,
  ⟨3615079,3890590⟩,
  ⟨3614985,3890503⟩,
  ⟨3614892,3890415⟩,
  ⟨3614798,3890328⟩,
  ⟨3614705,3890240⟩,
  ⟨3614611,3890153⟩,
  ⟨3614518,3890065⟩,
  ⟨3614424,3889978⟩,
  ⟨3614331,3889890⟩,
  ⟨3614237,3889803⟩,
  ⟨3614144,3889716⟩,
  ⟨3614051,3889628⟩,
  ⟨3613957,3889541⟩,
  ⟨3613864,3889453⟩,
  ⟨3613770,3889366⟩,
  ⟨3613677,3889279⟩,
  ⟨3613584,3889192⟩,
  ⟨3613490,3889104⟩,
  ⟨3613397,3889017⟩,
  ⟨3613304,3888930⟩,
  ⟨3613210,3888843⟩,
  ⟨3613117,3888755⟩,
  ⟨3613024,3888668⟩
]

theorem screenA111900Block05536_05568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05536 screenA111900Boundary05568 screenA111900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5536 screenA111900Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05568_05600 : List CellEndpoint := [
  ⟨3612931,3888581⟩,
  ⟨3612838,3888494⟩,
  ⟨3612744,3888407⟩,
  ⟨3612651,3888319⟩,
  ⟨3612558,3888232⟩,
  ⟨3612465,3888145⟩,
  ⟨3612372,3888058⟩,
  ⟨3612278,3887971⟩,
  ⟨3612185,3887884⟩,
  ⟨3612092,3887797⟩,
  ⟨3611999,3887710⟩,
  ⟨3611906,3887623⟩,
  ⟨3611813,3887536⟩,
  ⟨3611720,3887449⟩,
  ⟨3611627,3887362⟩,
  ⟨3611534,3887275⟩,
  ⟨3611441,3887188⟩,
  ⟨3611348,3887101⟩,
  ⟨3611255,3887014⟩,
  ⟨3611162,3886927⟩,
  ⟨3611069,3886840⟩,
  ⟨3610976,3886753⟩,
  ⟨3610883,3886666⟩,
  ⟨3610790,3886579⟩,
  ⟨3610697,3886492⟩,
  ⟨3610604,3886405⟩,
  ⟨3610512,3886319⟩,
  ⟨3610419,3886232⟩,
  ⟨3610326,3886145⟩,
  ⟨3610233,3886058⟩,
  ⟨3610140,3885971⟩,
  ⟨3610047,3885885⟩
]

theorem screenA111900Block05568_05600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05568 screenA111900Boundary05600 screenA111900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5568 screenA111900Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05600_05632 : List CellEndpoint := [
  ⟨3609955,3885798⟩,
  ⟨3609862,3885711⟩,
  ⟨3609769,3885624⟩,
  ⟨3609676,3885538⟩,
  ⟨3609584,3885451⟩,
  ⟨3609491,3885364⟩,
  ⟨3609398,3885277⟩,
  ⟨3609306,3885191⟩,
  ⟨3609213,3885104⟩,
  ⟨3609120,3885018⟩,
  ⟨3609028,3884931⟩,
  ⟨3608935,3884844⟩,
  ⟨3608842,3884758⟩,
  ⟨3608750,3884671⟩,
  ⟨3608657,3884585⟩,
  ⟨3608565,3884498⟩,
  ⟨3608472,3884411⟩,
  ⟨3608379,3884325⟩,
  ⟨3608287,3884238⟩,
  ⟨3608194,3884152⟩,
  ⟨3608102,3884065⟩,
  ⟨3608009,3883979⟩,
  ⟨3607917,3883893⟩,
  ⟨3607825,3883806⟩,
  ⟨3607732,3883720⟩,
  ⟨3607640,3883633⟩,
  ⟨3607547,3883547⟩,
  ⟨3607455,3883460⟩,
  ⟨3607363,3883374⟩,
  ⟨3607270,3883288⟩,
  ⟨3607178,3883201⟩,
  ⟨3607085,3883115⟩
]

theorem screenA111900Block05600_05632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05600 screenA111900Boundary05632 screenA111900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5600 screenA111900Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05120_05184 : List CellEndpoint := screenA111900Rows05120_05152++screenA111900Rows05152_05184
theorem screenA111900Block05120_05184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05120 screenA111900Boundary05184 screenA111900Rows05120_05184 :=
  screenA111900Block05120_05152.append screenA111900Block05152_05184

def screenA111900Rows05184_05248 : List CellEndpoint := screenA111900Rows05184_05216++screenA111900Rows05216_05248
theorem screenA111900Block05184_05248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05184 screenA111900Boundary05248 screenA111900Rows05184_05248 :=
  screenA111900Block05184_05216.append screenA111900Block05216_05248

def screenA111900Rows05120_05248 : List CellEndpoint := screenA111900Rows05120_05184++screenA111900Rows05184_05248
theorem screenA111900Block05120_05248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05120 screenA111900Boundary05248 screenA111900Rows05120_05248 :=
  screenA111900Block05120_05184.append screenA111900Block05184_05248

def screenA111900Rows05248_05312 : List CellEndpoint := screenA111900Rows05248_05280++screenA111900Rows05280_05312
theorem screenA111900Block05248_05312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05248 screenA111900Boundary05312 screenA111900Rows05248_05312 :=
  screenA111900Block05248_05280.append screenA111900Block05280_05312

def screenA111900Rows05312_05376 : List CellEndpoint := screenA111900Rows05312_05344++screenA111900Rows05344_05376
theorem screenA111900Block05312_05376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05312 screenA111900Boundary05376 screenA111900Rows05312_05376 :=
  screenA111900Block05312_05344.append screenA111900Block05344_05376

def screenA111900Rows05248_05376 : List CellEndpoint := screenA111900Rows05248_05312++screenA111900Rows05312_05376
theorem screenA111900Block05248_05376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05248 screenA111900Boundary05376 screenA111900Rows05248_05376 :=
  screenA111900Block05248_05312.append screenA111900Block05312_05376

def screenA111900Rows05120_05376 : List CellEndpoint := screenA111900Rows05120_05248++screenA111900Rows05248_05376
theorem screenA111900Block05120_05376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05120 screenA111900Boundary05376 screenA111900Rows05120_05376 :=
  screenA111900Block05120_05248.append screenA111900Block05248_05376

def screenA111900Rows05376_05440 : List CellEndpoint := screenA111900Rows05376_05408++screenA111900Rows05408_05440
theorem screenA111900Block05376_05440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05376 screenA111900Boundary05440 screenA111900Rows05376_05440 :=
  screenA111900Block05376_05408.append screenA111900Block05408_05440

def screenA111900Rows05440_05504 : List CellEndpoint := screenA111900Rows05440_05472++screenA111900Rows05472_05504
theorem screenA111900Block05440_05504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05440 screenA111900Boundary05504 screenA111900Rows05440_05504 :=
  screenA111900Block05440_05472.append screenA111900Block05472_05504

def screenA111900Rows05376_05504 : List CellEndpoint := screenA111900Rows05376_05440++screenA111900Rows05440_05504
theorem screenA111900Block05376_05504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05376 screenA111900Boundary05504 screenA111900Rows05376_05504 :=
  screenA111900Block05376_05440.append screenA111900Block05440_05504

def screenA111900Rows05504_05568 : List CellEndpoint := screenA111900Rows05504_05536++screenA111900Rows05536_05568
theorem screenA111900Block05504_05568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05504 screenA111900Boundary05568 screenA111900Rows05504_05568 :=
  screenA111900Block05504_05536.append screenA111900Block05536_05568

def screenA111900Rows05568_05632 : List CellEndpoint := screenA111900Rows05568_05600++screenA111900Rows05600_05632
theorem screenA111900Block05568_05632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05568 screenA111900Boundary05632 screenA111900Rows05568_05632 :=
  screenA111900Block05568_05600.append screenA111900Block05600_05632

def screenA111900Rows05504_05632 : List CellEndpoint := screenA111900Rows05504_05568++screenA111900Rows05568_05632
theorem screenA111900Block05504_05632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05504 screenA111900Boundary05632 screenA111900Rows05504_05632 :=
  screenA111900Block05504_05568.append screenA111900Block05568_05632

def screenA111900Rows05376_05632 : List CellEndpoint := screenA111900Rows05376_05504++screenA111900Rows05504_05632
theorem screenA111900Block05376_05632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05376 screenA111900Boundary05632 screenA111900Rows05376_05632 :=
  screenA111900Block05376_05504.append screenA111900Block05504_05632

def screenA111900Rows05120_05632 : List CellEndpoint := screenA111900Rows05120_05376++screenA111900Rows05376_05632
theorem screenA111900Block05120_05632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05120 screenA111900Boundary05632 screenA111900Rows05120_05632 :=
  screenA111900Block05120_05376.append screenA111900Block05376_05632

end V8.RealModel.ScreenGrid
