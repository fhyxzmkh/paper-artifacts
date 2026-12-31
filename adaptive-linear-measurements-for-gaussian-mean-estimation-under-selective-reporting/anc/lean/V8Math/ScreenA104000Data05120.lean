import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows05120_05152 : List CellEndpoint := [
  ⟨3636920,3911032⟩,
  ⟨3636820,3910938⟩,
  ⟨3636719,3910843⟩,
  ⟨3636618,3910749⟩,
  ⟨3636517,3910655⟩,
  ⟨3636417,3910561⟩,
  ⟨3636316,3910466⟩,
  ⟨3636215,3910372⟩,
  ⟨3636115,3910278⟩,
  ⟨3636014,3910184⟩,
  ⟨3635914,3910090⟩,
  ⟨3635813,3909995⟩,
  ⟨3635712,3909901⟩,
  ⟨3635612,3909807⟩,
  ⟨3635511,3909713⟩,
  ⟨3635411,3909619⟩,
  ⟨3635310,3909525⟩,
  ⟨3635210,3909431⟩,
  ⟨3635109,3909337⟩,
  ⟨3635009,3909243⟩,
  ⟨3634909,3909149⟩,
  ⟨3634808,3909055⟩,
  ⟨3634708,3908961⟩,
  ⟨3634607,3908867⟩,
  ⟨3634507,3908773⟩,
  ⟨3634407,3908679⟩,
  ⟨3634306,3908585⟩,
  ⟨3634206,3908491⟩,
  ⟨3634106,3908397⟩,
  ⟨3634006,3908303⟩,
  ⟨3633905,3908209⟩,
  ⟨3633805,3908116⟩
]

theorem screenA104000Block05120_05152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary05152 screenA104000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5120 screenA104000Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05152_05184 : List CellEndpoint := [
  ⟨3633705,3908022⟩,
  ⟨3633605,3907928⟩,
  ⟨3633504,3907834⟩,
  ⟨3633404,3907740⟩,
  ⟨3633304,3907647⟩,
  ⟨3633204,3907553⟩,
  ⟨3633104,3907459⟩,
  ⟨3633004,3907365⟩,
  ⟨3632904,3907272⟩,
  ⟨3632804,3907178⟩,
  ⟨3632703,3907084⟩,
  ⟨3632603,3906991⟩,
  ⟨3632503,3906897⟩,
  ⟨3632403,3906804⟩,
  ⟨3632303,3906710⟩,
  ⟨3632203,3906616⟩,
  ⟨3632103,3906523⟩,
  ⟨3632004,3906429⟩,
  ⟨3631904,3906336⟩,
  ⟨3631804,3906242⟩,
  ⟨3631704,3906149⟩,
  ⟨3631604,3906055⟩,
  ⟨3631504,3905962⟩,
  ⟨3631404,3905868⟩,
  ⟨3631304,3905775⟩,
  ⟨3631205,3905682⟩,
  ⟨3631105,3905588⟩,
  ⟨3631005,3905495⟩,
  ⟨3630905,3905401⟩,
  ⟨3630806,3905308⟩,
  ⟨3630706,3905215⟩,
  ⟨3630606,3905121⟩
]

theorem screenA104000Block05152_05184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05152 screenA104000Boundary05184 screenA104000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5152 screenA104000Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05184_05216 : List CellEndpoint := [
  ⟨3630506,3905028⟩,
  ⟨3630407,3904935⟩,
  ⟨3630307,3904841⟩,
  ⟨3630207,3904748⟩,
  ⟨3630108,3904655⟩,
  ⟨3630008,3904562⟩,
  ⟨3629909,3904469⟩,
  ⟨3629809,3904375⟩,
  ⟨3629710,3904282⟩,
  ⟨3629610,3904189⟩,
  ⟨3629510,3904096⟩,
  ⟨3629411,3904003⟩,
  ⟨3629311,3903910⟩,
  ⟨3629212,3903816⟩,
  ⟨3629113,3903723⟩,
  ⟨3629013,3903630⟩,
  ⟨3628914,3903537⟩,
  ⟨3628814,3903444⟩,
  ⟨3628715,3903351⟩,
  ⟨3628615,3903258⟩,
  ⟨3628516,3903165⟩,
  ⟨3628417,3903072⟩,
  ⟨3628317,3902979⟩,
  ⟨3628218,3902886⟩,
  ⟨3628119,3902793⟩,
  ⟨3628020,3902701⟩,
  ⟨3627920,3902608⟩,
  ⟨3627821,3902515⟩,
  ⟨3627722,3902422⟩,
  ⟨3627623,3902329⟩,
  ⟨3627523,3902236⟩,
  ⟨3627424,3902143⟩
]

theorem screenA104000Block05184_05216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05184 screenA104000Boundary05216 screenA104000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5184 screenA104000Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05216_05248 : List CellEndpoint := [
  ⟨3627325,3902051⟩,
  ⟨3627226,3901958⟩,
  ⟨3627127,3901865⟩,
  ⟨3627028,3901772⟩,
  ⟨3626929,3901680⟩,
  ⟨3626830,3901587⟩,
  ⟨3626731,3901494⟩,
  ⟨3626631,3901401⟩,
  ⟨3626532,3901309⟩,
  ⟨3626433,3901216⟩,
  ⟨3626334,3901124⟩,
  ⟨3626235,3901031⟩,
  ⟨3626137,3900938⟩,
  ⟨3626038,3900846⟩,
  ⟨3625939,3900753⟩,
  ⟨3625840,3900661⟩,
  ⟨3625741,3900568⟩,
  ⟨3625642,3900475⟩,
  ⟨3625543,3900383⟩,
  ⟨3625444,3900290⟩,
  ⟨3625345,3900198⟩,
  ⟨3625247,3900106⟩,
  ⟨3625148,3900013⟩,
  ⟨3625049,3899921⟩,
  ⟨3624950,3899828⟩,
  ⟨3624852,3899736⟩,
  ⟨3624753,3899643⟩,
  ⟨3624654,3899551⟩,
  ⟨3624555,3899459⟩,
  ⟨3624457,3899366⟩,
  ⟨3624358,3899274⟩,
  ⟨3624259,3899182⟩
]

theorem screenA104000Block05216_05248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05216 screenA104000Boundary05248 screenA104000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5216 screenA104000Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05248_05280 : List CellEndpoint := [
  ⟨3624161,3899089⟩,
  ⟨3624062,3898997⟩,
  ⟨3623963,3898905⟩,
  ⟨3623865,3898813⟩,
  ⟨3623766,3898720⟩,
  ⟨3623668,3898628⟩,
  ⟨3623569,3898536⟩,
  ⟨3623471,3898444⟩,
  ⟨3623372,3898352⟩,
  ⟨3623274,3898259⟩,
  ⟨3623175,3898167⟩,
  ⟨3623077,3898075⟩,
  ⟨3622978,3897983⟩,
  ⟨3622880,3897891⟩,
  ⟨3622782,3897799⟩,
  ⟨3622683,3897707⟩,
  ⟨3622585,3897615⟩,
  ⟨3622486,3897523⟩,
  ⟨3622388,3897431⟩,
  ⟨3622290,3897339⟩,
  ⟨3622191,3897247⟩,
  ⟨3622093,3897155⟩,
  ⟨3621995,3897063⟩,
  ⟨3621897,3896971⟩,
  ⟨3621798,3896879⟩,
  ⟨3621700,3896787⟩,
  ⟨3621602,3896695⟩,
  ⟨3621504,3896603⟩,
  ⟨3621406,3896512⟩,
  ⟨3621307,3896420⟩,
  ⟨3621209,3896328⟩,
  ⟨3621111,3896236⟩
]

theorem screenA104000Block05248_05280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05248 screenA104000Boundary05280 screenA104000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5248 screenA104000Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05280_05312 : List CellEndpoint := [
  ⟨3621013,3896144⟩,
  ⟨3620915,3896052⟩,
  ⟨3620817,3895961⟩,
  ⟨3620719,3895869⟩,
  ⟨3620621,3895777⟩,
  ⟨3620523,3895685⟩,
  ⟨3620425,3895594⟩,
  ⟨3620327,3895502⟩,
  ⟨3620229,3895410⟩,
  ⟨3620131,3895319⟩,
  ⟨3620033,3895227⟩,
  ⟨3619935,3895135⟩,
  ⟨3619837,3895044⟩,
  ⟨3619739,3894952⟩,
  ⟨3619641,3894861⟩,
  ⟨3619543,3894769⟩,
  ⟨3619445,3894678⟩,
  ⟨3619347,3894586⟩,
  ⟨3619250,3894495⟩,
  ⟨3619152,3894403⟩,
  ⟨3619054,3894312⟩,
  ⟨3618956,3894220⟩,
  ⟨3618858,3894129⟩,
  ⟨3618761,3894037⟩,
  ⟨3618663,3893946⟩,
  ⟨3618565,3893854⟩,
  ⟨3618467,3893763⟩,
  ⟨3618370,3893672⟩,
  ⟨3618272,3893580⟩,
  ⟨3618174,3893489⟩,
  ⟨3618077,3893397⟩,
  ⟨3617979,3893306⟩
]

theorem screenA104000Block05280_05312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05280 screenA104000Boundary05312 screenA104000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5280 screenA104000Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05312_05344 : List CellEndpoint := [
  ⟨3617882,3893215⟩,
  ⟨3617784,3893124⟩,
  ⟨3617686,3893032⟩,
  ⟨3617589,3892941⟩,
  ⟨3617491,3892850⟩,
  ⟨3617394,3892759⟩,
  ⟨3617296,3892667⟩,
  ⟨3617199,3892576⟩,
  ⟨3617101,3892485⟩,
  ⟨3617004,3892394⟩,
  ⟨3616906,3892303⟩,
  ⟨3616809,3892211⟩,
  ⟨3616712,3892120⟩,
  ⟨3616614,3892029⟩,
  ⟨3616517,3891938⟩,
  ⟨3616419,3891847⟩,
  ⟨3616322,3891756⟩,
  ⟨3616225,3891665⟩,
  ⟨3616127,3891574⟩,
  ⟨3616030,3891483⟩,
  ⟨3615933,3891392⟩,
  ⟨3615835,3891301⟩,
  ⟨3615738,3891210⟩,
  ⟨3615641,3891119⟩,
  ⟨3615544,3891028⟩,
  ⟨3615447,3890937⟩,
  ⟨3615349,3890846⟩,
  ⟨3615252,3890755⟩,
  ⟨3615155,3890664⟩,
  ⟨3615058,3890574⟩,
  ⟨3614961,3890483⟩,
  ⟨3614864,3890392⟩
]

theorem screenA104000Block05312_05344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05312 screenA104000Boundary05344 screenA104000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5312 screenA104000Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05344_05376 : List CellEndpoint := [
  ⟨3614766,3890301⟩,
  ⟨3614669,3890210⟩,
  ⟨3614572,3890119⟩,
  ⟨3614475,3890029⟩,
  ⟨3614378,3889938⟩,
  ⟨3614281,3889847⟩,
  ⟨3614184,3889756⟩,
  ⟨3614087,3889666⟩,
  ⟨3613990,3889575⟩,
  ⟨3613893,3889484⟩,
  ⟨3613796,3889394⟩,
  ⟨3613699,3889303⟩,
  ⟨3613602,3889212⟩,
  ⟨3613506,3889122⟩,
  ⟨3613409,3889031⟩,
  ⟨3613312,3888941⟩,
  ⟨3613215,3888850⟩,
  ⟨3613118,3888759⟩,
  ⟨3613021,3888669⟩,
  ⟨3612924,3888578⟩,
  ⟨3612828,3888488⟩,
  ⟨3612731,3888397⟩,
  ⟨3612634,3888307⟩,
  ⟨3612537,3888216⟩,
  ⟨3612441,3888126⟩,
  ⟨3612344,3888035⟩,
  ⟨3612247,3887945⟩,
  ⟨3612151,3887855⟩,
  ⟨3612054,3887764⟩,
  ⟨3611957,3887674⟩,
  ⟨3611861,3887583⟩,
  ⟨3611764,3887493⟩
]

theorem screenA104000Block05344_05376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05344 screenA104000Boundary05376 screenA104000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5344 screenA104000Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05376_05408 : List CellEndpoint := [
  ⟨3611667,3887403⟩,
  ⟨3611571,3887312⟩,
  ⟨3611474,3887222⟩,
  ⟨3611378,3887132⟩,
  ⟨3611281,3887042⟩,
  ⟨3611185,3886951⟩,
  ⟨3611088,3886861⟩,
  ⟨3610992,3886771⟩,
  ⟨3610895,3886681⟩,
  ⟨3610799,3886590⟩,
  ⟨3610702,3886500⟩,
  ⟨3610606,3886410⟩,
  ⟨3610509,3886320⟩,
  ⟨3610413,3886230⟩,
  ⟨3610317,3886140⟩,
  ⟨3610220,3886049⟩,
  ⟨3610124,3885959⟩,
  ⟨3610028,3885869⟩,
  ⟨3609931,3885779⟩,
  ⟨3609835,3885689⟩,
  ⟨3609739,3885599⟩,
  ⟨3609642,3885509⟩,
  ⟨3609546,3885419⟩,
  ⟨3609450,3885329⟩,
  ⟨3609354,3885239⟩,
  ⟨3609257,3885149⟩,
  ⟨3609161,3885059⟩,
  ⟨3609065,3884969⟩,
  ⟨3608969,3884879⟩,
  ⟨3608873,3884789⟩,
  ⟨3608776,3884699⟩,
  ⟨3608680,3884610⟩
]

theorem screenA104000Block05376_05408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05376 screenA104000Boundary05408 screenA104000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5376 screenA104000Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05408_05440 : List CellEndpoint := [
  ⟨3608584,3884520⟩,
  ⟨3608488,3884430⟩,
  ⟨3608392,3884340⟩,
  ⟨3608296,3884250⟩,
  ⟨3608200,3884160⟩,
  ⟨3608104,3884071⟩,
  ⟨3608008,3883981⟩,
  ⟨3607912,3883891⟩,
  ⟨3607816,3883801⟩,
  ⟨3607720,3883712⟩,
  ⟨3607624,3883622⟩,
  ⟨3607528,3883532⟩,
  ⟨3607432,3883442⟩,
  ⟨3607336,3883353⟩,
  ⟨3607240,3883263⟩,
  ⟨3607144,3883174⟩,
  ⟨3607049,3883084⟩,
  ⟨3606953,3882994⟩,
  ⟨3606857,3882905⟩,
  ⟨3606761,3882815⟩,
  ⟨3606665,3882726⟩,
  ⟨3606569,3882636⟩,
  ⟨3606474,3882546⟩,
  ⟨3606378,3882457⟩,
  ⟨3606282,3882367⟩,
  ⟨3606186,3882278⟩,
  ⟨3606091,3882188⟩,
  ⟨3605995,3882099⟩,
  ⟨3605899,3882009⟩,
  ⟨3605804,3881920⟩,
  ⟨3605708,3881831⟩,
  ⟨3605612,3881741⟩
]

theorem screenA104000Block05408_05440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05408 screenA104000Boundary05440 screenA104000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5408 screenA104000Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05440_05472 : List CellEndpoint := [
  ⟨3605517,3881652⟩,
  ⟨3605421,3881562⟩,
  ⟨3605326,3881473⟩,
  ⟨3605230,3881384⟩,
  ⟨3605134,3881294⟩,
  ⟨3605039,3881205⟩,
  ⟨3604943,3881116⟩,
  ⟨3604848,3881026⟩,
  ⟨3604752,3880937⟩,
  ⟨3604657,3880848⟩,
  ⟨3604561,3880759⟩,
  ⟨3604466,3880669⟩,
  ⟨3604370,3880580⟩,
  ⟨3604275,3880491⟩,
  ⟨3604180,3880402⟩,
  ⟨3604084,3880313⟩,
  ⟨3603989,3880223⟩,
  ⟨3603894,3880134⟩,
  ⟨3603798,3880045⟩,
  ⟨3603703,3879956⟩,
  ⟨3603607,3879867⟩,
  ⟨3603512,3879778⟩,
  ⟨3603417,3879689⟩,
  ⟨3603322,3879600⟩,
  ⟨3603226,3879511⟩,
  ⟨3603131,3879422⟩,
  ⟨3603036,3879333⟩,
  ⟨3602941,3879244⟩,
  ⟨3602845,3879155⟩,
  ⟨3602750,3879066⟩,
  ⟨3602655,3878977⟩,
  ⟨3602560,3878888⟩
]

theorem screenA104000Block05440_05472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05440 screenA104000Boundary05472 screenA104000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5440 screenA104000Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05472_05504 : List CellEndpoint := [
  ⟨3602465,3878799⟩,
  ⟨3602370,3878710⟩,
  ⟨3602275,3878621⟩,
  ⟨3602179,3878532⟩,
  ⟨3602084,3878443⟩,
  ⟨3601989,3878354⟩,
  ⟨3601894,3878266⟩,
  ⟨3601799,3878177⟩,
  ⟨3601704,3878088⟩,
  ⟨3601609,3877999⟩,
  ⟨3601514,3877910⟩,
  ⟨3601419,3877822⟩,
  ⟨3601324,3877733⟩,
  ⟨3601229,3877644⟩,
  ⟨3601134,3877555⟩,
  ⟨3601040,3877467⟩,
  ⟨3600945,3877378⟩,
  ⟨3600850,3877289⟩,
  ⟨3600755,3877200⟩,
  ⟨3600660,3877112⟩,
  ⟨3600565,3877023⟩,
  ⟨3600470,3876935⟩,
  ⟨3600376,3876846⟩,
  ⟨3600281,3876757⟩,
  ⟨3600186,3876669⟩,
  ⟨3600091,3876580⟩,
  ⟨3599996,3876492⟩,
  ⟨3599902,3876403⟩,
  ⟨3599807,3876315⟩,
  ⟨3599712,3876226⟩,
  ⟨3599618,3876138⟩,
  ⟨3599523,3876049⟩
]

theorem screenA104000Block05472_05504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05472 screenA104000Boundary05504 screenA104000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5472 screenA104000Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05504_05536 : List CellEndpoint := [
  ⟨3599428,3875961⟩,
  ⟨3599334,3875872⟩,
  ⟨3599239,3875784⟩,
  ⟨3599144,3875695⟩,
  ⟨3599050,3875607⟩,
  ⟨3598955,3875518⟩,
  ⟨3598861,3875430⟩,
  ⟨3598766,3875342⟩,
  ⟨3598671,3875253⟩,
  ⟨3598577,3875165⟩,
  ⟨3598482,3875077⟩,
  ⟨3598388,3874988⟩,
  ⟨3598293,3874900⟩,
  ⟨3598199,3874812⟩,
  ⟨3598104,3874723⟩,
  ⟨3598010,3874635⟩,
  ⟨3597916,3874547⟩,
  ⟨3597821,3874459⟩,
  ⟨3597727,3874370⟩,
  ⟨3597632,3874282⟩,
  ⟨3597538,3874194⟩,
  ⟨3597444,3874106⟩,
  ⟨3597349,3874018⟩,
  ⟨3597255,3873930⟩,
  ⟨3597161,3873841⟩,
  ⟨3597066,3873753⟩,
  ⟨3596972,3873665⟩,
  ⟨3596878,3873577⟩,
  ⟨3596784,3873489⟩,
  ⟨3596689,3873401⟩,
  ⟨3596595,3873313⟩,
  ⟨3596501,3873225⟩
]

theorem screenA104000Block05504_05536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05504 screenA104000Boundary05536 screenA104000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5504 screenA104000Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05536_05568 : List CellEndpoint := [
  ⟨3596407,3873137⟩,
  ⟨3596313,3873049⟩,
  ⟨3596218,3872961⟩,
  ⟨3596124,3872873⟩,
  ⟨3596030,3872785⟩,
  ⟨3595936,3872697⟩,
  ⟨3595842,3872609⟩,
  ⟨3595748,3872521⟩,
  ⟨3595654,3872433⟩,
  ⟨3595560,3872345⟩,
  ⟨3595466,3872258⟩,
  ⟨3595372,3872170⟩,
  ⟨3595278,3872082⟩,
  ⟨3595184,3871994⟩,
  ⟨3595090,3871906⟩,
  ⟨3594996,3871818⟩,
  ⟨3594902,3871731⟩,
  ⟨3594808,3871643⟩,
  ⟨3594714,3871555⟩,
  ⟨3594620,3871467⟩,
  ⟨3594526,3871380⟩,
  ⟨3594432,3871292⟩,
  ⟨3594338,3871204⟩,
  ⟨3594244,3871116⟩,
  ⟨3594151,3871029⟩,
  ⟨3594057,3870941⟩,
  ⟨3593963,3870853⟩,
  ⟨3593869,3870766⟩,
  ⟨3593775,3870678⟩,
  ⟨3593682,3870591⟩,
  ⟨3593588,3870503⟩,
  ⟨3593494,3870415⟩
]

theorem screenA104000Block05536_05568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05536 screenA104000Boundary05568 screenA104000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5536 screenA104000Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05568_05600 : List CellEndpoint := [
  ⟨3593400,3870328⟩,
  ⟨3593307,3870240⟩,
  ⟨3593213,3870153⟩,
  ⟨3593119,3870065⟩,
  ⟨3593026,3869978⟩,
  ⟨3592932,3869890⟩,
  ⟨3592838,3869803⟩,
  ⟨3592745,3869715⟩,
  ⟨3592651,3869628⟩,
  ⟨3592557,3869540⟩,
  ⟨3592464,3869453⟩,
  ⟨3592370,3869365⟩,
  ⟨3592277,3869278⟩,
  ⟨3592183,3869191⟩,
  ⟨3592090,3869103⟩,
  ⟨3591996,3869016⟩,
  ⟨3591903,3868929⟩,
  ⟨3591809,3868841⟩,
  ⟨3591716,3868754⟩,
  ⟨3591622,3868667⟩,
  ⟨3591529,3868579⟩,
  ⟨3591435,3868492⟩,
  ⟨3591342,3868405⟩,
  ⟨3591249,3868317⟩,
  ⟨3591155,3868230⟩,
  ⟨3591062,3868143⟩,
  ⟨3590968,3868056⟩,
  ⟨3590875,3867969⟩,
  ⟨3590782,3867881⟩,
  ⟨3590688,3867794⟩,
  ⟨3590595,3867707⟩,
  ⟨3590502,3867620⟩
]

theorem screenA104000Block05568_05600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05568 screenA104000Boundary05600 screenA104000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5568 screenA104000Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05600_05632 : List CellEndpoint := [
  ⟨3590409,3867533⟩,
  ⟨3590315,3867446⟩,
  ⟨3590222,3867359⟩,
  ⟨3590129,3867272⟩,
  ⟨3590036,3867184⟩,
  ⟨3589942,3867097⟩,
  ⟨3589849,3867010⟩,
  ⟨3589756,3866923⟩,
  ⟨3589663,3866836⟩,
  ⟨3589570,3866749⟩,
  ⟨3589477,3866662⟩,
  ⟨3589384,3866575⟩,
  ⟨3589291,3866488⟩,
  ⟨3589197,3866401⟩,
  ⟨3589104,3866315⟩,
  ⟨3589011,3866228⟩,
  ⟨3588918,3866141⟩,
  ⟨3588825,3866054⟩,
  ⟨3588732,3865967⟩,
  ⟨3588639,3865880⟩,
  ⟨3588546,3865793⟩,
  ⟨3588453,3865706⟩,
  ⟨3588360,3865620⟩,
  ⟨3588267,3865533⟩,
  ⟨3588174,3865446⟩,
  ⟨3588082,3865359⟩,
  ⟨3587989,3865272⟩,
  ⟨3587896,3865186⟩,
  ⟨3587803,3865099⟩,
  ⟨3587710,3865012⟩,
  ⟨3587617,3864925⟩,
  ⟨3587524,3864839⟩
]

theorem screenA104000Block05600_05632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05600 screenA104000Boundary05632 screenA104000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 5600 screenA104000Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows05120_05184 : List CellEndpoint := screenA104000Rows05120_05152++screenA104000Rows05152_05184
theorem screenA104000Block05120_05184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary05184 screenA104000Rows05120_05184 :=
  screenA104000Block05120_05152.append screenA104000Block05152_05184

def screenA104000Rows05184_05248 : List CellEndpoint := screenA104000Rows05184_05216++screenA104000Rows05216_05248
theorem screenA104000Block05184_05248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05184 screenA104000Boundary05248 screenA104000Rows05184_05248 :=
  screenA104000Block05184_05216.append screenA104000Block05216_05248

def screenA104000Rows05120_05248 : List CellEndpoint := screenA104000Rows05120_05184++screenA104000Rows05184_05248
theorem screenA104000Block05120_05248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary05248 screenA104000Rows05120_05248 :=
  screenA104000Block05120_05184.append screenA104000Block05184_05248

def screenA104000Rows05248_05312 : List CellEndpoint := screenA104000Rows05248_05280++screenA104000Rows05280_05312
theorem screenA104000Block05248_05312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05248 screenA104000Boundary05312 screenA104000Rows05248_05312 :=
  screenA104000Block05248_05280.append screenA104000Block05280_05312

def screenA104000Rows05312_05376 : List CellEndpoint := screenA104000Rows05312_05344++screenA104000Rows05344_05376
theorem screenA104000Block05312_05376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05312 screenA104000Boundary05376 screenA104000Rows05312_05376 :=
  screenA104000Block05312_05344.append screenA104000Block05344_05376

def screenA104000Rows05248_05376 : List CellEndpoint := screenA104000Rows05248_05312++screenA104000Rows05312_05376
theorem screenA104000Block05248_05376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05248 screenA104000Boundary05376 screenA104000Rows05248_05376 :=
  screenA104000Block05248_05312.append screenA104000Block05312_05376

def screenA104000Rows05120_05376 : List CellEndpoint := screenA104000Rows05120_05248++screenA104000Rows05248_05376
theorem screenA104000Block05120_05376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary05376 screenA104000Rows05120_05376 :=
  screenA104000Block05120_05248.append screenA104000Block05248_05376

def screenA104000Rows05376_05440 : List CellEndpoint := screenA104000Rows05376_05408++screenA104000Rows05408_05440
theorem screenA104000Block05376_05440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05376 screenA104000Boundary05440 screenA104000Rows05376_05440 :=
  screenA104000Block05376_05408.append screenA104000Block05408_05440

def screenA104000Rows05440_05504 : List CellEndpoint := screenA104000Rows05440_05472++screenA104000Rows05472_05504
theorem screenA104000Block05440_05504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05440 screenA104000Boundary05504 screenA104000Rows05440_05504 :=
  screenA104000Block05440_05472.append screenA104000Block05472_05504

def screenA104000Rows05376_05504 : List CellEndpoint := screenA104000Rows05376_05440++screenA104000Rows05440_05504
theorem screenA104000Block05376_05504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05376 screenA104000Boundary05504 screenA104000Rows05376_05504 :=
  screenA104000Block05376_05440.append screenA104000Block05440_05504

def screenA104000Rows05504_05568 : List CellEndpoint := screenA104000Rows05504_05536++screenA104000Rows05536_05568
theorem screenA104000Block05504_05568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05504 screenA104000Boundary05568 screenA104000Rows05504_05568 :=
  screenA104000Block05504_05536.append screenA104000Block05536_05568

def screenA104000Rows05568_05632 : List CellEndpoint := screenA104000Rows05568_05600++screenA104000Rows05600_05632
theorem screenA104000Block05568_05632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05568 screenA104000Boundary05632 screenA104000Rows05568_05632 :=
  screenA104000Block05568_05600.append screenA104000Block05600_05632

def screenA104000Rows05504_05632 : List CellEndpoint := screenA104000Rows05504_05568++screenA104000Rows05568_05632
theorem screenA104000Block05504_05632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05504 screenA104000Boundary05632 screenA104000Rows05504_05632 :=
  screenA104000Block05504_05568.append screenA104000Block05568_05632

def screenA104000Rows05376_05632 : List CellEndpoint := screenA104000Rows05376_05504++screenA104000Rows05504_05632
theorem screenA104000Block05376_05632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05376 screenA104000Boundary05632 screenA104000Rows05376_05632 :=
  screenA104000Block05376_05504.append screenA104000Block05504_05632

def screenA104000Rows05120_05632 : List CellEndpoint := screenA104000Rows05120_05376++screenA104000Rows05376_05632
theorem screenA104000Block05120_05632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary05632 screenA104000Rows05120_05632 :=
  screenA104000Block05120_05376.append screenA104000Block05376_05632

end V8.RealModel.ScreenGrid
