import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows05120_05152 : List CellEndpoint := [
  ⟨3626654,3901424⟩,
  ⟨3626553,3901330⟩,
  ⟨3626452,3901235⟩,
  ⟨3626351,3901141⟩,
  ⟨3626250,3901046⟩,
  ⟨3626149,3900952⟩,
  ⟨3626048,3900857⟩,
  ⟨3625947,3900763⟩,
  ⟨3625846,3900669⟩,
  ⟨3625745,3900574⟩,
  ⟨3625645,3900480⟩,
  ⟨3625544,3900385⟩,
  ⟨3625443,3900291⟩,
  ⟨3625342,3900197⟩,
  ⟨3625241,3900102⟩,
  ⟨3625141,3900008⟩,
  ⟨3625040,3899914⟩,
  ⟨3624939,3899820⟩,
  ⟨3624838,3899725⟩,
  ⟨3624738,3899631⟩,
  ⟨3624637,3899537⟩,
  ⟨3624536,3899443⟩,
  ⟨3624436,3899348⟩,
  ⟨3624335,3899254⟩,
  ⟨3624234,3899160⟩,
  ⟨3624134,3899066⟩,
  ⟨3624033,3898972⟩,
  ⟨3623932,3898878⟩,
  ⟨3623832,3898784⟩,
  ⟨3623731,3898690⟩,
  ⟨3623631,3898595⟩,
  ⟨3623530,3898501⟩
]

theorem screenExample100000Block05120_05152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05120 screenExample100000Boundary05152 screenExample100000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5120 screenExample100000Rows05120_05152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05152_05184 : List CellEndpoint := [
  ⟨3623430,3898407⟩,
  ⟨3623329,3898313⟩,
  ⟨3623229,3898219⟩,
  ⟨3623128,3898125⟩,
  ⟨3623028,3898031⟩,
  ⟨3622928,3897937⟩,
  ⟨3622827,3897844⟩,
  ⟨3622727,3897750⟩,
  ⟨3622627,3897656⟩,
  ⟨3622526,3897562⟩,
  ⟨3622426,3897468⟩,
  ⟨3622326,3897374⟩,
  ⟨3622225,3897280⟩,
  ⟨3622125,3897186⟩,
  ⟨3622025,3897093⟩,
  ⟨3621924,3896999⟩,
  ⟨3621824,3896905⟩,
  ⟨3621724,3896811⟩,
  ⟨3621624,3896718⟩,
  ⟨3621524,3896624⟩,
  ⟨3621424,3896530⟩,
  ⟨3621323,3896437⟩,
  ⟨3621223,3896343⟩,
  ⟨3621123,3896249⟩,
  ⟨3621023,3896156⟩,
  ⟨3620923,3896062⟩,
  ⟨3620823,3895968⟩,
  ⟨3620723,3895875⟩,
  ⟨3620623,3895781⟩,
  ⟨3620523,3895688⟩,
  ⟨3620423,3895594⟩,
  ⟨3620323,3895501⟩
]

theorem screenExample100000Block05152_05184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05152 screenExample100000Boundary05184 screenExample100000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5152 screenExample100000Rows05152_05184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05184_05216 : List CellEndpoint := [
  ⟨3620223,3895407⟩,
  ⟨3620123,3895313⟩,
  ⟨3620023,3895220⟩,
  ⟨3619923,3895127⟩,
  ⟨3619823,3895033⟩,
  ⟨3619723,3894940⟩,
  ⟨3619624,3894846⟩,
  ⟨3619524,3894753⟩,
  ⟨3619424,3894659⟩,
  ⟨3619324,3894566⟩,
  ⟨3619224,3894473⟩,
  ⟨3619125,3894379⟩,
  ⟨3619025,3894286⟩,
  ⟨3618925,3894193⟩,
  ⟨3618825,3894099⟩,
  ⟨3618726,3894006⟩,
  ⟨3618626,3893913⟩,
  ⟨3618526,3893820⟩,
  ⟨3618427,3893726⟩,
  ⟨3618327,3893633⟩,
  ⟨3618227,3893540⟩,
  ⟨3618128,3893447⟩,
  ⟨3618028,3893354⟩,
  ⟨3617929,3893261⟩,
  ⟨3617829,3893167⟩,
  ⟨3617729,3893074⟩,
  ⟨3617630,3892981⟩,
  ⟨3617530,3892888⟩,
  ⟨3617431,3892795⟩,
  ⟨3617331,3892702⟩,
  ⟨3617232,3892609⟩,
  ⟨3617133,3892516⟩
]

theorem screenExample100000Block05184_05216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05184 screenExample100000Boundary05216 screenExample100000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5184 screenExample100000Rows05184_05216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05216_05248 : List CellEndpoint := [
  ⟨3617033,3892423⟩,
  ⟨3616934,3892330⟩,
  ⟨3616834,3892237⟩,
  ⟨3616735,3892144⟩,
  ⟨3616636,3892051⟩,
  ⟨3616536,3891958⟩,
  ⟨3616437,3891865⟩,
  ⟨3616338,3891772⟩,
  ⟨3616238,3891680⟩,
  ⟨3616139,3891587⟩,
  ⟨3616040,3891494⟩,
  ⟨3615941,3891401⟩,
  ⟨3615841,3891308⟩,
  ⟨3615742,3891215⟩,
  ⟨3615643,3891123⟩,
  ⟨3615544,3891030⟩,
  ⟨3615445,3890937⟩,
  ⟨3615345,3890844⟩,
  ⟨3615246,3890752⟩,
  ⟨3615147,3890659⟩,
  ⟨3615048,3890566⟩,
  ⟨3614949,3890474⟩,
  ⟨3614850,3890381⟩,
  ⟨3614751,3890288⟩,
  ⟨3614652,3890196⟩,
  ⟨3614553,3890103⟩,
  ⟨3614454,3890010⟩,
  ⟨3614355,3889918⟩,
  ⟨3614256,3889825⟩,
  ⟨3614157,3889733⟩,
  ⟨3614058,3889640⟩,
  ⟨3613959,3889548⟩
]

theorem screenExample100000Block05216_05248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05216 screenExample100000Boundary05248 screenExample100000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5216 screenExample100000Rows05216_05248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05248_05280 : List CellEndpoint := [
  ⟨3613860,3889455⟩,
  ⟨3613761,3889363⟩,
  ⟨3613662,3889270⟩,
  ⟨3613563,3889178⟩,
  ⟨3613465,3889085⟩,
  ⟨3613366,3888993⟩,
  ⟨3613267,3888901⟩,
  ⟨3613168,3888808⟩,
  ⟨3613069,3888716⟩,
  ⟨3612971,3888623⟩,
  ⟨3612872,3888531⟩,
  ⟨3612773,3888439⟩,
  ⟨3612675,3888346⟩,
  ⟨3612576,3888254⟩,
  ⟨3612477,3888162⟩,
  ⟨3612379,3888070⟩,
  ⟨3612280,3887977⟩,
  ⟨3612181,3887885⟩,
  ⟨3612083,3887793⟩,
  ⟨3611984,3887701⟩,
  ⟨3611885,3887608⟩,
  ⟨3611787,3887516⟩,
  ⟨3611688,3887424⟩,
  ⟨3611590,3887332⟩,
  ⟨3611491,3887240⟩,
  ⟨3611393,3887148⟩,
  ⟨3611294,3887056⟩,
  ⟨3611196,3886964⟩,
  ⟨3611097,3886872⟩,
  ⟨3610999,3886779⟩,
  ⟨3610901,3886687⟩,
  ⟨3610802,3886595⟩
]

theorem screenExample100000Block05248_05280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05248 screenExample100000Boundary05280 screenExample100000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5248 screenExample100000Rows05248_05280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05280_05312 : List CellEndpoint := [
  ⟨3610704,3886503⟩,
  ⟨3610605,3886411⟩,
  ⟨3610507,3886319⟩,
  ⟨3610409,3886228⟩,
  ⟨3610310,3886136⟩,
  ⟨3610212,3886044⟩,
  ⟨3610114,3885952⟩,
  ⟨3610016,3885860⟩,
  ⟨3609917,3885768⟩,
  ⟨3609819,3885676⟩,
  ⟨3609721,3885584⟩,
  ⟨3609623,3885492⟩,
  ⟨3609524,3885401⟩,
  ⟨3609426,3885309⟩,
  ⟨3609328,3885217⟩,
  ⟨3609230,3885125⟩,
  ⟨3609132,3885034⟩,
  ⟨3609034,3884942⟩,
  ⟨3608936,3884850⟩,
  ⟨3608838,3884758⟩,
  ⟨3608739,3884667⟩,
  ⟨3608641,3884575⟩,
  ⟨3608543,3884483⟩,
  ⟨3608445,3884392⟩,
  ⟨3608347,3884300⟩,
  ⟨3608249,3884208⟩,
  ⟨3608151,3884117⟩,
  ⟨3608053,3884025⟩,
  ⟨3607956,3883934⟩,
  ⟨3607858,3883842⟩,
  ⟨3607760,3883751⟩,
  ⟨3607662,3883659⟩
]

theorem screenExample100000Block05280_05312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05280 screenExample100000Boundary05312 screenExample100000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5280 screenExample100000Rows05280_05312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05312_05344 : List CellEndpoint := [
  ⟨3607564,3883568⟩,
  ⟨3607466,3883476⟩,
  ⟨3607368,3883385⟩,
  ⟨3607270,3883293⟩,
  ⟨3607173,3883202⟩,
  ⟨3607075,3883110⟩,
  ⟨3606977,3883019⟩,
  ⟨3606879,3882927⟩,
  ⟨3606782,3882836⟩,
  ⟨3606684,3882745⟩,
  ⟨3606586,3882653⟩,
  ⟨3606488,3882562⟩,
  ⟨3606391,3882471⟩,
  ⟨3606293,3882379⟩,
  ⟨3606195,3882288⟩,
  ⟨3606098,3882197⟩,
  ⟨3606000,3882105⟩,
  ⟨3605903,3882014⟩,
  ⟨3605805,3881923⟩,
  ⟨3605707,3881832⟩,
  ⟨3605610,3881741⟩,
  ⟨3605512,3881649⟩,
  ⟨3605415,3881558⟩,
  ⟨3605317,3881467⟩,
  ⟨3605220,3881376⟩,
  ⟨3605122,3881285⟩,
  ⟨3605025,3881194⟩,
  ⟨3604927,3881103⟩,
  ⟨3604830,3881011⟩,
  ⟨3604732,3880920⟩,
  ⟨3604635,3880829⟩,
  ⟨3604538,3880738⟩
]

theorem screenExample100000Block05312_05344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05312 screenExample100000Boundary05344 screenExample100000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5312 screenExample100000Rows05312_05344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05344_05376 : List CellEndpoint := [
  ⟨3604440,3880647⟩,
  ⟨3604343,3880556⟩,
  ⟨3604246,3880465⟩,
  ⟨3604148,3880374⟩,
  ⟨3604051,3880283⟩,
  ⟨3603954,3880192⟩,
  ⟨3603856,3880101⟩,
  ⟨3603759,3880011⟩,
  ⟨3603662,3879920⟩,
  ⟨3603565,3879829⟩,
  ⟨3603468,3879738⟩,
  ⟨3603370,3879647⟩,
  ⟨3603273,3879556⟩,
  ⟨3603176,3879465⟩,
  ⟨3603079,3879375⟩,
  ⟨3602982,3879284⟩,
  ⟨3602885,3879193⟩,
  ⟨3602787,3879102⟩,
  ⟨3602690,3879011⟩,
  ⟨3602593,3878921⟩,
  ⟨3602496,3878830⟩,
  ⟨3602399,3878739⟩,
  ⟨3602302,3878649⟩,
  ⟨3602205,3878558⟩,
  ⟨3602108,3878467⟩,
  ⟨3602011,3878377⟩,
  ⟨3601914,3878286⟩,
  ⟨3601817,3878195⟩,
  ⟨3601720,3878105⟩,
  ⟨3601623,3878014⟩,
  ⟨3601527,3877924⟩,
  ⟨3601430,3877833⟩
]

theorem screenExample100000Block05344_05376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05344 screenExample100000Boundary05376 screenExample100000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5344 screenExample100000Rows05344_05376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05120_05184 : List CellEndpoint := screenExample100000Rows05120_05152++screenExample100000Rows05152_05184
theorem screenExample100000Block05120_05184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05120 screenExample100000Boundary05184 screenExample100000Rows05120_05184 :=
  screenExample100000Block05120_05152.append screenExample100000Block05152_05184

def screenExample100000Rows05184_05248 : List CellEndpoint := screenExample100000Rows05184_05216++screenExample100000Rows05216_05248
theorem screenExample100000Block05184_05248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05184 screenExample100000Boundary05248 screenExample100000Rows05184_05248 :=
  screenExample100000Block05184_05216.append screenExample100000Block05216_05248

def screenExample100000Rows05120_05248 : List CellEndpoint := screenExample100000Rows05120_05184++screenExample100000Rows05184_05248
theorem screenExample100000Block05120_05248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05120 screenExample100000Boundary05248 screenExample100000Rows05120_05248 :=
  screenExample100000Block05120_05184.append screenExample100000Block05184_05248

def screenExample100000Rows05248_05312 : List CellEndpoint := screenExample100000Rows05248_05280++screenExample100000Rows05280_05312
theorem screenExample100000Block05248_05312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05248 screenExample100000Boundary05312 screenExample100000Rows05248_05312 :=
  screenExample100000Block05248_05280.append screenExample100000Block05280_05312

def screenExample100000Rows05312_05376 : List CellEndpoint := screenExample100000Rows05312_05344++screenExample100000Rows05344_05376
theorem screenExample100000Block05312_05376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05312 screenExample100000Boundary05376 screenExample100000Rows05312_05376 :=
  screenExample100000Block05312_05344.append screenExample100000Block05344_05376

def screenExample100000Rows05248_05376 : List CellEndpoint := screenExample100000Rows05248_05312++screenExample100000Rows05312_05376
theorem screenExample100000Block05248_05376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05248 screenExample100000Boundary05376 screenExample100000Rows05248_05376 :=
  screenExample100000Block05248_05312.append screenExample100000Block05312_05376

def screenExample100000Rows05120_05376 : List CellEndpoint := screenExample100000Rows05120_05248++screenExample100000Rows05248_05376
theorem screenExample100000Block05120_05376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05120 screenExample100000Boundary05376 screenExample100000Rows05120_05376 :=
  screenExample100000Block05120_05248.append screenExample100000Block05248_05376

end V8.RealModel.ScreenGrid
