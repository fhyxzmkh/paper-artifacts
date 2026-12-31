import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows05120_05152 : List CellEndpoint := [
  ⟨3649964,3923245⟩,
  ⟨3649864,3923151⟩,
  ⟨3649763,3923057⟩,
  ⟨3649663,3922963⟩,
  ⟨3649563,3922869⟩,
  ⟨3649462,3922775⟩,
  ⟨3649362,3922681⟩,
  ⟨3649262,3922587⟩,
  ⟨3649161,3922493⟩,
  ⟨3649061,3922399⟩,
  ⟨3648961,3922305⟩,
  ⟨3648861,3922211⟩,
  ⟨3648760,3922118⟩,
  ⟨3648660,3922024⟩,
  ⟨3648560,3921930⟩,
  ⟨3648460,3921836⟩,
  ⟨3648360,3921742⟩,
  ⟨3648259,3921648⟩,
  ⟨3648159,3921555⟩,
  ⟨3648059,3921461⟩,
  ⟨3647959,3921367⟩,
  ⟨3647859,3921273⟩,
  ⟨3647759,3921180⟩,
  ⟨3647659,3921086⟩,
  ⟨3647559,3920992⟩,
  ⟨3647459,3920899⟩,
  ⟨3647359,3920805⟩,
  ⟨3647259,3920711⟩,
  ⟨3647159,3920618⟩,
  ⟨3647059,3920524⟩,
  ⟨3646959,3920430⟩,
  ⟨3646859,3920337⟩
]

theorem screenA109300Block05120_05152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary05152 screenA109300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5120 screenA109300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05152_05184 : List CellEndpoint := [
  ⟨3646759,3920243⟩,
  ⟨3646659,3920150⟩,
  ⟨3646560,3920056⟩,
  ⟨3646460,3919963⟩,
  ⟨3646360,3919869⟩,
  ⟨3646260,3919776⟩,
  ⟨3646160,3919682⟩,
  ⟨3646061,3919589⟩,
  ⟨3645961,3919495⟩,
  ⟨3645861,3919402⟩,
  ⟨3645761,3919309⟩,
  ⟨3645662,3919215⟩,
  ⟨3645562,3919122⟩,
  ⟨3645462,3919029⟩,
  ⟨3645363,3918935⟩,
  ⟨3645263,3918842⟩,
  ⟨3645163,3918749⟩,
  ⟨3645064,3918655⟩,
  ⟨3644964,3918562⟩,
  ⟨3644865,3918469⟩,
  ⟨3644765,3918376⟩,
  ⟨3644666,3918282⟩,
  ⟨3644566,3918189⟩,
  ⟨3644467,3918096⟩,
  ⟨3644367,3918003⟩,
  ⟨3644268,3917910⟩,
  ⟨3644168,3917816⟩,
  ⟨3644069,3917723⟩,
  ⟨3643969,3917630⟩,
  ⟨3643870,3917537⟩,
  ⟨3643770,3917444⟩,
  ⟨3643671,3917351⟩
]

theorem screenA109300Block05152_05184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05152 screenA109300Boundary05184 screenA109300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5152 screenA109300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05184_05216 : List CellEndpoint := [
  ⟨3643572,3917258⟩,
  ⟨3643472,3917165⟩,
  ⟨3643373,3917072⟩,
  ⟨3643274,3916979⟩,
  ⟨3643175,3916886⟩,
  ⟨3643075,3916793⟩,
  ⟨3642976,3916700⟩,
  ⟨3642877,3916607⟩,
  ⟨3642778,3916514⟩,
  ⟨3642678,3916421⟩,
  ⟨3642579,3916328⟩,
  ⟨3642480,3916236⟩,
  ⟨3642381,3916143⟩,
  ⟨3642282,3916050⟩,
  ⟨3642183,3915957⟩,
  ⟨3642084,3915864⟩,
  ⟨3641984,3915771⟩,
  ⟨3641885,3915679⟩,
  ⟨3641786,3915586⟩,
  ⟨3641687,3915493⟩,
  ⟨3641588,3915400⟩,
  ⟨3641489,3915308⟩,
  ⟨3641390,3915215⟩,
  ⟨3641291,3915122⟩,
  ⟨3641192,3915030⟩,
  ⟨3641093,3914937⟩,
  ⟨3640994,3914844⟩,
  ⟨3640896,3914752⟩,
  ⟨3640797,3914659⟩,
  ⟨3640698,3914567⟩,
  ⟨3640599,3914474⟩,
  ⟨3640500,3914381⟩
]

theorem screenA109300Block05184_05216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05184 screenA109300Boundary05216 screenA109300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5184 screenA109300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05216_05248 : List CellEndpoint := [
  ⟨3640401,3914289⟩,
  ⟨3640302,3914196⟩,
  ⟨3640204,3914104⟩,
  ⟨3640105,3914011⟩,
  ⟨3640006,3913919⟩,
  ⟨3639907,3913826⟩,
  ⟨3639809,3913734⟩,
  ⟨3639710,3913642⟩,
  ⟨3639611,3913549⟩,
  ⟨3639513,3913457⟩,
  ⟨3639414,3913364⟩,
  ⟨3639315,3913272⟩,
  ⟨3639217,3913180⟩,
  ⟨3639118,3913087⟩,
  ⟨3639019,3912995⟩,
  ⟨3638921,3912903⟩,
  ⟨3638822,3912810⟩,
  ⟨3638724,3912718⟩,
  ⟨3638625,3912626⟩,
  ⟨3638527,3912534⟩,
  ⟨3638428,3912441⟩,
  ⟨3638330,3912349⟩,
  ⟨3638231,3912257⟩,
  ⟨3638133,3912165⟩,
  ⟨3638034,3912073⟩,
  ⟨3637936,3911981⟩,
  ⟨3637837,3911888⟩,
  ⟨3637739,3911796⟩,
  ⟨3637641,3911704⟩,
  ⟨3637542,3911612⟩,
  ⟨3637444,3911520⟩,
  ⟨3637346,3911428⟩
]

theorem screenA109300Block05216_05248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05216 screenA109300Boundary05248 screenA109300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5216 screenA109300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05248_05280 : List CellEndpoint := [
  ⟨3637247,3911336⟩,
  ⟨3637149,3911244⟩,
  ⟨3637051,3911152⟩,
  ⟨3636953,3911060⟩,
  ⟨3636854,3910968⟩,
  ⟨3636756,3910876⟩,
  ⟨3636658,3910784⟩,
  ⟨3636560,3910692⟩,
  ⟨3636462,3910600⟩,
  ⟨3636363,3910508⟩,
  ⟨3636265,3910417⟩,
  ⟨3636167,3910325⟩,
  ⟨3636069,3910233⟩,
  ⟨3635971,3910141⟩,
  ⟨3635873,3910049⟩,
  ⟨3635775,3909957⟩,
  ⟨3635677,3909866⟩,
  ⟨3635579,3909774⟩,
  ⟨3635481,3909682⟩,
  ⟨3635383,3909590⟩,
  ⟨3635285,3909499⟩,
  ⟨3635187,3909407⟩,
  ⟨3635089,3909315⟩,
  ⟨3634991,3909224⟩,
  ⟨3634893,3909132⟩,
  ⟨3634795,3909040⟩,
  ⟨3634697,3908949⟩,
  ⟨3634599,3908857⟩,
  ⟨3634502,3908765⟩,
  ⟨3634404,3908674⟩,
  ⟨3634306,3908582⟩,
  ⟨3634208,3908491⟩
]

theorem screenA109300Block05248_05280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05248 screenA109300Boundary05280 screenA109300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5248 screenA109300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05280_05312 : List CellEndpoint := [
  ⟨3634110,3908399⟩,
  ⟨3634013,3908308⟩,
  ⟨3633915,3908216⟩,
  ⟨3633817,3908125⟩,
  ⟨3633719,3908033⟩,
  ⟨3633622,3907942⟩,
  ⟨3633524,3907850⟩,
  ⟨3633426,3907759⟩,
  ⟨3633329,3907667⟩,
  ⟨3633231,3907576⟩,
  ⟨3633133,3907485⟩,
  ⟨3633036,3907393⟩,
  ⟨3632938,3907302⟩,
  ⟨3632841,3907211⟩,
  ⟨3632743,3907119⟩,
  ⟨3632646,3907028⟩,
  ⟨3632548,3906937⟩,
  ⟨3632450,3906845⟩,
  ⟨3632353,3906754⟩,
  ⟨3632256,3906663⟩,
  ⟨3632158,3906572⟩,
  ⟨3632061,3906480⟩,
  ⟨3631963,3906389⟩,
  ⟨3631866,3906298⟩,
  ⟨3631768,3906207⟩,
  ⟨3631671,3906116⟩,
  ⟨3631574,3906025⟩,
  ⟨3631476,3905933⟩,
  ⟨3631379,3905842⟩,
  ⟨3631282,3905751⟩,
  ⟨3631184,3905660⟩,
  ⟨3631087,3905569⟩
]

theorem screenA109300Block05280_05312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05280 screenA109300Boundary05312 screenA109300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5280 screenA109300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05312_05344 : List CellEndpoint := [
  ⟨3630990,3905478⟩,
  ⟨3630892,3905387⟩,
  ⟨3630795,3905296⟩,
  ⟨3630698,3905205⟩,
  ⟨3630601,3905114⟩,
  ⟨3630504,3905023⟩,
  ⟨3630406,3904932⟩,
  ⟨3630309,3904841⟩,
  ⟨3630212,3904750⟩,
  ⟨3630115,3904659⟩,
  ⟨3630018,3904568⟩,
  ⟨3629921,3904477⟩,
  ⟨3629824,3904387⟩,
  ⟨3629727,3904296⟩,
  ⟨3629630,3904205⟩,
  ⟨3629532,3904114⟩,
  ⟨3629435,3904023⟩,
  ⟨3629338,3903933⟩,
  ⟨3629241,3903842⟩,
  ⟨3629144,3903751⟩,
  ⟨3629048,3903660⟩,
  ⟨3628951,3903569⟩,
  ⟨3628854,3903479⟩,
  ⟨3628757,3903388⟩,
  ⟨3628660,3903297⟩,
  ⟨3628563,3903207⟩,
  ⟨3628466,3903116⟩,
  ⟨3628369,3903025⟩,
  ⟨3628272,3902935⟩,
  ⟨3628176,3902844⟩,
  ⟨3628079,3902754⟩,
  ⟨3627982,3902663⟩
]

theorem screenA109300Block05312_05344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05312 screenA109300Boundary05344 screenA109300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5312 screenA109300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05344_05376 : List CellEndpoint := [
  ⟨3627885,3902572⟩,
  ⟨3627788,3902482⟩,
  ⟨3627692,3902391⟩,
  ⟨3627595,3902301⟩,
  ⟨3627498,3902210⟩,
  ⟨3627402,3902120⟩,
  ⟨3627305,3902029⟩,
  ⟨3627208,3901939⟩,
  ⟨3627112,3901848⟩,
  ⟨3627015,3901758⟩,
  ⟨3626918,3901668⟩,
  ⟨3626822,3901577⟩,
  ⟨3626725,3901487⟩,
  ⟨3626629,3901397⟩,
  ⟨3626532,3901306⟩,
  ⟨3626436,3901216⟩,
  ⟨3626339,3901125⟩,
  ⟨3626243,3901035⟩,
  ⟨3626146,3900945⟩,
  ⟨3626050,3900855⟩,
  ⟨3625953,3900764⟩,
  ⟨3625857,3900674⟩,
  ⟨3625760,3900584⟩,
  ⟨3625664,3900494⟩,
  ⟨3625567,3900403⟩,
  ⟨3625471,3900313⟩,
  ⟨3625375,3900223⟩,
  ⟨3625278,3900133⟩,
  ⟨3625182,3900043⟩,
  ⟨3625086,3899953⟩,
  ⟨3624989,3899863⟩,
  ⟨3624893,3899772⟩
]

theorem screenA109300Block05344_05376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05344 screenA109300Boundary05376 screenA109300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5344 screenA109300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05376_05408 : List CellEndpoint := [
  ⟨3624797,3899682⟩,
  ⟨3624701,3899592⟩,
  ⟨3624604,3899502⟩,
  ⟨3624508,3899412⟩,
  ⟨3624412,3899322⟩,
  ⟨3624316,3899232⟩,
  ⟨3624220,3899142⟩,
  ⟨3624123,3899052⟩,
  ⟨3624027,3898962⟩,
  ⟨3623931,3898872⟩,
  ⟨3623835,3898782⟩,
  ⟨3623739,3898692⟩,
  ⟨3623643,3898602⟩,
  ⟨3623547,3898513⟩,
  ⟨3623451,3898423⟩,
  ⟨3623355,3898333⟩,
  ⟨3623259,3898243⟩,
  ⟨3623163,3898153⟩,
  ⟨3623067,3898063⟩,
  ⟨3622971,3897974⟩,
  ⟨3622875,3897884⟩,
  ⟨3622779,3897794⟩,
  ⟨3622683,3897704⟩,
  ⟨3622587,3897615⟩,
  ⟨3622491,3897525⟩,
  ⟨3622395,3897435⟩,
  ⟨3622299,3897345⟩,
  ⟨3622203,3897256⟩,
  ⟨3622108,3897166⟩,
  ⟨3622012,3897076⟩,
  ⟨3621916,3896987⟩,
  ⟨3621820,3896897⟩
]

theorem screenA109300Block05376_05408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05376 screenA109300Boundary05408 screenA109300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5376 screenA109300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05408_05440 : List CellEndpoint := [
  ⟨3621724,3896807⟩,
  ⟨3621629,3896718⟩,
  ⟨3621533,3896628⟩,
  ⟨3621437,3896539⟩,
  ⟨3621341,3896449⟩,
  ⟨3621246,3896360⟩,
  ⟨3621150,3896270⟩,
  ⟨3621054,3896181⟩,
  ⟨3620959,3896091⟩,
  ⟨3620863,3896002⟩,
  ⟨3620767,3895912⟩,
  ⟨3620672,3895823⟩,
  ⟨3620576,3895733⟩,
  ⟨3620481,3895644⟩,
  ⟨3620385,3895554⟩,
  ⟨3620289,3895465⟩,
  ⟨3620194,3895376⟩,
  ⟨3620098,3895286⟩,
  ⟨3620003,3895197⟩,
  ⟨3619907,3895108⟩,
  ⟨3619812,3895018⟩,
  ⟨3619716,3894929⟩,
  ⟨3619621,3894840⟩,
  ⟨3619526,3894750⟩,
  ⟨3619430,3894661⟩,
  ⟨3619335,3894572⟩,
  ⟨3619239,3894483⟩,
  ⟨3619144,3894394⟩,
  ⟨3619049,3894304⟩,
  ⟨3618953,3894215⟩,
  ⟨3618858,3894126⟩,
  ⟨3618763,3894037⟩
]

theorem screenA109300Block05408_05440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05408 screenA109300Boundary05440 screenA109300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5408 screenA109300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05440_05472 : List CellEndpoint := [
  ⟨3618667,3893948⟩,
  ⟨3618572,3893859⟩,
  ⟨3618477,3893769⟩,
  ⟨3618382,3893680⟩,
  ⟨3618286,3893591⟩,
  ⟨3618191,3893502⟩,
  ⟨3618096,3893413⟩,
  ⟨3618001,3893324⟩,
  ⟨3617906,3893235⟩,
  ⟨3617810,3893146⟩,
  ⟨3617715,3893057⟩,
  ⟨3617620,3892968⟩,
  ⟨3617525,3892879⟩,
  ⟨3617430,3892790⟩,
  ⟨3617335,3892701⟩,
  ⟨3617240,3892612⟩,
  ⟨3617145,3892523⟩,
  ⟨3617050,3892434⟩,
  ⟨3616955,3892346⟩,
  ⟨3616860,3892257⟩,
  ⟨3616765,3892168⟩,
  ⟨3616670,3892079⟩,
  ⟨3616575,3891990⟩,
  ⟨3616480,3891901⟩,
  ⟨3616385,3891813⟩,
  ⟨3616290,3891724⟩,
  ⟨3616195,3891635⟩,
  ⟨3616100,3891546⟩,
  ⟨3616005,3891458⟩,
  ⟨3615911,3891369⟩,
  ⟨3615816,3891280⟩,
  ⟨3615721,3891191⟩
]

theorem screenA109300Block05440_05472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05440 screenA109300Boundary05472 screenA109300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5440 screenA109300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05472_05504 : List CellEndpoint := [
  ⟨3615626,3891103⟩,
  ⟨3615531,3891014⟩,
  ⟨3615436,3890925⟩,
  ⟨3615342,3890837⟩,
  ⟨3615247,3890748⟩,
  ⟨3615152,3890660⟩,
  ⟨3615057,3890571⟩,
  ⟨3614963,3890482⟩,
  ⟨3614868,3890394⟩,
  ⟨3614773,3890305⟩,
  ⟨3614679,3890217⟩,
  ⟨3614584,3890128⟩,
  ⟨3614489,3890040⟩,
  ⟨3614395,3889951⟩,
  ⟨3614300,3889863⟩,
  ⟨3614206,3889774⟩,
  ⟨3614111,3889686⟩,
  ⟨3614017,3889597⟩,
  ⟨3613922,3889509⟩,
  ⟨3613827,3889421⟩,
  ⟨3613733,3889332⟩,
  ⟨3613638,3889244⟩,
  ⟨3613544,3889155⟩,
  ⟨3613450,3889067⟩,
  ⟨3613355,3888979⟩,
  ⟨3613261,3888890⟩,
  ⟨3613166,3888802⟩,
  ⟨3613072,3888714⟩,
  ⟨3612977,3888626⟩,
  ⟨3612883,3888537⟩,
  ⟨3612789,3888449⟩,
  ⟨3612694,3888361⟩
]

theorem screenA109300Block05472_05504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05472 screenA109300Boundary05504 screenA109300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5472 screenA109300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05504_05536 : List CellEndpoint := [
  ⟨3612600,3888273⟩,
  ⟨3612506,3888184⟩,
  ⟨3612411,3888096⟩,
  ⟨3612317,3888008⟩,
  ⟨3612223,3887920⟩,
  ⟨3612129,3887832⟩,
  ⟨3612034,3887744⟩,
  ⟨3611940,3887655⟩,
  ⟨3611846,3887567⟩,
  ⟨3611752,3887479⟩,
  ⟨3611657,3887391⟩,
  ⟨3611563,3887303⟩,
  ⟨3611469,3887215⟩,
  ⟨3611375,3887127⟩,
  ⟨3611281,3887039⟩,
  ⟨3611187,3886951⟩,
  ⟨3611093,3886863⟩,
  ⟨3610999,3886775⟩,
  ⟨3610905,3886687⟩,
  ⟨3610810,3886599⟩,
  ⟨3610716,3886511⟩,
  ⟨3610622,3886423⟩,
  ⟨3610528,3886335⟩,
  ⟨3610434,3886247⟩,
  ⟨3610340,3886160⟩,
  ⟨3610246,3886072⟩,
  ⟨3610152,3885984⟩,
  ⟨3610059,3885896⟩,
  ⟨3609965,3885808⟩,
  ⟨3609871,3885720⟩,
  ⟨3609777,3885633⟩,
  ⟨3609683,3885545⟩
]

theorem screenA109300Block05504_05536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05504 screenA109300Boundary05536 screenA109300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5504 screenA109300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05536_05568 : List CellEndpoint := [
  ⟨3609589,3885457⟩,
  ⟨3609495,3885369⟩,
  ⟨3609401,3885282⟩,
  ⟨3609308,3885194⟩,
  ⟨3609214,3885106⟩,
  ⟨3609120,3885018⟩,
  ⟨3609026,3884931⟩,
  ⟨3608932,3884843⟩,
  ⟨3608839,3884755⟩,
  ⟨3608745,3884668⟩,
  ⟨3608651,3884580⟩,
  ⟨3608558,3884492⟩,
  ⟨3608464,3884405⟩,
  ⟨3608370,3884317⟩,
  ⟨3608277,3884230⟩,
  ⟨3608183,3884142⟩,
  ⟨3608089,3884055⟩,
  ⟨3607996,3883967⟩,
  ⟨3607902,3883880⟩,
  ⟨3607808,3883792⟩,
  ⟨3607715,3883705⟩,
  ⟨3607621,3883617⟩,
  ⟨3607528,3883530⟩,
  ⟨3607434,3883442⟩,
  ⟨3607341,3883355⟩,
  ⟨3607247,3883267⟩,
  ⟨3607154,3883180⟩,
  ⟨3607060,3883093⟩,
  ⟨3606967,3883005⟩,
  ⟨3606873,3882918⟩,
  ⟨3606780,3882830⟩,
  ⟨3606687,3882743⟩
]

theorem screenA109300Block05536_05568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05536 screenA109300Boundary05568 screenA109300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5536 screenA109300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05568_05600 : List CellEndpoint := [
  ⟨3606593,3882656⟩,
  ⟨3606500,3882569⟩,
  ⟨3606406,3882481⟩,
  ⟨3606313,3882394⟩,
  ⟨3606220,3882307⟩,
  ⟨3606126,3882219⟩,
  ⟨3606033,3882132⟩,
  ⟨3605940,3882045⟩,
  ⟨3605846,3881958⟩,
  ⟨3605753,3881871⟩,
  ⟨3605660,3881783⟩,
  ⟨3605567,3881696⟩,
  ⟨3605473,3881609⟩,
  ⟨3605380,3881522⟩,
  ⟨3605287,3881435⟩,
  ⟨3605194,3881348⟩,
  ⟨3605101,3881261⟩,
  ⟨3605008,3881174⟩,
  ⟨3604914,3881086⟩,
  ⟨3604821,3880999⟩,
  ⟨3604728,3880912⟩,
  ⟨3604635,3880825⟩,
  ⟨3604542,3880738⟩,
  ⟨3604449,3880651⟩,
  ⟨3604356,3880564⟩,
  ⟨3604263,3880477⟩,
  ⟨3604170,3880390⟩,
  ⟨3604077,3880303⟩,
  ⟨3603984,3880216⟩,
  ⟨3603891,3880130⟩,
  ⟨3603798,3880043⟩,
  ⟨3603705,3879956⟩
]

theorem screenA109300Block05568_05600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05568 screenA109300Boundary05600 screenA109300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5568 screenA109300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05600_05632 : List CellEndpoint := [
  ⟨3603612,3879869⟩,
  ⟨3603519,3879782⟩,
  ⟨3603426,3879695⟩,
  ⟨3603333,3879608⟩,
  ⟨3603240,3879522⟩,
  ⟨3603148,3879435⟩,
  ⟨3603055,3879348⟩,
  ⟨3602962,3879261⟩,
  ⟨3602869,3879174⟩,
  ⟨3602776,3879088⟩,
  ⟨3602683,3879001⟩,
  ⟨3602591,3878914⟩,
  ⟨3602498,3878827⟩,
  ⟨3602405,3878741⟩,
  ⟨3602312,3878654⟩,
  ⟨3602220,3878567⟩,
  ⟨3602127,3878481⟩,
  ⟨3602034,3878394⟩,
  ⟨3601942,3878307⟩,
  ⟨3601849,3878221⟩,
  ⟨3601756,3878134⟩,
  ⟨3601664,3878048⟩,
  ⟨3601571,3877961⟩,
  ⟨3601478,3877875⟩,
  ⟨3601386,3877788⟩,
  ⟨3601293,3877701⟩,
  ⟨3601201,3877615⟩,
  ⟨3601108,3877528⟩,
  ⟨3601016,3877442⟩,
  ⟨3600923,3877355⟩,
  ⟨3600831,3877269⟩,
  ⟨3600738,3877183⟩
]

theorem screenA109300Block05600_05632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05600 screenA109300Boundary05632 screenA109300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5600 screenA109300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05120_05184 : List CellEndpoint := screenA109300Rows05120_05152++screenA109300Rows05152_05184
theorem screenA109300Block05120_05184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary05184 screenA109300Rows05120_05184 :=
  screenA109300Block05120_05152.append screenA109300Block05152_05184

def screenA109300Rows05184_05248 : List CellEndpoint := screenA109300Rows05184_05216++screenA109300Rows05216_05248
theorem screenA109300Block05184_05248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05184 screenA109300Boundary05248 screenA109300Rows05184_05248 :=
  screenA109300Block05184_05216.append screenA109300Block05216_05248

def screenA109300Rows05120_05248 : List CellEndpoint := screenA109300Rows05120_05184++screenA109300Rows05184_05248
theorem screenA109300Block05120_05248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary05248 screenA109300Rows05120_05248 :=
  screenA109300Block05120_05184.append screenA109300Block05184_05248

def screenA109300Rows05248_05312 : List CellEndpoint := screenA109300Rows05248_05280++screenA109300Rows05280_05312
theorem screenA109300Block05248_05312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05248 screenA109300Boundary05312 screenA109300Rows05248_05312 :=
  screenA109300Block05248_05280.append screenA109300Block05280_05312

def screenA109300Rows05312_05376 : List CellEndpoint := screenA109300Rows05312_05344++screenA109300Rows05344_05376
theorem screenA109300Block05312_05376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05312 screenA109300Boundary05376 screenA109300Rows05312_05376 :=
  screenA109300Block05312_05344.append screenA109300Block05344_05376

def screenA109300Rows05248_05376 : List CellEndpoint := screenA109300Rows05248_05312++screenA109300Rows05312_05376
theorem screenA109300Block05248_05376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05248 screenA109300Boundary05376 screenA109300Rows05248_05376 :=
  screenA109300Block05248_05312.append screenA109300Block05312_05376

def screenA109300Rows05120_05376 : List CellEndpoint := screenA109300Rows05120_05248++screenA109300Rows05248_05376
theorem screenA109300Block05120_05376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary05376 screenA109300Rows05120_05376 :=
  screenA109300Block05120_05248.append screenA109300Block05248_05376

def screenA109300Rows05376_05440 : List CellEndpoint := screenA109300Rows05376_05408++screenA109300Rows05408_05440
theorem screenA109300Block05376_05440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05376 screenA109300Boundary05440 screenA109300Rows05376_05440 :=
  screenA109300Block05376_05408.append screenA109300Block05408_05440

def screenA109300Rows05440_05504 : List CellEndpoint := screenA109300Rows05440_05472++screenA109300Rows05472_05504
theorem screenA109300Block05440_05504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05440 screenA109300Boundary05504 screenA109300Rows05440_05504 :=
  screenA109300Block05440_05472.append screenA109300Block05472_05504

def screenA109300Rows05376_05504 : List CellEndpoint := screenA109300Rows05376_05440++screenA109300Rows05440_05504
theorem screenA109300Block05376_05504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05376 screenA109300Boundary05504 screenA109300Rows05376_05504 :=
  screenA109300Block05376_05440.append screenA109300Block05440_05504

def screenA109300Rows05504_05568 : List CellEndpoint := screenA109300Rows05504_05536++screenA109300Rows05536_05568
theorem screenA109300Block05504_05568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05504 screenA109300Boundary05568 screenA109300Rows05504_05568 :=
  screenA109300Block05504_05536.append screenA109300Block05536_05568

def screenA109300Rows05568_05632 : List CellEndpoint := screenA109300Rows05568_05600++screenA109300Rows05600_05632
theorem screenA109300Block05568_05632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05568 screenA109300Boundary05632 screenA109300Rows05568_05632 :=
  screenA109300Block05568_05600.append screenA109300Block05600_05632

def screenA109300Rows05504_05632 : List CellEndpoint := screenA109300Rows05504_05568++screenA109300Rows05568_05632
theorem screenA109300Block05504_05632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05504 screenA109300Boundary05632 screenA109300Rows05504_05632 :=
  screenA109300Block05504_05568.append screenA109300Block05568_05632

def screenA109300Rows05376_05632 : List CellEndpoint := screenA109300Rows05376_05504++screenA109300Rows05504_05632
theorem screenA109300Block05376_05632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05376 screenA109300Boundary05632 screenA109300Rows05376_05632 :=
  screenA109300Block05376_05504.append screenA109300Block05504_05632

def screenA109300Rows05120_05632 : List CellEndpoint := screenA109300Rows05120_05376++screenA109300Rows05376_05632
theorem screenA109300Block05120_05632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary05632 screenA109300Rows05120_05632 :=
  screenA109300Block05120_05376.append screenA109300Block05376_05632

end V8.RealModel.ScreenGrid
