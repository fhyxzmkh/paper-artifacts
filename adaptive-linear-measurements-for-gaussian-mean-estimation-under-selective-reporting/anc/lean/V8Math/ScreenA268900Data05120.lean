import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows05120_05152 : List CellEndpoint := [
  ⟨3887842,4146921⟩,
  ⟨3887747,4146832⟩,
  ⟨3887652,4146742⟩,
  ⟨3887558,4146653⟩,
  ⟨3887463,4146563⟩,
  ⟨3887368,4146474⟩,
  ⟨3887273,4146385⟩,
  ⟨3887179,4146295⟩,
  ⟨3887084,4146206⟩,
  ⟨3886989,4146117⟩,
  ⟨3886894,4146027⟩,
  ⟨3886800,4145938⟩,
  ⟨3886705,4145849⟩,
  ⟨3886610,4145759⟩,
  ⟨3886516,4145670⟩,
  ⟨3886421,4145581⟩,
  ⟨3886327,4145492⟩,
  ⟨3886232,4145402⟩,
  ⟨3886138,4145313⟩,
  ⟨3886043,4145224⟩,
  ⟨3885948,4145135⟩,
  ⟨3885854,4145046⟩,
  ⟨3885759,4144957⟩,
  ⟨3885665,4144868⟩,
  ⟨3885570,4144778⟩,
  ⟨3885476,4144689⟩,
  ⟨3885382,4144600⟩,
  ⟨3885287,4144511⟩,
  ⟨3885193,4144422⟩,
  ⟨3885098,4144333⟩,
  ⟨3885004,4144244⟩,
  ⟨3884910,4144155⟩
]

theorem screenA268900Block05120_05152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05120 screenA268900Boundary05152 screenA268900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5120 screenA268900Rows05120_05152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05152_05184 : List CellEndpoint := [
  ⟨3884815,4144066⟩,
  ⟨3884721,4143977⟩,
  ⟨3884627,4143888⟩,
  ⟨3884533,4143799⟩,
  ⟨3884438,4143710⟩,
  ⟨3884344,4143621⟩,
  ⟨3884250,4143533⟩,
  ⟨3884156,4143444⟩,
  ⟨3884061,4143355⟩,
  ⟨3883967,4143266⟩,
  ⟨3883873,4143177⟩,
  ⟨3883779,4143088⟩,
  ⟨3883685,4143000⟩,
  ⟨3883591,4142911⟩,
  ⟨3883496,4142822⟩,
  ⟨3883402,4142733⟩,
  ⟨3883308,4142645⟩,
  ⟨3883214,4142556⟩,
  ⟨3883120,4142467⟩,
  ⟨3883026,4142378⟩,
  ⟨3882932,4142290⟩,
  ⟨3882838,4142201⟩,
  ⟨3882744,4142113⟩,
  ⟨3882650,4142024⟩,
  ⟨3882556,4141935⟩,
  ⟨3882462,4141847⟩,
  ⟨3882368,4141758⟩,
  ⟨3882275,4141670⟩,
  ⟨3882181,4141581⟩,
  ⟨3882087,4141492⟩,
  ⟨3881993,4141404⟩,
  ⟨3881899,4141315⟩
]

theorem screenA268900Block05152_05184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05152 screenA268900Boundary05184 screenA268900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5152 screenA268900Rows05152_05184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05184_05216 : List CellEndpoint := [
  ⟨3881805,4141227⟩,
  ⟨3881712,4141138⟩,
  ⟨3881618,4141050⟩,
  ⟨3881524,4140962⟩,
  ⟨3881430,4140873⟩,
  ⟨3881337,4140785⟩,
  ⟨3881243,4140696⟩,
  ⟨3881149,4140608⟩,
  ⟨3881055,4140520⟩,
  ⟨3880962,4140431⟩,
  ⟨3880868,4140343⟩,
  ⟨3880774,4140255⟩,
  ⟨3880681,4140166⟩,
  ⟨3880587,4140078⟩,
  ⟨3880494,4139990⟩,
  ⟨3880400,4139902⟩,
  ⟨3880307,4139813⟩,
  ⟨3880213,4139725⟩,
  ⟨3880119,4139637⟩,
  ⟨3880026,4139549⟩,
  ⟨3879932,4139460⟩,
  ⟨3879839,4139372⟩,
  ⟨3879745,4139284⟩,
  ⟨3879652,4139196⟩,
  ⟨3879559,4139108⟩,
  ⟨3879465,4139020⟩,
  ⟨3879372,4138932⟩,
  ⟨3879278,4138844⟩,
  ⟨3879185,4138756⟩,
  ⟨3879092,4138668⟩,
  ⟨3878998,4138579⟩,
  ⟨3878905,4138491⟩
]

theorem screenA268900Block05184_05216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05184 screenA268900Boundary05216 screenA268900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5184 screenA268900Rows05184_05216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05216_05248 : List CellEndpoint := [
  ⟨3878812,4138403⟩,
  ⟨3878718,4138315⟩,
  ⟨3878625,4138228⟩,
  ⟨3878532,4138140⟩,
  ⟨3878439,4138052⟩,
  ⟨3878345,4137964⟩,
  ⟨3878252,4137876⟩,
  ⟨3878159,4137788⟩,
  ⟨3878066,4137700⟩,
  ⟨3877973,4137612⟩,
  ⟨3877880,4137524⟩,
  ⟨3877786,4137437⟩,
  ⟨3877693,4137349⟩,
  ⟨3877600,4137261⟩,
  ⟨3877507,4137173⟩,
  ⟨3877414,4137085⟩,
  ⟨3877321,4136998⟩,
  ⟨3877228,4136910⟩,
  ⟨3877135,4136822⟩,
  ⟨3877042,4136734⟩,
  ⟨3876949,4136647⟩,
  ⟨3876856,4136559⟩,
  ⟨3876763,4136471⟩,
  ⟨3876670,4136384⟩,
  ⟨3876577,4136296⟩,
  ⟨3876484,4136208⟩,
  ⟨3876391,4136121⟩,
  ⟨3876298,4136033⟩,
  ⟨3876206,4135946⟩,
  ⟨3876113,4135858⟩,
  ⟨3876020,4135771⟩,
  ⟨3875927,4135683⟩
]

theorem screenA268900Block05216_05248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05216 screenA268900Boundary05248 screenA268900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5216 screenA268900Rows05216_05248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05248_05280 : List CellEndpoint := [
  ⟨3875834,4135596⟩,
  ⟨3875741,4135508⟩,
  ⟨3875649,4135421⟩,
  ⟨3875556,4135333⟩,
  ⟨3875463,4135246⟩,
  ⟨3875370,4135158⟩,
  ⟨3875278,4135071⟩,
  ⟨3875185,4134983⟩,
  ⟨3875092,4134896⟩,
  ⟨3875000,4134809⟩,
  ⟨3874907,4134721⟩,
  ⟨3874814,4134634⟩,
  ⟨3874722,4134547⟩,
  ⟨3874629,4134459⟩,
  ⟨3874537,4134372⟩,
  ⟨3874444,4134285⟩,
  ⟨3874352,4134197⟩,
  ⟨3874259,4134110⟩,
  ⟨3874166,4134023⟩,
  ⟨3874074,4133936⟩,
  ⟨3873981,4133848⟩,
  ⟨3873889,4133761⟩,
  ⟨3873797,4133674⟩,
  ⟨3873704,4133587⟩,
  ⟨3873612,4133500⟩,
  ⟨3873519,4133413⟩,
  ⟨3873427,4133325⟩,
  ⟨3873334,4133238⟩,
  ⟨3873242,4133151⟩,
  ⟨3873150,4133064⟩,
  ⟨3873057,4132977⟩,
  ⟨3872965,4132890⟩
]

theorem screenA268900Block05248_05280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05248 screenA268900Boundary05280 screenA268900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5248 screenA268900Rows05248_05280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05280_05312 : List CellEndpoint := [
  ⟨3872873,4132803⟩,
  ⟨3872781,4132716⟩,
  ⟨3872688,4132629⟩,
  ⟨3872596,4132542⟩,
  ⟨3872504,4132455⟩,
  ⟨3872412,4132368⟩,
  ⟨3872319,4132281⟩,
  ⟨3872227,4132194⟩,
  ⟨3872135,4132107⟩,
  ⟨3872043,4132020⟩,
  ⟨3871951,4131933⟩,
  ⟨3871859,4131847⟩,
  ⟨3871766,4131760⟩,
  ⟨3871674,4131673⟩,
  ⟨3871582,4131586⟩,
  ⟨3871490,4131499⟩,
  ⟨3871398,4131412⟩,
  ⟨3871306,4131326⟩,
  ⟨3871214,4131239⟩,
  ⟨3871122,4131152⟩,
  ⟨3871030,4131065⟩,
  ⟨3870938,4130979⟩,
  ⟨3870846,4130892⟩,
  ⟨3870754,4130805⟩,
  ⟨3870662,4130718⟩,
  ⟨3870570,4130632⟩,
  ⟨3870478,4130545⟩,
  ⟨3870386,4130459⟩,
  ⟨3870295,4130372⟩,
  ⟨3870203,4130285⟩,
  ⟨3870111,4130199⟩,
  ⟨3870019,4130112⟩
]

theorem screenA268900Block05280_05312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05280 screenA268900Boundary05312 screenA268900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5280 screenA268900Rows05280_05312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05312_05344 : List CellEndpoint := [
  ⟨3869927,4130026⟩,
  ⟨3869835,4129939⟩,
  ⟨3869744,4129852⟩,
  ⟨3869652,4129766⟩,
  ⟨3869560,4129679⟩,
  ⟨3869468,4129593⟩,
  ⟨3869377,4129506⟩,
  ⟨3869285,4129420⟩,
  ⟨3869193,4129334⟩,
  ⟨3869102,4129247⟩,
  ⟨3869010,4129161⟩,
  ⟨3868918,4129074⟩,
  ⟨3868827,4128988⟩,
  ⟨3868735,4128901⟩,
  ⟨3868643,4128815⟩,
  ⟨3868552,4128729⟩,
  ⟨3868460,4128642⟩,
  ⟨3868369,4128556⟩,
  ⟨3868277,4128470⟩,
  ⟨3868186,4128384⟩,
  ⟨3868094,4128297⟩,
  ⟨3868003,4128211⟩,
  ⟨3867911,4128125⟩,
  ⟨3867820,4128039⟩,
  ⟨3867728,4127952⟩,
  ⟨3867637,4127866⟩,
  ⟨3867545,4127780⟩,
  ⟨3867454,4127694⟩,
  ⟨3867363,4127608⟩,
  ⟨3867271,4127521⟩,
  ⟨3867180,4127435⟩,
  ⟨3867089,4127349⟩
]

theorem screenA268900Block05312_05344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05312 screenA268900Boundary05344 screenA268900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5312 screenA268900Rows05312_05344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05344_05376 : List CellEndpoint := [
  ⟨3866997,4127263⟩,
  ⟨3866906,4127177⟩,
  ⟨3866815,4127091⟩,
  ⟨3866723,4127005⟩,
  ⟨3866632,4126919⟩,
  ⟨3866541,4126833⟩,
  ⟨3866450,4126747⟩,
  ⟨3866358,4126661⟩,
  ⟨3866267,4126575⟩,
  ⟨3866176,4126489⟩,
  ⟨3866085,4126403⟩,
  ⟨3865994,4126317⟩,
  ⟨3865902,4126231⟩,
  ⟨3865811,4126145⟩,
  ⟨3865720,4126059⟩,
  ⟨3865629,4125973⟩,
  ⟨3865538,4125887⟩,
  ⟨3865447,4125802⟩,
  ⟨3865356,4125716⟩,
  ⟨3865265,4125630⟩,
  ⟨3865174,4125544⟩,
  ⟨3865083,4125458⟩,
  ⟨3864992,4125373⟩,
  ⟨3864901,4125287⟩,
  ⟨3864810,4125201⟩,
  ⟨3864719,4125115⟩,
  ⟨3864628,4125030⟩,
  ⟨3864537,4124944⟩,
  ⟨3864446,4124858⟩,
  ⟨3864355,4124772⟩,
  ⟨3864264,4124687⟩,
  ⟨3864174,4124601⟩
]

theorem screenA268900Block05344_05376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05344 screenA268900Boundary05376 screenA268900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5344 screenA268900Rows05344_05376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05120_05184 : List CellEndpoint := screenA268900Rows05120_05152++screenA268900Rows05152_05184
theorem screenA268900Block05120_05184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05120 screenA268900Boundary05184 screenA268900Rows05120_05184 :=
  screenA268900Block05120_05152.append screenA268900Block05152_05184

def screenA268900Rows05184_05248 : List CellEndpoint := screenA268900Rows05184_05216++screenA268900Rows05216_05248
theorem screenA268900Block05184_05248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05184 screenA268900Boundary05248 screenA268900Rows05184_05248 :=
  screenA268900Block05184_05216.append screenA268900Block05216_05248

def screenA268900Rows05120_05248 : List CellEndpoint := screenA268900Rows05120_05184++screenA268900Rows05184_05248
theorem screenA268900Block05120_05248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05120 screenA268900Boundary05248 screenA268900Rows05120_05248 :=
  screenA268900Block05120_05184.append screenA268900Block05184_05248

def screenA268900Rows05248_05312 : List CellEndpoint := screenA268900Rows05248_05280++screenA268900Rows05280_05312
theorem screenA268900Block05248_05312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05248 screenA268900Boundary05312 screenA268900Rows05248_05312 :=
  screenA268900Block05248_05280.append screenA268900Block05280_05312

def screenA268900Rows05312_05376 : List CellEndpoint := screenA268900Rows05312_05344++screenA268900Rows05344_05376
theorem screenA268900Block05312_05376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05312 screenA268900Boundary05376 screenA268900Rows05312_05376 :=
  screenA268900Block05312_05344.append screenA268900Block05344_05376

def screenA268900Rows05248_05376 : List CellEndpoint := screenA268900Rows05248_05312++screenA268900Rows05312_05376
theorem screenA268900Block05248_05376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05248 screenA268900Boundary05376 screenA268900Rows05248_05376 :=
  screenA268900Block05248_05312.append screenA268900Block05312_05376

def screenA268900Rows05120_05376 : List CellEndpoint := screenA268900Rows05120_05248++screenA268900Rows05248_05376
theorem screenA268900Block05120_05376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05120 screenA268900Boundary05376 screenA268900Rows05120_05376 :=
  screenA268900Block05120_05248.append screenA268900Block05248_05376

end V8.RealModel.ScreenGrid
