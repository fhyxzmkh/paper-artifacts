import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows04096_04128 : List CellEndpoint := [
  ⟨3994860,4248024⟩,
  ⟨3994744,4247914⟩,
  ⟨3994629,4247805⟩,
  ⟨3994513,4247696⟩,
  ⟨3994398,4247586⟩,
  ⟨3994282,4247477⟩,
  ⟨3994167,4247368⟩,
  ⟨3994051,4247258⟩,
  ⟨3993936,4247149⟩,
  ⟨3993820,4247040⟩,
  ⟨3993705,4246931⟩,
  ⟨3993589,4246822⟩,
  ⟨3993474,4246712⟩,
  ⟨3993359,4246603⟩,
  ⟨3993243,4246494⟩,
  ⟨3993128,4246385⟩,
  ⟨3993013,4246276⟩,
  ⟨3992897,4246167⟩,
  ⟨3992782,4246058⟩,
  ⟨3992667,4245949⟩,
  ⟨3992552,4245840⟩,
  ⟨3992437,4245731⟩,
  ⟨3992322,4245622⟩,
  ⟨3992207,4245514⟩,
  ⟨3992091,4245405⟩,
  ⟨3991976,4245296⟩,
  ⟨3991861,4245187⟩,
  ⟨3991746,4245078⟩,
  ⟨3991631,4244970⟩,
  ⟨3991516,4244861⟩,
  ⟨3991402,4244752⟩,
  ⟨3991287,4244643⟩
]

theorem screenA268900Block04096_04128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04096 screenA268900Boundary04128 screenA268900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4096 screenA268900Rows04096_04128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04128_04160 : List CellEndpoint := [
  ⟨3991172,4244535⟩,
  ⟨3991057,4244426⟩,
  ⟨3990942,4244317⟩,
  ⟨3990827,4244209⟩,
  ⟨3990712,4244100⟩,
  ⟨3990598,4243992⟩,
  ⟨3990483,4243883⟩,
  ⟨3990368,4243775⟩,
  ⟨3990254,4243666⟩,
  ⟨3990139,4243558⟩,
  ⟨3990024,4243449⟩,
  ⟨3989910,4243341⟩,
  ⟨3989795,4243233⟩,
  ⟨3989681,4243124⟩,
  ⟨3989566,4243016⟩,
  ⟨3989452,4242908⟩,
  ⟨3989337,4242799⟩,
  ⟨3989223,4242691⟩,
  ⟨3989108,4242583⟩,
  ⟨3988994,4242475⟩,
  ⟨3988879,4242366⟩,
  ⟨3988765,4242258⟩,
  ⟨3988651,4242150⟩,
  ⟨3988536,4242042⟩,
  ⟨3988422,4241934⟩,
  ⟨3988308,4241826⟩,
  ⟨3988194,4241718⟩,
  ⟨3988079,4241610⟩,
  ⟨3987965,4241502⟩,
  ⟨3987851,4241394⟩,
  ⟨3987737,4241286⟩,
  ⟨3987623,4241178⟩
]

theorem screenA268900Block04128_04160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04128 screenA268900Boundary04160 screenA268900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4128 screenA268900Rows04128_04160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04160_04192 : List CellEndpoint := [
  ⟨3987509,4241070⟩,
  ⟨3987395,4240962⟩,
  ⟨3987281,4240854⟩,
  ⟨3987167,4240746⟩,
  ⟨3987053,4240639⟩,
  ⟨3986939,4240531⟩,
  ⟨3986825,4240423⟩,
  ⟨3986711,4240315⟩,
  ⟨3986597,4240208⟩,
  ⟨3986483,4240100⟩,
  ⟨3986369,4239992⟩,
  ⟨3986255,4239885⟩,
  ⟨3986142,4239777⟩,
  ⟨3986028,4239669⟩,
  ⟨3985914,4239562⟩,
  ⟨3985800,4239454⟩,
  ⟨3985687,4239347⟩,
  ⟨3985573,4239239⟩,
  ⟨3985459,4239132⟩,
  ⟨3985346,4239024⟩,
  ⟨3985232,4238917⟩,
  ⟨3985119,4238809⟩,
  ⟨3985005,4238702⟩,
  ⟨3984892,4238595⟩,
  ⟨3984778,4238487⟩,
  ⟨3984665,4238380⟩,
  ⟨3984551,4238273⟩,
  ⟨3984438,4238165⟩,
  ⟨3984324,4238058⟩,
  ⟨3984211,4237951⟩,
  ⟨3984098,4237844⟩,
  ⟨3983984,4237737⟩
]

theorem screenA268900Block04160_04192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04160 screenA268900Boundary04192 screenA268900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4160 screenA268900Rows04160_04192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04192_04224 : List CellEndpoint := [
  ⟨3983871,4237629⟩,
  ⟨3983758,4237522⟩,
  ⟨3983644,4237415⟩,
  ⟨3983531,4237308⟩,
  ⟨3983418,4237201⟩,
  ⟨3983305,4237094⟩,
  ⟨3983192,4236987⟩,
  ⟨3983078,4236880⟩,
  ⟨3982965,4236773⟩,
  ⟨3982852,4236666⟩,
  ⟨3982739,4236559⟩,
  ⟨3982626,4236452⟩,
  ⟨3982513,4236345⟩,
  ⟨3982400,4236238⟩,
  ⟨3982287,4236132⟩,
  ⟨3982174,4236025⟩,
  ⟨3982061,4235918⟩,
  ⟨3981948,4235811⟩,
  ⟨3981835,4235704⟩,
  ⟨3981723,4235598⟩,
  ⟨3981610,4235491⟩,
  ⟨3981497,4235384⟩,
  ⟨3981384,4235278⟩,
  ⟨3981271,4235171⟩,
  ⟨3981159,4235064⟩,
  ⟨3981046,4234958⟩,
  ⟨3980933,4234851⟩,
  ⟨3980821,4234745⟩,
  ⟨3980708,4234638⟩,
  ⟨3980595,4234532⟩,
  ⟨3980483,4234425⟩,
  ⟨3980370,4234319⟩
]

theorem screenA268900Block04192_04224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04192 screenA268900Boundary04224 screenA268900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4192 screenA268900Rows04192_04224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04224_04256 : List CellEndpoint := [
  ⟨3980258,4234212⟩,
  ⟨3980145,4234106⟩,
  ⟨3980033,4234000⟩,
  ⟨3979920,4233893⟩,
  ⟨3979808,4233787⟩,
  ⟨3979695,4233681⟩,
  ⟨3979583,4233574⟩,
  ⟨3979471,4233468⟩,
  ⟨3979358,4233362⟩,
  ⟨3979246,4233255⟩,
  ⟨3979134,4233149⟩,
  ⟨3979021,4233043⟩,
  ⟨3978909,4232937⟩,
  ⟨3978797,4232831⟩,
  ⟨3978685,4232725⟩,
  ⟨3978572,4232619⟩,
  ⟨3978460,4232513⟩,
  ⟨3978348,4232407⟩,
  ⟨3978236,4232300⟩,
  ⟨3978124,4232194⟩,
  ⟨3978012,4232089⟩,
  ⟨3977900,4231983⟩,
  ⟨3977788,4231877⟩,
  ⟨3977676,4231771⟩,
  ⟨3977564,4231665⟩,
  ⟨3977452,4231559⟩,
  ⟨3977340,4231453⟩,
  ⟨3977228,4231347⟩,
  ⟨3977116,4231242⟩,
  ⟨3977004,4231136⟩,
  ⟨3976892,4231030⟩,
  ⟨3976781,4230924⟩
]

theorem screenA268900Block04224_04256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04224 screenA268900Boundary04256 screenA268900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4224 screenA268900Rows04224_04256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04256_04288 : List CellEndpoint := [
  ⟨3976669,4230819⟩,
  ⟨3976557,4230713⟩,
  ⟨3976445,4230607⟩,
  ⟨3976334,4230502⟩,
  ⟨3976222,4230396⟩,
  ⟨3976110,4230290⟩,
  ⟨3975999,4230185⟩,
  ⟨3975887,4230079⟩,
  ⟨3975775,4229974⟩,
  ⟨3975664,4229868⟩,
  ⟨3975552,4229763⟩,
  ⟨3975441,4229657⟩,
  ⟨3975329,4229552⟩,
  ⟨3975218,4229446⟩,
  ⟨3975106,4229341⟩,
  ⟨3974995,4229236⟩,
  ⟨3974883,4229130⟩,
  ⟨3974772,4229025⟩,
  ⟨3974661,4228920⟩,
  ⟨3974549,4228814⟩,
  ⟨3974438,4228709⟩,
  ⟨3974327,4228604⟩,
  ⟨3974215,4228499⟩,
  ⟨3974104,4228394⟩,
  ⟨3973993,4228288⟩,
  ⟨3973882,4228183⟩,
  ⟨3973771,4228078⟩,
  ⟨3973659,4227973⟩,
  ⟨3973548,4227868⟩,
  ⟨3973437,4227763⟩,
  ⟨3973326,4227658⟩,
  ⟨3973215,4227553⟩
]

theorem screenA268900Block04256_04288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04256 screenA268900Boundary04288 screenA268900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4256 screenA268900Rows04256_04288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04288_04320 : List CellEndpoint := [
  ⟨3973104,4227448⟩,
  ⟨3972993,4227343⟩,
  ⟨3972882,4227238⟩,
  ⟨3972771,4227133⟩,
  ⟨3972660,4227028⟩,
  ⟨3972549,4226923⟩,
  ⟨3972438,4226818⟩,
  ⟨3972327,4226713⟩,
  ⟨3972216,4226609⟩,
  ⟨3972106,4226504⟩,
  ⟨3971995,4226399⟩,
  ⟨3971884,4226294⟩,
  ⟨3971773,4226190⟩,
  ⟨3971662,4226085⟩,
  ⟨3971552,4225980⟩,
  ⟨3971441,4225876⟩,
  ⟨3971330,4225771⟩,
  ⟨3971220,4225666⟩,
  ⟨3971109,4225562⟩,
  ⟨3970998,4225457⟩,
  ⟨3970888,4225353⟩,
  ⟨3970777,4225248⟩,
  ⟨3970667,4225144⟩,
  ⟨3970556,4225039⟩,
  ⟨3970446,4224935⟩,
  ⟨3970335,4224830⟩,
  ⟨3970225,4224726⟩,
  ⟨3970114,4224621⟩,
  ⟨3970004,4224517⟩,
  ⟨3969894,4224413⟩,
  ⟨3969783,4224308⟩,
  ⟨3969673,4224204⟩
]

theorem screenA268900Block04288_04320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04288 screenA268900Boundary04320 screenA268900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4288 screenA268900Rows04288_04320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04320_04352 : List CellEndpoint := [
  ⟨3969563,4224100⟩,
  ⟨3969452,4223995⟩,
  ⟨3969342,4223891⟩,
  ⟨3969232,4223787⟩,
  ⟨3969122,4223683⟩,
  ⟨3969011,4223579⟩,
  ⟨3968901,4223474⟩,
  ⟨3968791,4223370⟩,
  ⟨3968681,4223266⟩,
  ⟨3968571,4223162⟩,
  ⟨3968461,4223058⟩,
  ⟨3968351,4222954⟩,
  ⟨3968241,4222850⟩,
  ⟨3968131,4222746⟩,
  ⟨3968021,4222642⟩,
  ⟨3967911,4222538⟩,
  ⟨3967801,4222434⟩,
  ⟨3967691,4222330⟩,
  ⟨3967581,4222226⟩,
  ⟨3967471,4222122⟩,
  ⟨3967361,4222018⟩,
  ⟨3967251,4221915⟩,
  ⟨3967142,4221811⟩,
  ⟨3967032,4221707⟩,
  ⟨3966922,4221603⟩,
  ⟨3966812,4221500⟩,
  ⟨3966703,4221396⟩,
  ⟨3966593,4221292⟩,
  ⟨3966483,4221188⟩,
  ⟨3966374,4221085⟩,
  ⟨3966264,4220981⟩,
  ⟨3966154,4220877⟩
]

theorem screenA268900Block04320_04352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04320 screenA268900Boundary04352 screenA268900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4320 screenA268900Rows04320_04352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04096_04160 : List CellEndpoint := screenA268900Rows04096_04128++screenA268900Rows04128_04160
theorem screenA268900Block04096_04160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04096 screenA268900Boundary04160 screenA268900Rows04096_04160 :=
  screenA268900Block04096_04128.append screenA268900Block04128_04160

def screenA268900Rows04160_04224 : List CellEndpoint := screenA268900Rows04160_04192++screenA268900Rows04192_04224
theorem screenA268900Block04160_04224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04160 screenA268900Boundary04224 screenA268900Rows04160_04224 :=
  screenA268900Block04160_04192.append screenA268900Block04192_04224

def screenA268900Rows04096_04224 : List CellEndpoint := screenA268900Rows04096_04160++screenA268900Rows04160_04224
theorem screenA268900Block04096_04224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04096 screenA268900Boundary04224 screenA268900Rows04096_04224 :=
  screenA268900Block04096_04160.append screenA268900Block04160_04224

def screenA268900Rows04224_04288 : List CellEndpoint := screenA268900Rows04224_04256++screenA268900Rows04256_04288
theorem screenA268900Block04224_04288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04224 screenA268900Boundary04288 screenA268900Rows04224_04288 :=
  screenA268900Block04224_04256.append screenA268900Block04256_04288

def screenA268900Rows04288_04352 : List CellEndpoint := screenA268900Rows04288_04320++screenA268900Rows04320_04352
theorem screenA268900Block04288_04352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04288 screenA268900Boundary04352 screenA268900Rows04288_04352 :=
  screenA268900Block04288_04320.append screenA268900Block04320_04352

def screenA268900Rows04224_04352 : List CellEndpoint := screenA268900Rows04224_04288++screenA268900Rows04288_04352
theorem screenA268900Block04224_04352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04224 screenA268900Boundary04352 screenA268900Rows04224_04352 :=
  screenA268900Block04224_04288.append screenA268900Block04288_04352

def screenA268900Rows04096_04352 : List CellEndpoint := screenA268900Rows04096_04224++screenA268900Rows04224_04352
theorem screenA268900Block04096_04352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04096 screenA268900Boundary04352 screenA268900Rows04096_04352 :=
  screenA268900Block04096_04224.append screenA268900Block04224_04352

end V8.RealModel.ScreenGrid
