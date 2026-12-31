import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows12032_12064 : List CellEndpoint := [
  ⟨3447139,3737181⟩,
  ⟨3447093,3737139⟩,
  ⟨3447047,3737097⟩,
  ⟨3447001,3737055⟩,
  ⟨3446954,3737014⟩,
  ⟨3446908,3736972⟩,
  ⟨3446862,3736930⟩,
  ⟨3446816,3736888⟩,
  ⟨3446769,3736847⟩,
  ⟨3446723,3736805⟩,
  ⟨3446677,3736763⟩,
  ⟨3446631,3736721⟩,
  ⟨3446585,3736679⟩,
  ⟨3446539,3736638⟩,
  ⟨3446492,3736596⟩,
  ⟨3446446,3736554⟩,
  ⟨3446400,3736512⟩,
  ⟨3446354,3736471⟩,
  ⟨3446308,3736429⟩,
  ⟨3446261,3736387⟩,
  ⟨3446215,3736345⟩,
  ⟨3446169,3736304⟩,
  ⟨3446123,3736262⟩,
  ⟨3446077,3736220⟩,
  ⟨3446031,3736178⟩,
  ⟨3445984,3736137⟩,
  ⟨3445938,3736095⟩,
  ⟨3445892,3736053⟩,
  ⟨3445846,3736011⟩,
  ⟨3445800,3735970⟩,
  ⟨3445754,3735928⟩,
  ⟨3445708,3735886⟩
]

theorem screenA268900Block12032_12064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12032 screenA268900Boundary12064 screenA268900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12032 screenA268900Rows12032_12064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12064_12096 : List CellEndpoint := [
  ⟨3445661,3735845⟩,
  ⟨3445615,3735803⟩,
  ⟨3445569,3735761⟩,
  ⟨3445523,3735719⟩,
  ⟨3445477,3735678⟩,
  ⟨3445431,3735636⟩,
  ⟨3445385,3735594⟩,
  ⟨3445339,3735553⟩,
  ⟨3445292,3735511⟩,
  ⟨3445246,3735469⟩,
  ⟨3445200,3735428⟩,
  ⟨3445154,3735386⟩,
  ⟨3445108,3735344⟩,
  ⟨3445062,3735303⟩,
  ⟨3445016,3735261⟩,
  ⟨3444970,3735219⟩,
  ⟨3444924,3735178⟩,
  ⟨3444878,3735136⟩,
  ⟨3444832,3735094⟩,
  ⟨3444785,3735053⟩,
  ⟨3444739,3735011⟩,
  ⟨3444693,3734969⟩,
  ⟨3444647,3734928⟩,
  ⟨3444601,3734886⟩,
  ⟨3444555,3734844⟩,
  ⟨3444509,3734803⟩,
  ⟨3444463,3734761⟩,
  ⟨3444417,3734719⟩,
  ⟨3444371,3734678⟩,
  ⟨3444325,3734636⟩,
  ⟨3444279,3734595⟩,
  ⟨3444233,3734553⟩
]

theorem screenA268900Block12064_12096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12064 screenA268900Boundary12096 screenA268900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12064 screenA268900Rows12064_12096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12096_12128 : List CellEndpoint := [
  ⟨3444187,3734511⟩,
  ⟨3444141,3734470⟩,
  ⟨3444095,3734428⟩,
  ⟨3444049,3734386⟩,
  ⟨3444003,3734345⟩,
  ⟨3443957,3734303⟩,
  ⟨3443911,3734262⟩,
  ⟨3443865,3734220⟩,
  ⟨3443819,3734178⟩,
  ⟨3443773,3734137⟩,
  ⟨3443727,3734095⟩,
  ⟨3443681,3734054⟩,
  ⟨3443635,3734012⟩,
  ⟨3443589,3733971⟩,
  ⟨3443543,3733929⟩,
  ⟨3443497,3733887⟩,
  ⟨3443451,3733846⟩,
  ⟨3443405,3733804⟩,
  ⟨3443359,3733763⟩,
  ⟨3443313,3733721⟩,
  ⟨3443267,3733680⟩,
  ⟨3443221,3733638⟩,
  ⟨3443175,3733597⟩,
  ⟨3443129,3733555⟩,
  ⟨3443083,3733513⟩,
  ⟨3443037,3733472⟩,
  ⟨3442991,3733430⟩,
  ⟨3442945,3733389⟩,
  ⟨3442899,3733347⟩,
  ⟨3442853,3733306⟩,
  ⟨3442807,3733264⟩,
  ⟨3442761,3733223⟩
]

theorem screenA268900Block12096_12128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12096 screenA268900Boundary12128 screenA268900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12096 screenA268900Rows12096_12128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12128_12160 : List CellEndpoint := [
  ⟨3442715,3733181⟩,
  ⟨3442669,3733140⟩,
  ⟨3442623,3733098⟩,
  ⟨3442577,3733057⟩,
  ⟨3442532,3733015⟩,
  ⟨3442486,3732974⟩,
  ⟨3442440,3732932⟩,
  ⟨3442394,3732891⟩,
  ⟨3442348,3732849⟩,
  ⟨3442302,3732808⟩,
  ⟨3442256,3732766⟩,
  ⟨3442210,3732725⟩,
  ⟨3442164,3732683⟩,
  ⟨3442118,3732642⟩,
  ⟨3442072,3732600⟩,
  ⟨3442026,3732559⟩,
  ⟨3441981,3732517⟩,
  ⟨3441935,3732476⟩,
  ⟨3441889,3732434⟩,
  ⟨3441843,3732393⟩,
  ⟨3441797,3732351⟩,
  ⟨3441751,3732310⟩,
  ⟨3441705,3732268⟩,
  ⟨3441659,3732227⟩,
  ⟨3441614,3732186⟩,
  ⟨3441568,3732144⟩,
  ⟨3441522,3732103⟩,
  ⟨3441476,3732061⟩,
  ⟨3441430,3732020⟩,
  ⟨3441384,3731978⟩,
  ⟨3441338,3731937⟩,
  ⟨3441293,3731896⟩
]

theorem screenA268900Block12128_12160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12128 screenA268900Boundary12160 screenA268900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12128 screenA268900Rows12128_12160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12160_12192 : List CellEndpoint := [
  ⟨3441247,3731854⟩,
  ⟨3441201,3731813⟩,
  ⟨3441155,3731771⟩,
  ⟨3441109,3731730⟩,
  ⟨3441063,3731688⟩,
  ⟨3441018,3731647⟩,
  ⟨3440972,3731606⟩,
  ⟨3440926,3731564⟩,
  ⟨3440880,3731523⟩,
  ⟨3440834,3731481⟩,
  ⟨3440788,3731440⟩,
  ⟨3440743,3731399⟩,
  ⟨3440697,3731357⟩,
  ⟨3440651,3731316⟩,
  ⟨3440605,3731275⟩,
  ⟨3440559,3731233⟩,
  ⟨3440514,3731192⟩,
  ⟨3440468,3731150⟩,
  ⟨3440422,3731109⟩,
  ⟨3440376,3731068⟩,
  ⟨3440330,3731026⟩,
  ⟨3440285,3730985⟩,
  ⟨3440239,3730944⟩,
  ⟨3440193,3730902⟩,
  ⟨3440147,3730861⟩,
  ⟨3440101,3730819⟩,
  ⟨3440056,3730778⟩,
  ⟨3440010,3730737⟩,
  ⟨3439964,3730695⟩,
  ⟨3439918,3730654⟩,
  ⟨3439873,3730613⟩,
  ⟨3439827,3730571⟩
]

theorem screenA268900Block12160_12192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12160 screenA268900Boundary12192 screenA268900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12160 screenA268900Rows12160_12192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12192_12224 : List CellEndpoint := [
  ⟨3439781,3730530⟩,
  ⟨3439735,3730489⟩,
  ⟨3439690,3730447⟩,
  ⟨3439644,3730406⟩,
  ⟨3439598,3730365⟩,
  ⟨3439552,3730324⟩,
  ⟨3439507,3730282⟩,
  ⟨3439461,3730241⟩,
  ⟨3439415,3730200⟩,
  ⟨3439369,3730158⟩,
  ⟨3439324,3730117⟩,
  ⟨3439278,3730076⟩,
  ⟨3439232,3730034⟩,
  ⟨3439187,3729993⟩,
  ⟨3439141,3729952⟩,
  ⟨3439095,3729911⟩,
  ⟨3439049,3729869⟩,
  ⟨3439004,3729828⟩,
  ⟨3438958,3729787⟩,
  ⟨3438912,3729745⟩,
  ⟨3438867,3729704⟩,
  ⟨3438821,3729663⟩,
  ⟨3438775,3729622⟩,
  ⟨3438730,3729580⟩,
  ⟨3438684,3729539⟩,
  ⟨3438638,3729498⟩,
  ⟨3438592,3729457⟩,
  ⟨3438547,3729415⟩,
  ⟨3438501,3729374⟩,
  ⟨3438455,3729333⟩,
  ⟨3438410,3729292⟩,
  ⟨3438364,3729250⟩
]

theorem screenA268900Block12192_12224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12192 screenA268900Boundary12224 screenA268900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12192 screenA268900Rows12192_12224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12224_12256 : List CellEndpoint := [
  ⟨3438318,3729209⟩,
  ⟨3438273,3729168⟩,
  ⟨3438227,3729127⟩,
  ⟨3438182,3729086⟩,
  ⟨3438136,3729044⟩,
  ⟨3438090,3729003⟩,
  ⟨3438045,3728962⟩,
  ⟨3437999,3728921⟩,
  ⟨3437953,3728879⟩,
  ⟨3437908,3728838⟩,
  ⟨3437862,3728797⟩,
  ⟨3437816,3728756⟩,
  ⟨3437771,3728715⟩,
  ⟨3437725,3728673⟩,
  ⟨3437680,3728632⟩,
  ⟨3437634,3728591⟩,
  ⟨3437588,3728550⟩,
  ⟨3437543,3728509⟩,
  ⟨3437497,3728468⟩,
  ⟨3437451,3728426⟩,
  ⟨3437406,3728385⟩,
  ⟨3437360,3728344⟩,
  ⟨3437315,3728303⟩,
  ⟨3437269,3728262⟩,
  ⟨3437223,3728221⟩,
  ⟨3437178,3728179⟩,
  ⟨3437132,3728138⟩,
  ⟨3437087,3728097⟩,
  ⟨3437041,3728056⟩,
  ⟨3436996,3728015⟩,
  ⟨3436950,3727974⟩,
  ⟨3436904,3727932⟩
]

theorem screenA268900Block12224_12256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12224 screenA268900Boundary12256 screenA268900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12224 screenA268900Rows12224_12256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12256_12288 : List CellEndpoint := [
  ⟨3436859,3727891⟩,
  ⟨3436813,3727850⟩,
  ⟨3436768,3727809⟩,
  ⟨3436722,3727768⟩,
  ⟨3436677,3727727⟩,
  ⟨3436631,3727686⟩,
  ⟨3436585,3727645⟩,
  ⟨3436540,3727603⟩,
  ⟨3436494,3727562⟩,
  ⟨3436449,3727521⟩,
  ⟨3436403,3727480⟩,
  ⟨3436358,3727439⟩,
  ⟨3436312,3727398⟩,
  ⟨3436267,3727357⟩,
  ⟨3436221,3727316⟩,
  ⟨3436176,3727275⟩,
  ⟨3436130,3727234⟩,
  ⟨3436085,3727192⟩,
  ⟨3436039,3727151⟩,
  ⟨3435994,3727110⟩,
  ⟨3435948,3727069⟩,
  ⟨3435903,3727028⟩,
  ⟨3435857,3726987⟩,
  ⟨3435812,3726946⟩,
  ⟨3435766,3726905⟩,
  ⟨3435721,3726864⟩,
  ⟨3435675,3726823⟩,
  ⟨3435630,3726782⟩,
  ⟨3435584,3726741⟩,
  ⟨3435539,3726700⟩,
  ⟨3435493,3726659⟩,
  ⟨3435448,3726617⟩
]

theorem screenA268900Block12256_12288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12256 screenA268900Boundary12288 screenA268900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12256 screenA268900Rows12256_12288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12032_12096 : List CellEndpoint := screenA268900Rows12032_12064++screenA268900Rows12064_12096
theorem screenA268900Block12032_12096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12032 screenA268900Boundary12096 screenA268900Rows12032_12096 :=
  screenA268900Block12032_12064.append screenA268900Block12064_12096

def screenA268900Rows12096_12160 : List CellEndpoint := screenA268900Rows12096_12128++screenA268900Rows12128_12160
theorem screenA268900Block12096_12160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12096 screenA268900Boundary12160 screenA268900Rows12096_12160 :=
  screenA268900Block12096_12128.append screenA268900Block12128_12160

def screenA268900Rows12032_12160 : List CellEndpoint := screenA268900Rows12032_12096++screenA268900Rows12096_12160
theorem screenA268900Block12032_12160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12032 screenA268900Boundary12160 screenA268900Rows12032_12160 :=
  screenA268900Block12032_12096.append screenA268900Block12096_12160

def screenA268900Rows12160_12224 : List CellEndpoint := screenA268900Rows12160_12192++screenA268900Rows12192_12224
theorem screenA268900Block12160_12224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12160 screenA268900Boundary12224 screenA268900Rows12160_12224 :=
  screenA268900Block12160_12192.append screenA268900Block12192_12224

def screenA268900Rows12224_12288 : List CellEndpoint := screenA268900Rows12224_12256++screenA268900Rows12256_12288
theorem screenA268900Block12224_12288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12224 screenA268900Boundary12288 screenA268900Rows12224_12288 :=
  screenA268900Block12224_12256.append screenA268900Block12256_12288

def screenA268900Rows12160_12288 : List CellEndpoint := screenA268900Rows12160_12224++screenA268900Rows12224_12288
theorem screenA268900Block12160_12288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12160 screenA268900Boundary12288 screenA268900Rows12160_12288 :=
  screenA268900Block12160_12224.append screenA268900Block12224_12288

def screenA268900Rows12032_12288 : List CellEndpoint := screenA268900Rows12032_12160++screenA268900Rows12160_12288
theorem screenA268900Block12032_12288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12032 screenA268900Boundary12288 screenA268900Rows12032_12288 :=
  screenA268900Block12032_12160.append screenA268900Block12160_12288

end V8.RealModel.ScreenGrid
