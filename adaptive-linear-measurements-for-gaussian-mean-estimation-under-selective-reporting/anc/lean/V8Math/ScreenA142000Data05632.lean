import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows05632_05664 : List CellEndpoint := [
  ⟨3672420,3944328⟩,
  ⟨3672329,3944243⟩,
  ⟨3672238,3944158⟩,
  ⟨3672148,3944073⟩,
  ⟨3672057,3943988⟩,
  ⟨3671966,3943903⟩,
  ⟨3671875,3943818⟩,
  ⟨3671785,3943733⟩,
  ⟨3671694,3943648⟩,
  ⟨3671603,3943563⟩,
  ⟨3671512,3943478⟩,
  ⟨3671422,3943393⟩,
  ⟨3671331,3943308⟩,
  ⟨3671240,3943223⟩,
  ⟨3671150,3943138⟩,
  ⟨3671059,3943053⟩,
  ⟨3670969,3942968⟩,
  ⟨3670878,3942884⟩,
  ⟨3670787,3942799⟩,
  ⟨3670697,3942714⟩,
  ⟨3670606,3942629⟩,
  ⟨3670516,3942544⟩,
  ⟨3670425,3942459⟩,
  ⟨3670335,3942375⟩,
  ⟨3670244,3942290⟩,
  ⟨3670154,3942205⟩,
  ⟨3670063,3942120⟩,
  ⟨3669973,3942035⟩,
  ⟨3669882,3941951⟩,
  ⟨3669792,3941866⟩,
  ⟨3669701,3941781⟩,
  ⟨3669611,3941697⟩
]

theorem screenA142000Block05632_05664 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05632 screenA142000Boundary05664 screenA142000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5632 screenA142000Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05664_05696 : List CellEndpoint := [
  ⟨3669520,3941612⟩,
  ⟨3669430,3941527⟩,
  ⟨3669340,3941443⟩,
  ⟨3669249,3941358⟩,
  ⟨3669159,3941273⟩,
  ⟨3669069,3941189⟩,
  ⟨3668978,3941104⟩,
  ⟨3668888,3941019⟩,
  ⟨3668798,3940935⟩,
  ⟨3668708,3940850⟩,
  ⟨3668617,3940766⟩,
  ⟨3668527,3940681⟩,
  ⟨3668437,3940597⟩,
  ⟨3668347,3940512⟩,
  ⟨3668256,3940428⟩,
  ⟨3668166,3940343⟩,
  ⟨3668076,3940259⟩,
  ⟨3667986,3940174⟩,
  ⟨3667896,3940090⟩,
  ⟨3667806,3940005⟩,
  ⟨3667715,3939921⟩,
  ⟨3667625,3939837⟩,
  ⟨3667535,3939752⟩,
  ⟨3667445,3939668⟩,
  ⟨3667355,3939583⟩,
  ⟨3667265,3939499⟩,
  ⟨3667175,3939415⟩,
  ⟨3667085,3939330⟩,
  ⟨3666995,3939246⟩,
  ⟨3666905,3939162⟩,
  ⟨3666815,3939077⟩,
  ⟨3666725,3938993⟩
]

theorem screenA142000Block05664_05696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05664 screenA142000Boundary05696 screenA142000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5664 screenA142000Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05696_05728 : List CellEndpoint := [
  ⟨3666635,3938909⟩,
  ⟨3666545,3938825⟩,
  ⟨3666455,3938740⟩,
  ⟨3666365,3938656⟩,
  ⟨3666275,3938572⟩,
  ⟨3666186,3938488⟩,
  ⟨3666096,3938404⟩,
  ⟨3666006,3938319⟩,
  ⟨3665916,3938235⟩,
  ⟨3665826,3938151⟩,
  ⟨3665736,3938067⟩,
  ⟨3665647,3937983⟩,
  ⟨3665557,3937899⟩,
  ⟨3665467,3937815⟩,
  ⟨3665377,3937731⟩,
  ⟨3665287,3937647⟩,
  ⟨3665198,3937563⟩,
  ⟨3665108,3937479⟩,
  ⟨3665018,3937394⟩,
  ⟨3664929,3937310⟩,
  ⟨3664839,3937226⟩,
  ⟨3664749,3937142⟩,
  ⟨3664660,3937059⟩,
  ⟨3664570,3936975⟩,
  ⟨3664480,3936891⟩,
  ⟨3664391,3936807⟩,
  ⟨3664301,3936723⟩,
  ⟨3664211,3936639⟩,
  ⟨3664122,3936555⟩,
  ⟨3664032,3936471⟩,
  ⟨3663943,3936387⟩,
  ⟨3663853,3936303⟩
]

theorem screenA142000Block05696_05728 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05696 screenA142000Boundary05728 screenA142000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5696 screenA142000Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05728_05760 : List CellEndpoint := [
  ⟨3663764,3936220⟩,
  ⟨3663674,3936136⟩,
  ⟨3663585,3936052⟩,
  ⟨3663495,3935968⟩,
  ⟨3663406,3935884⟩,
  ⟨3663316,3935801⟩,
  ⟨3663227,3935717⟩,
  ⟨3663137,3935633⟩,
  ⟨3663048,3935549⟩,
  ⟨3662959,3935466⟩,
  ⟨3662869,3935382⟩,
  ⟨3662780,3935298⟩,
  ⟨3662691,3935214⟩,
  ⟨3662601,3935131⟩,
  ⟨3662512,3935047⟩,
  ⟨3662423,3934963⟩,
  ⟨3662333,3934880⟩,
  ⟨3662244,3934796⟩,
  ⟨3662155,3934713⟩,
  ⟨3662065,3934629⟩,
  ⟨3661976,3934545⟩,
  ⟨3661887,3934462⟩,
  ⟨3661798,3934378⟩,
  ⟨3661709,3934295⟩,
  ⟨3661619,3934211⟩,
  ⟨3661530,3934128⟩,
  ⟨3661441,3934044⟩,
  ⟨3661352,3933961⟩,
  ⟨3661263,3933877⟩,
  ⟨3661174,3933794⟩,
  ⟨3661084,3933710⟩,
  ⟨3660995,3933627⟩
]

theorem screenA142000Block05728_05760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05728 screenA142000Boundary05760 screenA142000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5728 screenA142000Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05760_05792 : List CellEndpoint := [
  ⟨3660906,3933543⟩,
  ⟨3660817,3933460⟩,
  ⟨3660728,3933377⟩,
  ⟨3660639,3933293⟩,
  ⟨3660550,3933210⟩,
  ⟨3660461,3933126⟩,
  ⟨3660372,3933043⟩,
  ⟨3660283,3932960⟩,
  ⟨3660194,3932876⟩,
  ⟨3660105,3932793⟩,
  ⟨3660016,3932710⟩,
  ⟨3659927,3932627⟩,
  ⟨3659838,3932543⟩,
  ⟨3659749,3932460⟩,
  ⟨3659660,3932377⟩,
  ⟨3659572,3932294⟩,
  ⟨3659483,3932210⟩,
  ⟨3659394,3932127⟩,
  ⟨3659305,3932044⟩,
  ⟨3659216,3931961⟩,
  ⟨3659127,3931878⟩,
  ⟨3659038,3931794⟩,
  ⟨3658950,3931711⟩,
  ⟨3658861,3931628⟩,
  ⟨3658772,3931545⟩,
  ⟨3658683,3931462⟩,
  ⟨3658595,3931379⟩,
  ⟨3658506,3931296⟩,
  ⟨3658417,3931213⟩,
  ⟨3658328,3931130⟩,
  ⟨3658240,3931047⟩,
  ⟨3658151,3930964⟩
]

theorem screenA142000Block05760_05792 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05760 screenA142000Boundary05792 screenA142000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5760 screenA142000Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05792_05824 : List CellEndpoint := [
  ⟨3658062,3930881⟩,
  ⟨3657974,3930798⟩,
  ⟨3657885,3930715⟩,
  ⟨3657797,3930632⟩,
  ⟨3657708,3930549⟩,
  ⟨3657619,3930466⟩,
  ⟨3657531,3930383⟩,
  ⟨3657442,3930300⟩,
  ⟨3657354,3930217⟩,
  ⟨3657265,3930134⟩,
  ⟨3657177,3930051⟩,
  ⟨3657088,3929968⟩,
  ⟨3657000,3929885⟩,
  ⟨3656911,3929802⟩,
  ⟨3656823,3929720⟩,
  ⟨3656734,3929637⟩,
  ⟨3656646,3929554⟩,
  ⟨3656557,3929471⟩,
  ⟨3656469,3929388⟩,
  ⟨3656380,3929306⟩,
  ⟨3656292,3929223⟩,
  ⟨3656204,3929140⟩,
  ⟨3656115,3929057⟩,
  ⟨3656027,3928975⟩,
  ⟨3655938,3928892⟩,
  ⟨3655850,3928809⟩,
  ⟨3655762,3928727⟩,
  ⟨3655674,3928644⟩,
  ⟨3655585,3928561⟩,
  ⟨3655497,3928479⟩,
  ⟨3655409,3928396⟩,
  ⟨3655320,3928313⟩
]

theorem screenA142000Block05792_05824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05792 screenA142000Boundary05824 screenA142000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5792 screenA142000Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05824_05856 : List CellEndpoint := [
  ⟨3655232,3928231⟩,
  ⟨3655144,3928148⟩,
  ⟨3655056,3928066⟩,
  ⟨3654968,3927983⟩,
  ⟨3654879,3927900⟩,
  ⟨3654791,3927818⟩,
  ⟨3654703,3927735⟩,
  ⟨3654615,3927653⟩,
  ⟨3654527,3927570⟩,
  ⟨3654439,3927488⟩,
  ⟨3654351,3927405⟩,
  ⟨3654262,3927323⟩,
  ⟨3654174,3927240⟩,
  ⟨3654086,3927158⟩,
  ⟨3653998,3927075⟩,
  ⟨3653910,3926993⟩,
  ⟨3653822,3926911⟩,
  ⟨3653734,3926828⟩,
  ⟨3653646,3926746⟩,
  ⟨3653558,3926663⟩,
  ⟨3653470,3926581⟩,
  ⟨3653382,3926499⟩,
  ⟨3653294,3926416⟩,
  ⟨3653206,3926334⟩,
  ⟨3653118,3926252⟩,
  ⟨3653030,3926170⟩,
  ⟨3652943,3926087⟩,
  ⟨3652855,3926005⟩,
  ⟨3652767,3925923⟩,
  ⟨3652679,3925840⟩,
  ⟨3652591,3925758⟩,
  ⟨3652503,3925676⟩
]

theorem screenA142000Block05824_05856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05824 screenA142000Boundary05856 screenA142000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5824 screenA142000Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05856_05888 : List CellEndpoint := [
  ⟨3652415,3925594⟩,
  ⟨3652328,3925512⟩,
  ⟨3652240,3925429⟩,
  ⟨3652152,3925347⟩,
  ⟨3652064,3925265⟩,
  ⟨3651976,3925183⟩,
  ⟨3651889,3925101⟩,
  ⟨3651801,3925019⟩,
  ⟨3651713,3924937⟩,
  ⟨3651626,3924854⟩,
  ⟨3651538,3924772⟩,
  ⟨3651450,3924690⟩,
  ⟨3651363,3924608⟩,
  ⟨3651275,3924526⟩,
  ⟨3651187,3924444⟩,
  ⟨3651100,3924362⟩,
  ⟨3651012,3924280⟩,
  ⟨3650924,3924198⟩,
  ⟨3650837,3924116⟩,
  ⟨3650749,3924034⟩,
  ⟨3650662,3923952⟩,
  ⟨3650574,3923870⟩,
  ⟨3650487,3923788⟩,
  ⟨3650399,3923706⟩,
  ⟨3650312,3923625⟩,
  ⟨3650224,3923543⟩,
  ⟨3650137,3923461⟩,
  ⟨3650049,3923379⟩,
  ⟨3649962,3923297⟩,
  ⟨3649874,3923215⟩,
  ⟨3649787,3923133⟩,
  ⟨3649699,3923051⟩
]

theorem screenA142000Block05856_05888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05856 screenA142000Boundary05888 screenA142000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5856 screenA142000Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05888_05920 : List CellEndpoint := [
  ⟨3649612,3922970⟩,
  ⟨3649524,3922888⟩,
  ⟨3649437,3922806⟩,
  ⟨3649350,3922724⟩,
  ⟨3649262,3922643⟩,
  ⟨3649175,3922561⟩,
  ⟨3649088,3922479⟩,
  ⟨3649000,3922397⟩,
  ⟨3648913,3922316⟩,
  ⟨3648826,3922234⟩,
  ⟨3648738,3922152⟩,
  ⟨3648651,3922071⟩,
  ⟨3648564,3921989⟩,
  ⟨3648477,3921907⟩,
  ⟨3648389,3921826⟩,
  ⟨3648302,3921744⟩,
  ⟨3648215,3921662⟩,
  ⟨3648128,3921581⟩,
  ⟨3648041,3921499⟩,
  ⟨3647953,3921418⟩,
  ⟨3647866,3921336⟩,
  ⟨3647779,3921254⟩,
  ⟨3647692,3921173⟩,
  ⟨3647605,3921091⟩,
  ⟨3647518,3921010⟩,
  ⟨3647431,3920928⟩,
  ⟨3647344,3920847⟩,
  ⟨3647257,3920765⟩,
  ⟨3647170,3920684⟩,
  ⟨3647082,3920602⟩,
  ⟨3646995,3920521⟩,
  ⟨3646908,3920440⟩
]

theorem screenA142000Block05888_05920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05888 screenA142000Boundary05920 screenA142000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5888 screenA142000Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05920_05952 : List CellEndpoint := [
  ⟨3646821,3920358⟩,
  ⟨3646734,3920277⟩,
  ⟨3646647,3920195⟩,
  ⟨3646560,3920114⟩,
  ⟨3646474,3920033⟩,
  ⟨3646387,3919951⟩,
  ⟨3646300,3919870⟩,
  ⟨3646213,3919789⟩,
  ⟨3646126,3919707⟩,
  ⟨3646039,3919626⟩,
  ⟨3645952,3919545⟩,
  ⟨3645865,3919463⟩,
  ⟨3645778,3919382⟩,
  ⟨3645692,3919301⟩,
  ⟨3645605,3919220⟩,
  ⟨3645518,3919138⟩,
  ⟨3645431,3919057⟩,
  ⟨3645344,3918976⟩,
  ⟨3645258,3918895⟩,
  ⟨3645171,3918814⟩,
  ⟨3645084,3918732⟩,
  ⟨3644997,3918651⟩,
  ⟨3644911,3918570⟩,
  ⟨3644824,3918489⟩,
  ⟨3644737,3918408⟩,
  ⟨3644651,3918327⟩,
  ⟨3644564,3918246⟩,
  ⟨3644477,3918165⟩,
  ⟨3644391,3918083⟩,
  ⟨3644304,3918002⟩,
  ⟨3644217,3917921⟩,
  ⟨3644131,3917840⟩
]

theorem screenA142000Block05920_05952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05920 screenA142000Boundary05952 screenA142000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5920 screenA142000Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05952_05984 : List CellEndpoint := [
  ⟨3644044,3917759⟩,
  ⟨3643957,3917678⟩,
  ⟨3643871,3917597⟩,
  ⟨3643784,3917516⟩,
  ⟨3643698,3917435⟩,
  ⟨3643611,3917354⟩,
  ⟨3643525,3917273⟩,
  ⟨3643438,3917192⟩,
  ⟨3643352,3917111⟩,
  ⟨3643265,3917031⟩,
  ⟨3643179,3916950⟩,
  ⟨3643092,3916869⟩,
  ⟨3643006,3916788⟩,
  ⟨3642919,3916707⟩,
  ⟨3642833,3916626⟩,
  ⟨3642747,3916545⟩,
  ⟨3642660,3916464⟩,
  ⟨3642574,3916384⟩,
  ⟨3642487,3916303⟩,
  ⟨3642401,3916222⟩,
  ⟨3642315,3916141⟩,
  ⟨3642228,3916060⟩,
  ⟨3642142,3915980⟩,
  ⟨3642056,3915899⟩,
  ⟨3641969,3915818⟩,
  ⟨3641883,3915737⟩,
  ⟨3641797,3915657⟩,
  ⟨3641711,3915576⟩,
  ⟨3641624,3915495⟩,
  ⟨3641538,3915415⟩,
  ⟨3641452,3915334⟩,
  ⟨3641366,3915253⟩
]

theorem screenA142000Block05952_05984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05952 screenA142000Boundary05984 screenA142000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5952 screenA142000Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05984_06016 : List CellEndpoint := [
  ⟨3641280,3915173⟩,
  ⟨3641193,3915092⟩,
  ⟨3641107,3915011⟩,
  ⟨3641021,3914931⟩,
  ⟨3640935,3914850⟩,
  ⟨3640849,3914770⟩,
  ⟨3640763,3914689⟩,
  ⟨3640676,3914609⟩,
  ⟨3640590,3914528⟩,
  ⟨3640504,3914447⟩,
  ⟨3640418,3914367⟩,
  ⟨3640332,3914286⟩,
  ⟨3640246,3914206⟩,
  ⟨3640160,3914125⟩,
  ⟨3640074,3914045⟩,
  ⟨3639988,3913965⟩,
  ⟨3639902,3913884⟩,
  ⟨3639816,3913804⟩,
  ⟨3639730,3913723⟩,
  ⟨3639644,3913643⟩,
  ⟨3639558,3913562⟩,
  ⟨3639472,3913482⟩,
  ⟨3639386,3913402⟩,
  ⟨3639300,3913321⟩,
  ⟨3639214,3913241⟩,
  ⟨3639129,3913161⟩,
  ⟨3639043,3913080⟩,
  ⟨3638957,3913000⟩,
  ⟨3638871,3912920⟩,
  ⟨3638785,3912839⟩,
  ⟨3638699,3912759⟩,
  ⟨3638613,3912679⟩
]

theorem screenA142000Block05984_06016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05984 screenA142000Boundary06016 screenA142000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5984 screenA142000Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06016_06048 : List CellEndpoint := [
  ⟨3638528,3912598⟩,
  ⟨3638442,3912518⟩,
  ⟨3638356,3912438⟩,
  ⟨3638270,3912358⟩,
  ⟨3638185,3912278⟩,
  ⟨3638099,3912197⟩,
  ⟨3638013,3912117⟩,
  ⟨3637927,3912037⟩,
  ⟨3637842,3911957⟩,
  ⟨3637756,3911877⟩,
  ⟨3637670,3911796⟩,
  ⟨3637585,3911716⟩,
  ⟨3637499,3911636⟩,
  ⟨3637413,3911556⟩,
  ⟨3637328,3911476⟩,
  ⟨3637242,3911396⟩,
  ⟨3637156,3911316⟩,
  ⟨3637071,3911236⟩,
  ⟨3636985,3911156⟩,
  ⟨3636900,3911076⟩,
  ⟨3636814,3910996⟩,
  ⟨3636729,3910916⟩,
  ⟨3636643,3910836⟩,
  ⟨3636558,3910756⟩,
  ⟨3636472,3910676⟩,
  ⟨3636387,3910596⟩,
  ⟨3636301,3910516⟩,
  ⟨3636216,3910436⟩,
  ⟨3636130,3910356⟩,
  ⟨3636045,3910276⟩,
  ⟨3635959,3910196⟩,
  ⟨3635874,3910116⟩
]

theorem screenA142000Block06016_06048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06016 screenA142000Boundary06048 screenA142000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6016 screenA142000Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06048_06080 : List CellEndpoint := [
  ⟨3635788,3910036⟩,
  ⟨3635703,3909956⟩,
  ⟨3635618,3909877⟩,
  ⟨3635532,3909797⟩,
  ⟨3635447,3909717⟩,
  ⟨3635362,3909637⟩,
  ⟨3635276,3909557⟩,
  ⟨3635191,3909477⟩,
  ⟨3635106,3909398⟩,
  ⟨3635020,3909318⟩,
  ⟨3634935,3909238⟩,
  ⟨3634850,3909158⟩,
  ⟨3634764,3909079⟩,
  ⟨3634679,3908999⟩,
  ⟨3634594,3908919⟩,
  ⟨3634509,3908839⟩,
  ⟨3634424,3908760⟩,
  ⟨3634338,3908680⟩,
  ⟨3634253,3908600⟩,
  ⟨3634168,3908521⟩,
  ⟨3634083,3908441⟩,
  ⟨3633998,3908361⟩,
  ⟨3633912,3908282⟩,
  ⟨3633827,3908202⟩,
  ⟨3633742,3908123⟩,
  ⟨3633657,3908043⟩,
  ⟨3633572,3907963⟩,
  ⟨3633487,3907884⟩,
  ⟨3633402,3907804⟩,
  ⟨3633317,3907725⟩,
  ⟨3633232,3907645⟩,
  ⟨3633147,3907566⟩
]

theorem screenA142000Block06048_06080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06048 screenA142000Boundary06080 screenA142000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6048 screenA142000Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06080_06112 : List CellEndpoint := [
  ⟨3633062,3907486⟩,
  ⟨3632977,3907407⟩,
  ⟨3632892,3907327⟩,
  ⟨3632807,3907248⟩,
  ⟨3632722,3907168⟩,
  ⟨3632637,3907089⟩,
  ⟨3632552,3907009⟩,
  ⟨3632467,3906930⟩,
  ⟨3632382,3906851⟩,
  ⟨3632297,3906771⟩,
  ⟨3632212,3906692⟩,
  ⟨3632127,3906612⟩,
  ⟨3632042,3906533⟩,
  ⟨3631957,3906454⟩,
  ⟨3631873,3906374⟩,
  ⟨3631788,3906295⟩,
  ⟨3631703,3906216⟩,
  ⟨3631618,3906136⟩,
  ⟨3631533,3906057⟩,
  ⟨3631448,3905978⟩,
  ⟨3631364,3905898⟩,
  ⟨3631279,3905819⟩,
  ⟨3631194,3905740⟩,
  ⟨3631109,3905661⟩,
  ⟨3631025,3905581⟩,
  ⟨3630940,3905502⟩,
  ⟨3630855,3905423⟩,
  ⟨3630771,3905344⟩,
  ⟨3630686,3905265⟩,
  ⟨3630601,3905185⟩,
  ⟨3630516,3905106⟩,
  ⟨3630432,3905027⟩
]

theorem screenA142000Block06080_06112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06080 screenA142000Boundary06112 screenA142000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6080 screenA142000Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06112_06144 : List CellEndpoint := [
  ⟨3630347,3904948⟩,
  ⟨3630263,3904869⟩,
  ⟨3630178,3904790⟩,
  ⟨3630093,3904711⟩,
  ⟨3630009,3904632⟩,
  ⟨3629924,3904553⟩,
  ⟨3629840,3904473⟩,
  ⟨3629755,3904394⟩,
  ⟨3629670,3904315⟩,
  ⟨3629586,3904236⟩,
  ⟨3629501,3904157⟩,
  ⟨3629417,3904078⟩,
  ⟨3629332,3903999⟩,
  ⟨3629248,3903920⟩,
  ⟨3629163,3903841⟩,
  ⟨3629079,3903762⟩,
  ⟨3628995,3903683⟩,
  ⟨3628910,3903604⟩,
  ⟨3628826,3903525⟩,
  ⟨3628741,3903447⟩,
  ⟨3628657,3903368⟩,
  ⟨3628572,3903289⟩,
  ⟨3628488,3903210⟩,
  ⟨3628404,3903131⟩,
  ⟨3628319,3903052⟩,
  ⟨3628235,3902973⟩,
  ⟨3628151,3902894⟩,
  ⟨3628066,3902816⟩,
  ⟨3627982,3902737⟩,
  ⟨3627898,3902658⟩,
  ⟨3627813,3902579⟩,
  ⟨3627729,3902500⟩
]

theorem screenA142000Block06112_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06112 screenA142000Boundary06144 screenA142000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6112 screenA142000Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05632_05696 : List CellEndpoint := screenA142000Rows05632_05664++screenA142000Rows05664_05696
theorem screenA142000Block05632_05696 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05632 screenA142000Boundary05696 screenA142000Rows05632_05696 :=
  screenA142000Block05632_05664.append screenA142000Block05664_05696

def screenA142000Rows05696_05760 : List CellEndpoint := screenA142000Rows05696_05728++screenA142000Rows05728_05760
theorem screenA142000Block05696_05760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05696 screenA142000Boundary05760 screenA142000Rows05696_05760 :=
  screenA142000Block05696_05728.append screenA142000Block05728_05760

def screenA142000Rows05632_05760 : List CellEndpoint := screenA142000Rows05632_05696++screenA142000Rows05696_05760
theorem screenA142000Block05632_05760 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05632 screenA142000Boundary05760 screenA142000Rows05632_05760 :=
  screenA142000Block05632_05696.append screenA142000Block05696_05760

def screenA142000Rows05760_05824 : List CellEndpoint := screenA142000Rows05760_05792++screenA142000Rows05792_05824
theorem screenA142000Block05760_05824 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05760 screenA142000Boundary05824 screenA142000Rows05760_05824 :=
  screenA142000Block05760_05792.append screenA142000Block05792_05824

def screenA142000Rows05824_05888 : List CellEndpoint := screenA142000Rows05824_05856++screenA142000Rows05856_05888
theorem screenA142000Block05824_05888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05824 screenA142000Boundary05888 screenA142000Rows05824_05888 :=
  screenA142000Block05824_05856.append screenA142000Block05856_05888

def screenA142000Rows05760_05888 : List CellEndpoint := screenA142000Rows05760_05824++screenA142000Rows05824_05888
theorem screenA142000Block05760_05888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05760 screenA142000Boundary05888 screenA142000Rows05760_05888 :=
  screenA142000Block05760_05824.append screenA142000Block05824_05888

def screenA142000Rows05632_05888 : List CellEndpoint := screenA142000Rows05632_05760++screenA142000Rows05760_05888
theorem screenA142000Block05632_05888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05632 screenA142000Boundary05888 screenA142000Rows05632_05888 :=
  screenA142000Block05632_05760.append screenA142000Block05760_05888

def screenA142000Rows05888_05952 : List CellEndpoint := screenA142000Rows05888_05920++screenA142000Rows05920_05952
theorem screenA142000Block05888_05952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05888 screenA142000Boundary05952 screenA142000Rows05888_05952 :=
  screenA142000Block05888_05920.append screenA142000Block05920_05952

def screenA142000Rows05952_06016 : List CellEndpoint := screenA142000Rows05952_05984++screenA142000Rows05984_06016
theorem screenA142000Block05952_06016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05952 screenA142000Boundary06016 screenA142000Rows05952_06016 :=
  screenA142000Block05952_05984.append screenA142000Block05984_06016

def screenA142000Rows05888_06016 : List CellEndpoint := screenA142000Rows05888_05952++screenA142000Rows05952_06016
theorem screenA142000Block05888_06016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05888 screenA142000Boundary06016 screenA142000Rows05888_06016 :=
  screenA142000Block05888_05952.append screenA142000Block05952_06016

def screenA142000Rows06016_06080 : List CellEndpoint := screenA142000Rows06016_06048++screenA142000Rows06048_06080
theorem screenA142000Block06016_06080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06016 screenA142000Boundary06080 screenA142000Rows06016_06080 :=
  screenA142000Block06016_06048.append screenA142000Block06048_06080

def screenA142000Rows06080_06144 : List CellEndpoint := screenA142000Rows06080_06112++screenA142000Rows06112_06144
theorem screenA142000Block06080_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06080 screenA142000Boundary06144 screenA142000Rows06080_06144 :=
  screenA142000Block06080_06112.append screenA142000Block06112_06144

def screenA142000Rows06016_06144 : List CellEndpoint := screenA142000Rows06016_06080++screenA142000Rows06080_06144
theorem screenA142000Block06016_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06016 screenA142000Boundary06144 screenA142000Rows06016_06144 :=
  screenA142000Block06016_06080.append screenA142000Block06080_06144

def screenA142000Rows05888_06144 : List CellEndpoint := screenA142000Rows05888_06016++screenA142000Rows06016_06144
theorem screenA142000Block05888_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05888 screenA142000Boundary06144 screenA142000Rows05888_06144 :=
  screenA142000Block05888_06016.append screenA142000Block06016_06144

def screenA142000Rows05632_06144 : List CellEndpoint := screenA142000Rows05632_05888++screenA142000Rows05888_06144
theorem screenA142000Block05632_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05632 screenA142000Boundary06144 screenA142000Rows05632_06144 :=
  screenA142000Block05632_05888.append screenA142000Block05888_06144

end V8.RealModel.ScreenGrid
