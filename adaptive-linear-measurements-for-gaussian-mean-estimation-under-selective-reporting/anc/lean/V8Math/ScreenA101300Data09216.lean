import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows09216_09248 : List CellEndpoint := [
  ⟨3311971,3610417⟩,
  ⟨3311909,3610361⟩,
  ⟨3311847,3610305⟩,
  ⟨3311785,3610248⟩,
  ⟨3311723,3610192⟩,
  ⟨3311661,3610136⟩,
  ⟨3311599,3610080⟩,
  ⟨3311537,3610023⟩,
  ⟨3311475,3609967⟩,
  ⟨3311413,3609911⟩,
  ⟨3311351,3609855⟩,
  ⟨3311289,3609799⟩,
  ⟨3311227,3609742⟩,
  ⟨3311166,3609686⟩,
  ⟨3311104,3609630⟩,
  ⟨3311042,3609574⟩,
  ⟨3310980,3609517⟩,
  ⟨3310918,3609461⟩,
  ⟨3310856,3609405⟩,
  ⟨3310794,3609349⟩,
  ⟨3310732,3609293⟩,
  ⟨3310670,3609237⟩,
  ⟨3310608,3609180⟩,
  ⟨3310547,3609124⟩,
  ⟨3310485,3609068⟩,
  ⟨3310423,3609012⟩,
  ⟨3310361,3608956⟩,
  ⟨3310299,3608900⟩,
  ⟨3310237,3608843⟩,
  ⟨3310175,3608787⟩,
  ⟨3310114,3608731⟩,
  ⟨3310052,3608675⟩
]

theorem screenA101300Block09216_09248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09216 screenA101300Boundary09248 screenA101300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9216 screenA101300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09248_09280 : List CellEndpoint := [
  ⟨3309990,3608619⟩,
  ⟨3309928,3608563⟩,
  ⟨3309866,3608507⟩,
  ⟨3309805,3608451⟩,
  ⟨3309743,3608395⟩,
  ⟨3309681,3608338⟩,
  ⟨3309619,3608282⟩,
  ⟨3309557,3608226⟩,
  ⟨3309496,3608170⟩,
  ⟨3309434,3608114⟩,
  ⟨3309372,3608058⟩,
  ⟨3309310,3608002⟩,
  ⟨3309249,3607946⟩,
  ⟨3309187,3607890⟩,
  ⟨3309125,3607834⟩,
  ⟨3309063,3607778⟩,
  ⟨3309002,3607722⟩,
  ⟨3308940,3607666⟩,
  ⟨3308878,3607610⟩,
  ⟨3308816,3607554⟩,
  ⟨3308755,3607498⟩,
  ⟨3308693,3607442⟩,
  ⟨3308631,3607386⟩,
  ⟨3308570,3607330⟩,
  ⟨3308508,3607274⟩,
  ⟨3308446,3607218⟩,
  ⟨3308384,3607162⟩,
  ⟨3308323,3607106⟩,
  ⟨3308261,3607050⟩,
  ⟨3308199,3606994⟩,
  ⟨3308138,3606938⟩,
  ⟨3308076,3606882⟩
]

theorem screenA101300Block09248_09280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09248 screenA101300Boundary09280 screenA101300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9248 screenA101300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09280_09312 : List CellEndpoint := [
  ⟨3308014,3606826⟩,
  ⟨3307953,3606770⟩,
  ⟨3307891,3606714⟩,
  ⟨3307830,3606658⟩,
  ⟨3307768,3606602⟩,
  ⟨3307706,3606546⟩,
  ⟨3307645,3606490⟩,
  ⟨3307583,3606434⟩,
  ⟨3307521,3606379⟩,
  ⟨3307460,3606323⟩,
  ⟨3307398,3606267⟩,
  ⟨3307337,3606211⟩,
  ⟨3307275,3606155⟩,
  ⟨3307213,3606099⟩,
  ⟨3307152,3606043⟩,
  ⟨3307090,3605987⟩,
  ⟨3307029,3605932⟩,
  ⟨3306967,3605876⟩,
  ⟨3306906,3605820⟩,
  ⟨3306844,3605764⟩,
  ⟨3306783,3605708⟩,
  ⟨3306721,3605652⟩,
  ⟨3306659,3605596⟩,
  ⟨3306598,3605541⟩,
  ⟨3306536,3605485⟩,
  ⟨3306475,3605429⟩,
  ⟨3306413,3605373⟩,
  ⟨3306352,3605317⟩,
  ⟨3306290,3605262⟩,
  ⟨3306229,3605206⟩,
  ⟨3306167,3605150⟩,
  ⟨3306106,3605094⟩
]

theorem screenA101300Block09280_09312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09280 screenA101300Boundary09312 screenA101300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9280 screenA101300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09312_09344 : List CellEndpoint := [
  ⟨3306044,3605038⟩,
  ⟨3305983,3604983⟩,
  ⟨3305921,3604927⟩,
  ⟨3305860,3604871⟩,
  ⟨3305799,3604815⟩,
  ⟨3305737,3604760⟩,
  ⟨3305676,3604704⟩,
  ⟨3305614,3604648⟩,
  ⟨3305553,3604592⟩,
  ⟨3305491,3604537⟩,
  ⟨3305430,3604481⟩,
  ⟨3305368,3604425⟩,
  ⟨3305307,3604369⟩,
  ⟨3305246,3604314⟩,
  ⟨3305184,3604258⟩,
  ⟨3305123,3604202⟩,
  ⟨3305061,3604147⟩,
  ⟨3305000,3604091⟩,
  ⟨3304939,3604035⟩,
  ⟨3304877,3603980⟩,
  ⟨3304816,3603924⟩,
  ⟨3304754,3603868⟩,
  ⟨3304693,3603813⟩,
  ⟨3304632,3603757⟩,
  ⟨3304570,3603701⟩,
  ⟨3304509,3603646⟩,
  ⟨3304448,3603590⟩,
  ⟨3304386,3603534⟩,
  ⟨3304325,3603479⟩,
  ⟨3304263,3603423⟩,
  ⟨3304202,3603367⟩,
  ⟨3304141,3603312⟩
]

theorem screenA101300Block09312_09344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09312 screenA101300Boundary09344 screenA101300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9312 screenA101300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09344_09376 : List CellEndpoint := [
  ⟨3304079,3603256⟩,
  ⟨3304018,3603201⟩,
  ⟨3303957,3603145⟩,
  ⟨3303896,3603089⟩,
  ⟨3303834,3603034⟩,
  ⟨3303773,3602978⟩,
  ⟨3303712,3602923⟩,
  ⟨3303650,3602867⟩,
  ⟨3303589,3602811⟩,
  ⟨3303528,3602756⟩,
  ⟨3303466,3602700⟩,
  ⟨3303405,3602645⟩,
  ⟨3303344,3602589⟩,
  ⟨3303283,3602534⟩,
  ⟨3303221,3602478⟩,
  ⟨3303160,3602423⟩,
  ⟨3303099,3602367⟩,
  ⟨3303038,3602312⟩,
  ⟨3302976,3602256⟩,
  ⟨3302915,3602201⟩,
  ⟨3302854,3602145⟩,
  ⟨3302793,3602089⟩,
  ⟨3302732,3602034⟩,
  ⟨3302670,3601978⟩,
  ⟨3302609,3601923⟩,
  ⟨3302548,3601868⟩,
  ⟨3302487,3601812⟩,
  ⟨3302426,3601757⟩,
  ⟨3302364,3601701⟩,
  ⟨3302303,3601646⟩,
  ⟨3302242,3601590⟩,
  ⟨3302181,3601535⟩
]

theorem screenA101300Block09344_09376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09344 screenA101300Boundary09376 screenA101300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9344 screenA101300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09376_09408 : List CellEndpoint := [
  ⟨3302120,3601479⟩,
  ⟨3302059,3601424⟩,
  ⟨3301997,3601368⟩,
  ⟨3301936,3601313⟩,
  ⟨3301875,3601258⟩,
  ⟨3301814,3601202⟩,
  ⟨3301753,3601147⟩,
  ⟨3301692,3601091⟩,
  ⟨3301631,3601036⟩,
  ⟨3301569,3600980⟩,
  ⟨3301508,3600925⟩,
  ⟨3301447,3600870⟩,
  ⟨3301386,3600814⟩,
  ⟨3301325,3600759⟩,
  ⟨3301264,3600704⟩,
  ⟨3301203,3600648⟩,
  ⟨3301142,3600593⟩,
  ⟨3301081,3600537⟩,
  ⟨3301020,3600482⟩,
  ⟨3300959,3600427⟩,
  ⟨3300898,3600371⟩,
  ⟨3300836,3600316⟩,
  ⟨3300775,3600261⟩,
  ⟨3300714,3600205⟩,
  ⟨3300653,3600150⟩,
  ⟨3300592,3600095⟩,
  ⟨3300531,3600039⟩,
  ⟨3300470,3599984⟩,
  ⟨3300409,3599929⟩,
  ⟨3300348,3599874⟩,
  ⟨3300287,3599818⟩,
  ⟨3300226,3599763⟩
]

theorem screenA101300Block09376_09408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09376 screenA101300Boundary09408 screenA101300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9376 screenA101300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09408_09440 : List CellEndpoint := [
  ⟨3300165,3599708⟩,
  ⟨3300104,3599652⟩,
  ⟨3300043,3599597⟩,
  ⟨3299982,3599542⟩,
  ⟨3299921,3599487⟩,
  ⟨3299860,3599431⟩,
  ⟨3299799,3599376⟩,
  ⟨3299738,3599321⟩,
  ⟨3299677,3599266⟩,
  ⟨3299617,3599210⟩,
  ⟨3299556,3599155⟩,
  ⟨3299495,3599100⟩,
  ⟨3299434,3599045⟩,
  ⟨3299373,3598989⟩,
  ⟨3299312,3598934⟩,
  ⟨3299251,3598879⟩,
  ⟨3299190,3598824⟩,
  ⟨3299129,3598769⟩,
  ⟨3299068,3598713⟩,
  ⟨3299007,3598658⟩,
  ⟨3298946,3598603⟩,
  ⟨3298886,3598548⟩,
  ⟨3298825,3598493⟩,
  ⟨3298764,3598438⟩,
  ⟨3298703,3598382⟩,
  ⟨3298642,3598327⟩,
  ⟨3298581,3598272⟩,
  ⟨3298520,3598217⟩,
  ⟨3298459,3598162⟩,
  ⟨3298399,3598107⟩,
  ⟨3298338,3598052⟩,
  ⟨3298277,3597996⟩
]

theorem screenA101300Block09408_09440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09408 screenA101300Boundary09440 screenA101300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9408 screenA101300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09440_09472 : List CellEndpoint := [
  ⟨3298216,3597941⟩,
  ⟨3298155,3597886⟩,
  ⟨3298094,3597831⟩,
  ⟨3298034,3597776⟩,
  ⟨3297973,3597721⟩,
  ⟨3297912,3597666⟩,
  ⟨3297851,3597611⟩,
  ⟨3297790,3597556⟩,
  ⟨3297730,3597501⟩,
  ⟨3297669,3597445⟩,
  ⟨3297608,3597390⟩,
  ⟨3297547,3597335⟩,
  ⟨3297486,3597280⟩,
  ⟨3297426,3597225⟩,
  ⟨3297365,3597170⟩,
  ⟨3297304,3597115⟩,
  ⟨3297243,3597060⟩,
  ⟨3297182,3597005⟩,
  ⟨3297122,3596950⟩,
  ⟨3297061,3596895⟩,
  ⟨3297000,3596840⟩,
  ⟨3296939,3596785⟩,
  ⟨3296879,3596730⟩,
  ⟨3296818,3596675⟩,
  ⟨3296757,3596620⟩,
  ⟨3296697,3596565⟩,
  ⟨3296636,3596510⟩,
  ⟨3296575,3596455⟩,
  ⟨3296514,3596400⟩,
  ⟨3296454,3596345⟩,
  ⟨3296393,3596290⟩,
  ⟨3296332,3596235⟩
]

theorem screenA101300Block09440_09472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09440 screenA101300Boundary09472 screenA101300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9440 screenA101300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09472_09504 : List CellEndpoint := [
  ⟨3296272,3596180⟩,
  ⟨3296211,3596125⟩,
  ⟨3296150,3596070⟩,
  ⟨3296090,3596015⟩,
  ⟨3296029,3595960⟩,
  ⟨3295968,3595905⟩,
  ⟨3295908,3595850⟩,
  ⟨3295847,3595796⟩,
  ⟨3295786,3595741⟩,
  ⟨3295726,3595686⟩,
  ⟨3295665,3595631⟩,
  ⟨3295605,3595576⟩,
  ⟨3295544,3595521⟩,
  ⟨3295483,3595466⟩,
  ⟨3295423,3595411⟩,
  ⟨3295362,3595356⟩,
  ⟨3295301,3595301⟩,
  ⟨3295241,3595247⟩,
  ⟨3295180,3595192⟩,
  ⟨3295120,3595137⟩,
  ⟨3295059,3595082⟩,
  ⟨3294999,3595027⟩,
  ⟨3294938,3594972⟩,
  ⟨3294877,3594917⟩,
  ⟨3294817,3594863⟩,
  ⟨3294756,3594808⟩,
  ⟨3294696,3594753⟩,
  ⟨3294635,3594698⟩,
  ⟨3294575,3594643⟩,
  ⟨3294514,3594589⟩,
  ⟨3294454,3594534⟩,
  ⟨3294393,3594479⟩
]

theorem screenA101300Block09472_09504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09472 screenA101300Boundary09504 screenA101300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9472 screenA101300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09504_09536 : List CellEndpoint := [
  ⟨3294333,3594424⟩,
  ⟨3294272,3594369⟩,
  ⟨3294212,3594315⟩,
  ⟨3294151,3594260⟩,
  ⟨3294091,3594205⟩,
  ⟨3294030,3594150⟩,
  ⟨3293970,3594095⟩,
  ⟨3293909,3594041⟩,
  ⟨3293849,3593986⟩,
  ⟨3293788,3593931⟩,
  ⟨3293728,3593876⟩,
  ⟨3293667,3593822⟩,
  ⟨3293607,3593767⟩,
  ⟨3293546,3593712⟩,
  ⟨3293486,3593658⟩,
  ⟨3293425,3593603⟩,
  ⟨3293365,3593548⟩,
  ⟨3293305,3593493⟩,
  ⟨3293244,3593439⟩,
  ⟨3293184,3593384⟩,
  ⟨3293123,3593329⟩,
  ⟨3293063,3593275⟩,
  ⟨3293002,3593220⟩,
  ⟨3292942,3593165⟩,
  ⟨3292882,3593111⟩,
  ⟨3292821,3593056⟩,
  ⟨3292761,3593001⟩,
  ⟨3292701,3592947⟩,
  ⟨3292640,3592892⟩,
  ⟨3292580,3592837⟩,
  ⟨3292519,3592783⟩,
  ⟨3292459,3592728⟩
]

theorem screenA101300Block09504_09536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09504 screenA101300Boundary09536 screenA101300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9504 screenA101300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09536_09568 : List CellEndpoint := [
  ⟨3292399,3592673⟩,
  ⟨3292338,3592619⟩,
  ⟨3292278,3592564⟩,
  ⟨3292218,3592509⟩,
  ⟨3292157,3592455⟩,
  ⟨3292097,3592400⟩,
  ⟨3292037,3592346⟩,
  ⟨3291976,3592291⟩,
  ⟨3291916,3592236⟩,
  ⟨3291856,3592182⟩,
  ⟨3291795,3592127⟩,
  ⟨3291735,3592073⟩,
  ⟨3291675,3592018⟩,
  ⟨3291614,3591963⟩,
  ⟨3291554,3591909⟩,
  ⟨3291494,3591854⟩,
  ⟨3291434,3591800⟩,
  ⟨3291373,3591745⟩,
  ⟨3291313,3591691⟩,
  ⟨3291253,3591636⟩,
  ⟨3291192,3591582⟩,
  ⟨3291132,3591527⟩,
  ⟨3291072,3591473⟩,
  ⟨3291012,3591418⟩,
  ⟨3290951,3591364⟩,
  ⟨3290891,3591309⟩,
  ⟨3290831,3591255⟩,
  ⟨3290771,3591200⟩,
  ⟨3290710,3591146⟩,
  ⟨3290650,3591091⟩,
  ⟨3290590,3591037⟩,
  ⟨3290530,3590982⟩
]

theorem screenA101300Block09536_09568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09536 screenA101300Boundary09568 screenA101300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9536 screenA101300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09568_09600 : List CellEndpoint := [
  ⟨3290470,3590928⟩,
  ⟨3290409,3590873⟩,
  ⟨3290349,3590819⟩,
  ⟨3290289,3590764⟩,
  ⟨3290229,3590710⟩,
  ⟨3290169,3590655⟩,
  ⟨3290108,3590601⟩,
  ⟨3290048,3590546⟩,
  ⟨3289988,3590492⟩,
  ⟨3289928,3590438⟩,
  ⟨3289868,3590383⟩,
  ⟨3289808,3590329⟩,
  ⟨3289747,3590274⟩,
  ⟨3289687,3590220⟩,
  ⟨3289627,3590165⟩,
  ⟨3289567,3590111⟩,
  ⟨3289507,3590057⟩,
  ⟨3289447,3590002⟩,
  ⟨3289387,3589948⟩,
  ⟨3289326,3589893⟩,
  ⟨3289266,3589839⟩,
  ⟨3289206,3589785⟩,
  ⟨3289146,3589730⟩,
  ⟨3289086,3589676⟩,
  ⟨3289026,3589622⟩,
  ⟨3288966,3589567⟩,
  ⟨3288906,3589513⟩,
  ⟨3288846,3589459⟩,
  ⟨3288786,3589404⟩,
  ⟨3288726,3589350⟩,
  ⟨3288666,3589296⟩,
  ⟨3288605,3589241⟩
]

theorem screenA101300Block09568_09600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09568 screenA101300Boundary09600 screenA101300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9568 screenA101300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09600_09632 : List CellEndpoint := [
  ⟨3288545,3589187⟩,
  ⟨3288485,3589133⟩,
  ⟨3288425,3589078⟩,
  ⟨3288365,3589024⟩,
  ⟨3288305,3588970⟩,
  ⟨3288245,3588915⟩,
  ⟨3288185,3588861⟩,
  ⟨3288125,3588807⟩,
  ⟨3288065,3588753⟩,
  ⟨3288005,3588698⟩,
  ⟨3287945,3588644⟩,
  ⟨3287885,3588590⟩,
  ⟨3287825,3588536⟩,
  ⟨3287765,3588481⟩,
  ⟨3287705,3588427⟩,
  ⟨3287645,3588373⟩,
  ⟨3287585,3588319⟩,
  ⟨3287525,3588264⟩,
  ⟨3287465,3588210⟩,
  ⟨3287405,3588156⟩,
  ⟨3287345,3588102⟩,
  ⟨3287286,3588047⟩,
  ⟨3287226,3587993⟩,
  ⟨3287166,3587939⟩,
  ⟨3287106,3587885⟩,
  ⟨3287046,3587831⟩,
  ⟨3286986,3587776⟩,
  ⟨3286926,3587722⟩,
  ⟨3286866,3587668⟩,
  ⟨3286806,3587614⟩,
  ⟨3286746,3587560⟩,
  ⟨3286686,3587506⟩
]

theorem screenA101300Block09600_09632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09600 screenA101300Boundary09632 screenA101300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9600 screenA101300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09632_09664 : List CellEndpoint := [
  ⟨3286626,3587451⟩,
  ⟨3286566,3587397⟩,
  ⟨3286507,3587343⟩,
  ⟨3286447,3587289⟩,
  ⟨3286387,3587235⟩,
  ⟨3286327,3587181⟩,
  ⟨3286267,3587127⟩,
  ⟨3286207,3587072⟩,
  ⟨3286147,3587018⟩,
  ⟨3286088,3586964⟩,
  ⟨3286028,3586910⟩,
  ⟨3285968,3586856⟩,
  ⟨3285908,3586802⟩,
  ⟨3285848,3586748⟩,
  ⟨3285788,3586694⟩,
  ⟨3285729,3586640⟩,
  ⟨3285669,3586585⟩,
  ⟨3285609,3586531⟩,
  ⟨3285549,3586477⟩,
  ⟨3285489,3586423⟩,
  ⟨3285429,3586369⟩,
  ⟨3285370,3586315⟩,
  ⟨3285310,3586261⟩,
  ⟨3285250,3586207⟩,
  ⟨3285190,3586153⟩,
  ⟨3285131,3586099⟩,
  ⟨3285071,3586045⟩,
  ⟨3285011,3585991⟩,
  ⟨3284951,3585937⟩,
  ⟨3284891,3585883⟩,
  ⟨3284832,3585829⟩,
  ⟨3284772,3585775⟩
]

theorem screenA101300Block09632_09664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09632 screenA101300Boundary09664 screenA101300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9632 screenA101300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09664_09696 : List CellEndpoint := [
  ⟨3284712,3585721⟩,
  ⟨3284653,3585667⟩,
  ⟨3284593,3585613⟩,
  ⟨3284533,3585559⟩,
  ⟨3284473,3585505⟩,
  ⟨3284414,3585451⟩,
  ⟨3284354,3585397⟩,
  ⟨3284294,3585343⟩,
  ⟨3284234,3585289⟩,
  ⟨3284175,3585235⟩,
  ⟨3284115,3585181⟩,
  ⟨3284055,3585127⟩,
  ⟨3283996,3585073⟩,
  ⟨3283936,3585019⟩,
  ⟨3283876,3584965⟩,
  ⟨3283817,3584911⟩,
  ⟨3283757,3584857⟩,
  ⟨3283697,3584803⟩,
  ⟨3283638,3584750⟩,
  ⟨3283578,3584696⟩,
  ⟨3283518,3584642⟩,
  ⟨3283459,3584588⟩,
  ⟨3283399,3584534⟩,
  ⟨3283339,3584480⟩,
  ⟨3283280,3584426⟩,
  ⟨3283220,3584372⟩,
  ⟨3283161,3584318⟩,
  ⟨3283101,3584265⟩,
  ⟨3283041,3584211⟩,
  ⟨3282982,3584157⟩,
  ⟨3282922,3584103⟩,
  ⟨3282863,3584049⟩
]

theorem screenA101300Block09664_09696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09664 screenA101300Boundary09696 screenA101300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9664 screenA101300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09696_09728 : List CellEndpoint := [
  ⟨3282803,3583995⟩,
  ⟨3282743,3583941⟩,
  ⟨3282684,3583888⟩,
  ⟨3282624,3583834⟩,
  ⟨3282565,3583780⟩,
  ⟨3282505,3583726⟩,
  ⟨3282446,3583672⟩,
  ⟨3282386,3583618⟩,
  ⟨3282326,3583565⟩,
  ⟨3282267,3583511⟩,
  ⟨3282207,3583457⟩,
  ⟨3282148,3583403⟩,
  ⟨3282088,3583349⟩,
  ⟨3282029,3583296⟩,
  ⟨3281969,3583242⟩,
  ⟨3281910,3583188⟩,
  ⟨3281850,3583134⟩,
  ⟨3281791,3583081⟩,
  ⟨3281731,3583027⟩,
  ⟨3281672,3582973⟩,
  ⟨3281612,3582919⟩,
  ⟨3281553,3582865⟩,
  ⟨3281493,3582812⟩,
  ⟨3281434,3582758⟩,
  ⟨3281374,3582704⟩,
  ⟨3281315,3582651⟩,
  ⟨3281255,3582597⟩,
  ⟨3281196,3582543⟩,
  ⟨3281136,3582489⟩,
  ⟨3281077,3582436⟩,
  ⟨3281017,3582382⟩,
  ⟨3280958,3582328⟩
]

theorem screenA101300Block09696_09728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09696 screenA101300Boundary09728 screenA101300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9696 screenA101300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09216_09280 : List CellEndpoint := screenA101300Rows09216_09248++screenA101300Rows09248_09280
theorem screenA101300Block09216_09280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09216 screenA101300Boundary09280 screenA101300Rows09216_09280 :=
  screenA101300Block09216_09248.append screenA101300Block09248_09280

def screenA101300Rows09280_09344 : List CellEndpoint := screenA101300Rows09280_09312++screenA101300Rows09312_09344
theorem screenA101300Block09280_09344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09280 screenA101300Boundary09344 screenA101300Rows09280_09344 :=
  screenA101300Block09280_09312.append screenA101300Block09312_09344

def screenA101300Rows09216_09344 : List CellEndpoint := screenA101300Rows09216_09280++screenA101300Rows09280_09344
theorem screenA101300Block09216_09344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09216 screenA101300Boundary09344 screenA101300Rows09216_09344 :=
  screenA101300Block09216_09280.append screenA101300Block09280_09344

def screenA101300Rows09344_09408 : List CellEndpoint := screenA101300Rows09344_09376++screenA101300Rows09376_09408
theorem screenA101300Block09344_09408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09344 screenA101300Boundary09408 screenA101300Rows09344_09408 :=
  screenA101300Block09344_09376.append screenA101300Block09376_09408

def screenA101300Rows09408_09472 : List CellEndpoint := screenA101300Rows09408_09440++screenA101300Rows09440_09472
theorem screenA101300Block09408_09472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09408 screenA101300Boundary09472 screenA101300Rows09408_09472 :=
  screenA101300Block09408_09440.append screenA101300Block09440_09472

def screenA101300Rows09344_09472 : List CellEndpoint := screenA101300Rows09344_09408++screenA101300Rows09408_09472
theorem screenA101300Block09344_09472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09344 screenA101300Boundary09472 screenA101300Rows09344_09472 :=
  screenA101300Block09344_09408.append screenA101300Block09408_09472

def screenA101300Rows09216_09472 : List CellEndpoint := screenA101300Rows09216_09344++screenA101300Rows09344_09472
theorem screenA101300Block09216_09472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09216 screenA101300Boundary09472 screenA101300Rows09216_09472 :=
  screenA101300Block09216_09344.append screenA101300Block09344_09472

def screenA101300Rows09472_09536 : List CellEndpoint := screenA101300Rows09472_09504++screenA101300Rows09504_09536
theorem screenA101300Block09472_09536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09472 screenA101300Boundary09536 screenA101300Rows09472_09536 :=
  screenA101300Block09472_09504.append screenA101300Block09504_09536

def screenA101300Rows09536_09600 : List CellEndpoint := screenA101300Rows09536_09568++screenA101300Rows09568_09600
theorem screenA101300Block09536_09600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09536 screenA101300Boundary09600 screenA101300Rows09536_09600 :=
  screenA101300Block09536_09568.append screenA101300Block09568_09600

def screenA101300Rows09472_09600 : List CellEndpoint := screenA101300Rows09472_09536++screenA101300Rows09536_09600
theorem screenA101300Block09472_09600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09472 screenA101300Boundary09600 screenA101300Rows09472_09600 :=
  screenA101300Block09472_09536.append screenA101300Block09536_09600

def screenA101300Rows09600_09664 : List CellEndpoint := screenA101300Rows09600_09632++screenA101300Rows09632_09664
theorem screenA101300Block09600_09664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09600 screenA101300Boundary09664 screenA101300Rows09600_09664 :=
  screenA101300Block09600_09632.append screenA101300Block09632_09664

def screenA101300Rows09664_09728 : List CellEndpoint := screenA101300Rows09664_09696++screenA101300Rows09696_09728
theorem screenA101300Block09664_09728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09664 screenA101300Boundary09728 screenA101300Rows09664_09728 :=
  screenA101300Block09664_09696.append screenA101300Block09696_09728

def screenA101300Rows09600_09728 : List CellEndpoint := screenA101300Rows09600_09664++screenA101300Rows09664_09728
theorem screenA101300Block09600_09728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09600 screenA101300Boundary09728 screenA101300Rows09600_09728 :=
  screenA101300Block09600_09664.append screenA101300Block09664_09728

def screenA101300Rows09472_09728 : List CellEndpoint := screenA101300Rows09472_09600++screenA101300Rows09600_09728
theorem screenA101300Block09472_09728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09472 screenA101300Boundary09728 screenA101300Rows09472_09728 :=
  screenA101300Block09472_09600.append screenA101300Block09600_09728

def screenA101300Rows09216_09728 : List CellEndpoint := screenA101300Rows09216_09472++screenA101300Rows09472_09728
theorem screenA101300Block09216_09728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09216 screenA101300Boundary09728 screenA101300Rows09216_09728 :=
  screenA101300Block09216_09472.append screenA101300Block09472_09728

end V8.RealModel.ScreenGrid
