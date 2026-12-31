import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows12288_12320 : List CellEndpoint := [
  ⟨3260696,3567274⟩,
  ⟨3260648,3567232⟩,
  ⟨3260600,3567189⟩,
  ⟨3260551,3567146⟩,
  ⟨3260503,3567104⟩,
  ⟨3260455,3567061⟩,
  ⟨3260407,3567019⟩,
  ⟨3260359,3566976⟩,
  ⟨3260311,3566933⟩,
  ⟨3260263,3566891⟩,
  ⟨3260215,3566848⟩,
  ⟨3260167,3566805⟩,
  ⟨3260118,3566763⟩,
  ⟨3260070,3566720⟩,
  ⟨3260022,3566677⟩,
  ⟨3259974,3566635⟩,
  ⟨3259926,3566592⟩,
  ⟨3259878,3566550⟩,
  ⟨3259830,3566507⟩,
  ⟨3259782,3566464⟩,
  ⟨3259734,3566422⟩,
  ⟨3259686,3566379⟩,
  ⟨3259638,3566337⟩,
  ⟨3259590,3566294⟩,
  ⟨3259542,3566251⟩,
  ⟨3259493,3566209⟩,
  ⟨3259445,3566166⟩,
  ⟨3259397,3566124⟩,
  ⟨3259349,3566081⟩,
  ⟨3259301,3566038⟩,
  ⟨3259253,3565996⟩,
  ⟨3259205,3565953⟩
]

theorem screenA148300Block12288_12320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary12320 screenA148300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12288 screenA148300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12320_12352 : List CellEndpoint := [
  ⟨3259157,3565911⟩,
  ⟨3259109,3565868⟩,
  ⟨3259061,3565826⟩,
  ⟨3259013,3565783⟩,
  ⟨3258965,3565741⟩,
  ⟨3258917,3565698⟩,
  ⟨3258869,3565655⟩,
  ⟨3258821,3565613⟩,
  ⟨3258773,3565570⟩,
  ⟨3258725,3565528⟩,
  ⟨3258677,3565485⟩,
  ⟨3258629,3565443⟩,
  ⟨3258581,3565400⟩,
  ⟨3258533,3565358⟩,
  ⟨3258485,3565315⟩,
  ⟨3258437,3565273⟩,
  ⟨3258389,3565230⟩,
  ⟨3258341,3565188⟩,
  ⟨3258293,3565145⟩,
  ⟨3258245,3565103⟩,
  ⟨3258197,3565060⟩,
  ⟨3258149,3565017⟩,
  ⟨3258101,3564975⟩,
  ⟨3258053,3564932⟩,
  ⟨3258005,3564890⟩,
  ⟨3257957,3564847⟩,
  ⟨3257909,3564805⟩,
  ⟨3257861,3564763⟩,
  ⟨3257813,3564720⟩,
  ⟨3257765,3564678⟩,
  ⟨3257717,3564635⟩,
  ⟨3257669,3564593⟩
]

theorem screenA148300Block12320_12352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12320 screenA148300Boundary12352 screenA148300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12320 screenA148300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12352_12384 : List CellEndpoint := [
  ⟨3257621,3564550⟩,
  ⟨3257573,3564508⟩,
  ⟨3257525,3564465⟩,
  ⟨3257477,3564423⟩,
  ⟨3257430,3564380⟩,
  ⟨3257382,3564338⟩,
  ⟨3257334,3564295⟩,
  ⟨3257286,3564253⟩,
  ⟨3257238,3564210⟩,
  ⟨3257190,3564168⟩,
  ⟨3257142,3564126⟩,
  ⟨3257094,3564083⟩,
  ⟨3257046,3564041⟩,
  ⟨3256998,3563998⟩,
  ⟨3256950,3563956⟩,
  ⟨3256902,3563913⟩,
  ⟨3256855,3563871⟩,
  ⟨3256807,3563829⟩,
  ⟨3256759,3563786⟩,
  ⟨3256711,3563744⟩,
  ⟨3256663,3563701⟩,
  ⟨3256615,3563659⟩,
  ⟨3256567,3563616⟩,
  ⟨3256519,3563574⟩,
  ⟨3256471,3563532⟩,
  ⟨3256424,3563489⟩,
  ⟨3256376,3563447⟩,
  ⟨3256328,3563404⟩,
  ⟨3256280,3563362⟩,
  ⟨3256232,3563320⟩,
  ⟨3256184,3563277⟩,
  ⟨3256136,3563235⟩
]

theorem screenA148300Block12352_12384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12352 screenA148300Boundary12384 screenA148300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12352 screenA148300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12384_12416 : List CellEndpoint := [
  ⟨3256089,3563193⟩,
  ⟨3256041,3563150⟩,
  ⟨3255993,3563108⟩,
  ⟨3255945,3563065⟩,
  ⟨3255897,3563023⟩,
  ⟨3255849,3562981⟩,
  ⟨3255801,3562938⟩,
  ⟨3255754,3562896⟩,
  ⟨3255706,3562854⟩,
  ⟨3255658,3562811⟩,
  ⟨3255610,3562769⟩,
  ⟨3255562,3562727⟩,
  ⟨3255514,3562684⟩,
  ⟨3255467,3562642⟩,
  ⟨3255419,3562600⟩,
  ⟨3255371,3562557⟩,
  ⟨3255323,3562515⟩,
  ⟨3255275,3562473⟩,
  ⟨3255228,3562430⟩,
  ⟨3255180,3562388⟩,
  ⟨3255132,3562346⟩,
  ⟨3255084,3562303⟩,
  ⟨3255036,3562261⟩,
  ⟨3254989,3562219⟩,
  ⟨3254941,3562176⟩,
  ⟨3254893,3562134⟩,
  ⟨3254845,3562092⟩,
  ⟨3254797,3562049⟩,
  ⟨3254750,3562007⟩,
  ⟨3254702,3561965⟩,
  ⟨3254654,3561923⟩,
  ⟨3254606,3561880⟩
]

theorem screenA148300Block12384_12416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12384 screenA148300Boundary12416 screenA148300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12384 screenA148300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12416_12448 : List CellEndpoint := [
  ⟨3254559,3561838⟩,
  ⟨3254511,3561796⟩,
  ⟨3254463,3561753⟩,
  ⟨3254415,3561711⟩,
  ⟨3254368,3561669⟩,
  ⟨3254320,3561627⟩,
  ⟨3254272,3561584⟩,
  ⟨3254224,3561542⟩,
  ⟨3254177,3561500⟩,
  ⟨3254129,3561458⟩,
  ⟨3254081,3561415⟩,
  ⟨3254033,3561373⟩,
  ⟨3253986,3561331⟩,
  ⟨3253938,3561289⟩,
  ⟨3253890,3561246⟩,
  ⟨3253843,3561204⟩,
  ⟨3253795,3561162⟩,
  ⟨3253747,3561120⟩,
  ⟨3253699,3561077⟩,
  ⟨3253652,3561035⟩,
  ⟨3253604,3560993⟩,
  ⟨3253556,3560951⟩,
  ⟨3253509,3560909⟩,
  ⟨3253461,3560866⟩,
  ⟨3253413,3560824⟩,
  ⟨3253366,3560782⟩,
  ⟨3253318,3560740⟩,
  ⟨3253270,3560697⟩,
  ⟨3253223,3560655⟩,
  ⟨3253175,3560613⟩,
  ⟨3253127,3560571⟩,
  ⟨3253080,3560529⟩
]

theorem screenA148300Block12416_12448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12416 screenA148300Boundary12448 screenA148300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12416 screenA148300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12448_12480 : List CellEndpoint := [
  ⟨3253032,3560487⟩,
  ⟨3252984,3560444⟩,
  ⟨3252937,3560402⟩,
  ⟨3252889,3560360⟩,
  ⟨3252841,3560318⟩,
  ⟨3252794,3560276⟩,
  ⟨3252746,3560233⟩,
  ⟨3252698,3560191⟩,
  ⟨3252651,3560149⟩,
  ⟨3252603,3560107⟩,
  ⟨3252555,3560065⟩,
  ⟨3252508,3560023⟩,
  ⟨3252460,3559980⟩,
  ⟨3252412,3559938⟩,
  ⟨3252365,3559896⟩,
  ⟨3252317,3559854⟩,
  ⟨3252270,3559812⟩,
  ⟨3252222,3559770⟩,
  ⟨3252174,3559728⟩,
  ⟨3252127,3559685⟩,
  ⟨3252079,3559643⟩,
  ⟨3252031,3559601⟩,
  ⟨3251984,3559559⟩,
  ⟨3251936,3559517⟩,
  ⟨3251889,3559475⟩,
  ⟨3251841,3559433⟩,
  ⟨3251793,3559391⟩,
  ⟨3251746,3559349⟩,
  ⟨3251698,3559306⟩,
  ⟨3251651,3559264⟩,
  ⟨3251603,3559222⟩,
  ⟨3251556,3559180⟩
]

theorem screenA148300Block12448_12480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12448 screenA148300Boundary12480 screenA148300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12448 screenA148300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12480_12512 : List CellEndpoint := [
  ⟨3251508,3559138⟩,
  ⟨3251460,3559096⟩,
  ⟨3251413,3559054⟩,
  ⟨3251365,3559012⟩,
  ⟨3251318,3558970⟩,
  ⟨3251270,3558928⟩,
  ⟨3251223,3558886⟩,
  ⟨3251175,3558843⟩,
  ⟨3251127,3558801⟩,
  ⟨3251080,3558759⟩,
  ⟨3251032,3558717⟩,
  ⟨3250985,3558675⟩,
  ⟨3250937,3558633⟩,
  ⟨3250890,3558591⟩,
  ⟨3250842,3558549⟩,
  ⟨3250795,3558507⟩,
  ⟨3250747,3558465⟩,
  ⟨3250699,3558423⟩,
  ⟨3250652,3558381⟩,
  ⟨3250604,3558339⟩,
  ⟨3250557,3558297⟩,
  ⟨3250509,3558255⟩,
  ⟨3250462,3558213⟩,
  ⟨3250414,3558171⟩,
  ⟨3250367,3558129⟩,
  ⟨3250319,3558087⟩,
  ⟨3250272,3558045⟩,
  ⟨3250224,3558003⟩,
  ⟨3250177,3557961⟩,
  ⟨3250129,3557919⟩,
  ⟨3250082,3557877⟩,
  ⟨3250034,3557835⟩
]

theorem screenA148300Block12480_12512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12480 screenA148300Boundary12512 screenA148300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12480 screenA148300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12512_12544 : List CellEndpoint := [
  ⟨3249987,3557793⟩,
  ⟨3249939,3557751⟩,
  ⟨3249892,3557709⟩,
  ⟨3249844,3557667⟩,
  ⟨3249797,3557625⟩,
  ⟨3249749,3557583⟩,
  ⟨3249702,3557541⟩,
  ⟨3249654,3557499⟩,
  ⟨3249607,3557457⟩,
  ⟨3249560,3557415⟩,
  ⟨3249512,3557373⟩,
  ⟨3249465,3557331⟩,
  ⟨3249417,3557289⟩,
  ⟨3249370,3557247⟩,
  ⟨3249322,3557205⟩,
  ⟨3249275,3557163⟩,
  ⟨3249227,3557121⟩,
  ⟨3249180,3557079⟩,
  ⟨3249132,3557037⟩,
  ⟨3249085,3556995⟩,
  ⟨3249038,3556953⟩,
  ⟨3248990,3556911⟩,
  ⟨3248943,3556869⟩,
  ⟨3248895,3556827⟩,
  ⟨3248848,3556785⟩,
  ⟨3248800,3556743⟩,
  ⟨3248753,3556702⟩,
  ⟨3248706,3556660⟩,
  ⟨3248658,3556618⟩,
  ⟨3248611,3556576⟩,
  ⟨3248563,3556534⟩,
  ⟨3248516,3556492⟩
]

theorem screenA148300Block12512_12544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12512 screenA148300Boundary12544 screenA148300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12512 screenA148300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12544_12576 : List CellEndpoint := [
  ⟨3248469,3556450⟩,
  ⟨3248421,3556408⟩,
  ⟨3248374,3556366⟩,
  ⟨3248326,3556324⟩,
  ⟨3248279,3556282⟩,
  ⟨3248232,3556241⟩,
  ⟨3248184,3556199⟩,
  ⟨3248137,3556157⟩,
  ⟨3248090,3556115⟩,
  ⟨3248042,3556073⟩,
  ⟨3247995,3556031⟩,
  ⟨3247947,3555989⟩,
  ⟨3247900,3555947⟩,
  ⟨3247853,3555906⟩,
  ⟨3247805,3555864⟩,
  ⟨3247758,3555822⟩,
  ⟨3247711,3555780⟩,
  ⟨3247663,3555738⟩,
  ⟨3247616,3555696⟩,
  ⟨3247569,3555654⟩,
  ⟨3247521,3555613⟩,
  ⟨3247474,3555571⟩,
  ⟨3247427,3555529⟩,
  ⟨3247379,3555487⟩,
  ⟨3247332,3555445⟩,
  ⟨3247285,3555403⟩,
  ⟨3247237,3555361⟩,
  ⟨3247190,3555320⟩,
  ⟨3247143,3555278⟩,
  ⟨3247095,3555236⟩,
  ⟨3247048,3555194⟩,
  ⟨3247001,3555152⟩
]

theorem screenA148300Block12544_12576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12544 screenA148300Boundary12576 screenA148300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12544 screenA148300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12576_12608 : List CellEndpoint := [
  ⟨3246953,3555111⟩,
  ⟨3246906,3555069⟩,
  ⟨3246859,3555027⟩,
  ⟨3246812,3554985⟩,
  ⟨3246764,3554943⟩,
  ⟨3246717,3554902⟩,
  ⟨3246670,3554860⟩,
  ⟨3246622,3554818⟩,
  ⟨3246575,3554776⟩,
  ⟨3246528,3554734⟩,
  ⟨3246481,3554693⟩,
  ⟨3246433,3554651⟩,
  ⟨3246386,3554609⟩,
  ⟨3246339,3554567⟩,
  ⟨3246291,3554525⟩,
  ⟨3246244,3554484⟩,
  ⟨3246197,3554442⟩,
  ⟨3246150,3554400⟩,
  ⟨3246102,3554358⟩,
  ⟨3246055,3554317⟩,
  ⟨3246008,3554275⟩,
  ⟨3245961,3554233⟩,
  ⟨3245913,3554191⟩,
  ⟨3245866,3554150⟩,
  ⟨3245819,3554108⟩,
  ⟨3245772,3554066⟩,
  ⟨3245724,3554024⟩,
  ⟨3245677,3553983⟩,
  ⟨3245630,3553941⟩,
  ⟨3245583,3553899⟩,
  ⟨3245535,3553857⟩,
  ⟨3245488,3553816⟩
]

theorem screenA148300Block12576_12608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12576 screenA148300Boundary12608 screenA148300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12576 screenA148300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12608_12640 : List CellEndpoint := [
  ⟨3245441,3553774⟩,
  ⟨3245394,3553732⟩,
  ⟨3245347,3553691⟩,
  ⟨3245299,3553649⟩,
  ⟨3245252,3553607⟩,
  ⟨3245205,3553565⟩,
  ⟨3245158,3553524⟩,
  ⟨3245111,3553482⟩,
  ⟨3245063,3553440⟩,
  ⟨3245016,3553399⟩,
  ⟨3244969,3553357⟩,
  ⟨3244922,3553315⟩,
  ⟨3244875,3553274⟩,
  ⟨3244827,3553232⟩,
  ⟨3244780,3553190⟩,
  ⟨3244733,3553149⟩,
  ⟨3244686,3553107⟩,
  ⟨3244639,3553065⟩,
  ⟨3244591,3553023⟩,
  ⟨3244544,3552982⟩,
  ⟨3244497,3552940⟩,
  ⟨3244450,3552898⟩,
  ⟨3244403,3552857⟩,
  ⟨3244356,3552815⟩,
  ⟨3244309,3552774⟩,
  ⟨3244261,3552732⟩,
  ⟨3244214,3552690⟩,
  ⟨3244167,3552649⟩,
  ⟨3244120,3552607⟩,
  ⟨3244073,3552565⟩,
  ⟨3244026,3552524⟩,
  ⟨3243979,3552482⟩
]

theorem screenA148300Block12608_12640 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12608 screenA148300Boundary12640 screenA148300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12608 screenA148300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12640_12672 : List CellEndpoint := [
  ⟨3243931,3552440⟩,
  ⟨3243884,3552399⟩,
  ⟨3243837,3552357⟩,
  ⟨3243790,3552316⟩,
  ⟨3243743,3552274⟩,
  ⟨3243696,3552232⟩,
  ⟨3243649,3552191⟩,
  ⟨3243602,3552149⟩,
  ⟨3243555,3552107⟩,
  ⟨3243507,3552066⟩,
  ⟨3243460,3552024⟩,
  ⟨3243413,3551983⟩,
  ⟨3243366,3551941⟩,
  ⟨3243319,3551899⟩,
  ⟨3243272,3551858⟩,
  ⟨3243225,3551816⟩,
  ⟨3243178,3551775⟩,
  ⟨3243131,3551733⟩,
  ⟨3243084,3551692⟩,
  ⟨3243037,3551650⟩,
  ⟨3242990,3551608⟩,
  ⟨3242942,3551567⟩,
  ⟨3242895,3551525⟩,
  ⟨3242848,3551484⟩,
  ⟨3242801,3551442⟩,
  ⟨3242754,3551401⟩,
  ⟨3242707,3551359⟩,
  ⟨3242660,3551317⟩,
  ⟨3242613,3551276⟩,
  ⟨3242566,3551234⟩,
  ⟨3242519,3551193⟩,
  ⟨3242472,3551151⟩
]

theorem screenA148300Block12640_12672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12640 screenA148300Boundary12672 screenA148300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12640 screenA148300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12672_12704 : List CellEndpoint := [
  ⟨3242425,3551110⟩,
  ⟨3242378,3551068⟩,
  ⟨3242331,3551027⟩,
  ⟨3242284,3550985⟩,
  ⟨3242237,3550944⟩,
  ⟨3242190,3550902⟩,
  ⟨3242143,3550861⟩,
  ⟨3242096,3550819⟩,
  ⟨3242049,3550778⟩,
  ⟨3242002,3550736⟩,
  ⟨3241955,3550694⟩,
  ⟨3241908,3550653⟩,
  ⟨3241861,3550611⟩,
  ⟨3241814,3550570⟩,
  ⟨3241767,3550528⟩,
  ⟨3241720,3550487⟩,
  ⟨3241673,3550445⟩,
  ⟨3241626,3550404⟩,
  ⟨3241579,3550362⟩,
  ⟨3241532,3550321⟩,
  ⟨3241485,3550280⟩,
  ⟨3241438,3550238⟩,
  ⟨3241391,3550197⟩,
  ⟨3241344,3550155⟩,
  ⟨3241297,3550114⟩,
  ⟨3241250,3550072⟩,
  ⟨3241203,3550031⟩,
  ⟨3241156,3549989⟩,
  ⟨3241109,3549948⟩,
  ⟨3241062,3549906⟩,
  ⟨3241015,3549865⟩,
  ⟨3240968,3549823⟩
]

theorem screenA148300Block12672_12704 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12672 screenA148300Boundary12704 screenA148300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12672 screenA148300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12704_12736 : List CellEndpoint := [
  ⟨3240921,3549782⟩,
  ⟨3240874,3549741⟩,
  ⟨3240827,3549699⟩,
  ⟨3240780,3549658⟩,
  ⟨3240733,3549616⟩,
  ⟨3240686,3549575⟩,
  ⟨3240639,3549533⟩,
  ⟨3240592,3549492⟩,
  ⟨3240545,3549450⟩,
  ⟨3240499,3549409⟩,
  ⟨3240452,3549368⟩,
  ⟨3240405,3549326⟩,
  ⟨3240358,3549285⟩,
  ⟨3240311,3549243⟩,
  ⟨3240264,3549202⟩,
  ⟨3240217,3549161⟩,
  ⟨3240170,3549119⟩,
  ⟨3240123,3549078⟩,
  ⟨3240076,3549036⟩,
  ⟨3240029,3548995⟩,
  ⟨3239982,3548954⟩,
  ⟨3239936,3548912⟩,
  ⟨3239889,3548871⟩,
  ⟨3239842,3548829⟩,
  ⟨3239795,3548788⟩,
  ⟨3239748,3548747⟩,
  ⟨3239701,3548705⟩,
  ⟨3239654,3548664⟩,
  ⟨3239607,3548623⟩,
  ⟨3239560,3548581⟩,
  ⟨3239514,3548540⟩,
  ⟨3239467,3548498⟩
]

theorem screenA148300Block12704_12736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12704 screenA148300Boundary12736 screenA148300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12704 screenA148300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12736_12768 : List CellEndpoint := [
  ⟨3239420,3548457⟩,
  ⟨3239373,3548416⟩,
  ⟨3239326,3548374⟩,
  ⟨3239279,3548333⟩,
  ⟨3239232,3548292⟩,
  ⟨3239186,3548250⟩,
  ⟨3239139,3548209⟩,
  ⟨3239092,3548168⟩,
  ⟨3239045,3548126⟩,
  ⟨3238998,3548085⟩,
  ⟨3238951,3548044⟩,
  ⟨3238904,3548002⟩,
  ⟨3238858,3547961⟩,
  ⟨3238811,3547920⟩,
  ⟨3238764,3547878⟩,
  ⟨3238717,3547837⟩,
  ⟨3238670,3547796⟩,
  ⟨3238624,3547754⟩,
  ⟨3238577,3547713⟩,
  ⟨3238530,3547672⟩,
  ⟨3238483,3547631⟩,
  ⟨3238436,3547589⟩,
  ⟨3238389,3547548⟩,
  ⟨3238343,3547507⟩,
  ⟨3238296,3547465⟩,
  ⟨3238249,3547424⟩,
  ⟨3238202,3547383⟩,
  ⟨3238155,3547342⟩,
  ⟨3238109,3547300⟩,
  ⟨3238062,3547259⟩,
  ⟨3238015,3547218⟩,
  ⟨3237968,3547176⟩
]

theorem screenA148300Block12736_12768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12736 screenA148300Boundary12768 screenA148300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12736 screenA148300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12768_12800 : List CellEndpoint := [
  ⟨3237922,3547135⟩,
  ⟨3237875,3547094⟩,
  ⟨3237828,3547053⟩,
  ⟨3237781,3547011⟩,
  ⟨3237734,3546970⟩,
  ⟨3237688,3546929⟩,
  ⟨3237641,3546888⟩,
  ⟨3237594,3546846⟩,
  ⟨3237547,3546805⟩,
  ⟨3237501,3546764⟩,
  ⟨3237454,3546723⟩,
  ⟨3237407,3546681⟩,
  ⟨3237360,3546640⟩,
  ⟨3237314,3546599⟩,
  ⟨3237267,3546558⟩,
  ⟨3237220,3546516⟩,
  ⟨3237174,3546475⟩,
  ⟨3237127,3546434⟩,
  ⟨3237080,3546393⟩,
  ⟨3237033,3546352⟩,
  ⟨3236987,3546310⟩,
  ⟨3236940,3546269⟩,
  ⟨3236893,3546228⟩,
  ⟨3236846,3546187⟩,
  ⟨3236800,3546146⟩,
  ⟨3236753,3546104⟩,
  ⟨3236706,3546063⟩,
  ⟨3236660,3546022⟩,
  ⟨3236613,3545981⟩,
  ⟨3236566,3545940⟩,
  ⟨3236520,3545898⟩,
  ⟨3236473,3545857⟩
]

theorem screenA148300Block12768_12800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12768 screenA148300Boundary12800 screenA148300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 12768 screenA148300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows12288_12352 : List CellEndpoint := screenA148300Rows12288_12320++screenA148300Rows12320_12352
theorem screenA148300Block12288_12352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary12352 screenA148300Rows12288_12352 :=
  screenA148300Block12288_12320.append screenA148300Block12320_12352

def screenA148300Rows12352_12416 : List CellEndpoint := screenA148300Rows12352_12384++screenA148300Rows12384_12416
theorem screenA148300Block12352_12416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12352 screenA148300Boundary12416 screenA148300Rows12352_12416 :=
  screenA148300Block12352_12384.append screenA148300Block12384_12416

def screenA148300Rows12288_12416 : List CellEndpoint := screenA148300Rows12288_12352++screenA148300Rows12352_12416
theorem screenA148300Block12288_12416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary12416 screenA148300Rows12288_12416 :=
  screenA148300Block12288_12352.append screenA148300Block12352_12416

def screenA148300Rows12416_12480 : List CellEndpoint := screenA148300Rows12416_12448++screenA148300Rows12448_12480
theorem screenA148300Block12416_12480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12416 screenA148300Boundary12480 screenA148300Rows12416_12480 :=
  screenA148300Block12416_12448.append screenA148300Block12448_12480

def screenA148300Rows12480_12544 : List CellEndpoint := screenA148300Rows12480_12512++screenA148300Rows12512_12544
theorem screenA148300Block12480_12544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12480 screenA148300Boundary12544 screenA148300Rows12480_12544 :=
  screenA148300Block12480_12512.append screenA148300Block12512_12544

def screenA148300Rows12416_12544 : List CellEndpoint := screenA148300Rows12416_12480++screenA148300Rows12480_12544
theorem screenA148300Block12416_12544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12416 screenA148300Boundary12544 screenA148300Rows12416_12544 :=
  screenA148300Block12416_12480.append screenA148300Block12480_12544

def screenA148300Rows12288_12544 : List CellEndpoint := screenA148300Rows12288_12416++screenA148300Rows12416_12544
theorem screenA148300Block12288_12544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary12544 screenA148300Rows12288_12544 :=
  screenA148300Block12288_12416.append screenA148300Block12416_12544

def screenA148300Rows12544_12608 : List CellEndpoint := screenA148300Rows12544_12576++screenA148300Rows12576_12608
theorem screenA148300Block12544_12608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12544 screenA148300Boundary12608 screenA148300Rows12544_12608 :=
  screenA148300Block12544_12576.append screenA148300Block12576_12608

def screenA148300Rows12608_12672 : List CellEndpoint := screenA148300Rows12608_12640++screenA148300Rows12640_12672
theorem screenA148300Block12608_12672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12608 screenA148300Boundary12672 screenA148300Rows12608_12672 :=
  screenA148300Block12608_12640.append screenA148300Block12640_12672

def screenA148300Rows12544_12672 : List CellEndpoint := screenA148300Rows12544_12608++screenA148300Rows12608_12672
theorem screenA148300Block12544_12672 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12544 screenA148300Boundary12672 screenA148300Rows12544_12672 :=
  screenA148300Block12544_12608.append screenA148300Block12608_12672

def screenA148300Rows12672_12736 : List CellEndpoint := screenA148300Rows12672_12704++screenA148300Rows12704_12736
theorem screenA148300Block12672_12736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12672 screenA148300Boundary12736 screenA148300Rows12672_12736 :=
  screenA148300Block12672_12704.append screenA148300Block12704_12736

def screenA148300Rows12736_12800 : List CellEndpoint := screenA148300Rows12736_12768++screenA148300Rows12768_12800
theorem screenA148300Block12736_12800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12736 screenA148300Boundary12800 screenA148300Rows12736_12800 :=
  screenA148300Block12736_12768.append screenA148300Block12768_12800

def screenA148300Rows12672_12800 : List CellEndpoint := screenA148300Rows12672_12736++screenA148300Rows12736_12800
theorem screenA148300Block12672_12800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12672 screenA148300Boundary12800 screenA148300Rows12672_12800 :=
  screenA148300Block12672_12736.append screenA148300Block12736_12800

def screenA148300Rows12544_12800 : List CellEndpoint := screenA148300Rows12544_12672++screenA148300Rows12672_12800
theorem screenA148300Block12544_12800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12544 screenA148300Boundary12800 screenA148300Rows12544_12800 :=
  screenA148300Block12544_12672.append screenA148300Block12672_12800

def screenA148300Rows12288_12800 : List CellEndpoint := screenA148300Rows12288_12544++screenA148300Rows12544_12800
theorem screenA148300Block12288_12800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary12800 screenA148300Rows12288_12800 :=
  screenA148300Block12288_12544.append screenA148300Block12544_12800

end V8.RealModel.ScreenGrid
