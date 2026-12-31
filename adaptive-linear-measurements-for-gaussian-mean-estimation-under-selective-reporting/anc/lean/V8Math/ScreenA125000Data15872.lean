import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows15872_15904 : List CellEndpoint := [
  ⟨3048959,3380531⟩,
  ⟨3048919,3380496⟩,
  ⟨3048878,3380462⟩,
  ⟨3048838,3380427⟩,
  ⟨3048797,3380392⟩,
  ⟨3048756,3380358⟩,
  ⟨3048716,3380323⟩,
  ⟨3048675,3380289⟩,
  ⟨3048634,3380254⟩,
  ⟨3048594,3380219⟩,
  ⟨3048553,3380185⟩,
  ⟨3048513,3380150⟩,
  ⟨3048472,3380116⟩,
  ⟨3048431,3380081⟩,
  ⟨3048391,3380046⟩,
  ⟨3048350,3380012⟩,
  ⟨3048310,3379977⟩,
  ⟨3048269,3379943⟩,
  ⟨3048228,3379908⟩,
  ⟨3048188,3379873⟩,
  ⟨3048147,3379839⟩,
  ⟨3048107,3379804⟩,
  ⟨3048066,3379770⟩,
  ⟨3048025,3379735⟩,
  ⟨3047985,3379700⟩,
  ⟨3047944,3379666⟩,
  ⟨3047904,3379631⟩,
  ⟨3047863,3379597⟩,
  ⟨3047823,3379562⟩,
  ⟨3047782,3379527⟩,
  ⟨3047741,3379493⟩,
  ⟨3047701,3379458⟩
]

theorem screenA125000Block15872_15904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15872 screenA125000Boundary15904 screenA125000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15872 screenA125000Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15904_15936 : List CellEndpoint := [
  ⟨3047660,3379424⟩,
  ⟨3047620,3379389⟩,
  ⟨3047579,3379355⟩,
  ⟨3047538,3379320⟩,
  ⟨3047498,3379286⟩,
  ⟨3047457,3379251⟩,
  ⟨3047417,3379216⟩,
  ⟨3047376,3379182⟩,
  ⟨3047336,3379147⟩,
  ⟨3047295,3379113⟩,
  ⟨3047255,3379078⟩,
  ⟨3047214,3379044⟩,
  ⟨3047173,3379009⟩,
  ⟨3047133,3378975⟩,
  ⟨3047092,3378940⟩,
  ⟨3047052,3378905⟩,
  ⟨3047011,3378871⟩,
  ⟨3046971,3378836⟩,
  ⟨3046930,3378802⟩,
  ⟨3046890,3378767⟩,
  ⟨3046849,3378733⟩,
  ⟨3046809,3378698⟩,
  ⟨3046768,3378664⟩,
  ⟨3046728,3378629⟩,
  ⟨3046687,3378595⟩,
  ⟨3046646,3378560⟩,
  ⟨3046606,3378526⟩,
  ⟨3046565,3378491⟩,
  ⟨3046525,3378457⟩,
  ⟨3046484,3378422⟩,
  ⟨3046444,3378388⟩,
  ⟨3046403,3378353⟩
]

theorem screenA125000Block15904_15936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15904 screenA125000Boundary15936 screenA125000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15904 screenA125000Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15936_15968 : List CellEndpoint := [
  ⟨3046363,3378319⟩,
  ⟨3046322,3378284⟩,
  ⟨3046282,3378250⟩,
  ⟨3046241,3378215⟩,
  ⟨3046201,3378181⟩,
  ⟨3046160,3378146⟩,
  ⟨3046120,3378112⟩,
  ⟨3046079,3378077⟩,
  ⟨3046039,3378043⟩,
  ⟨3045998,3378008⟩,
  ⟨3045958,3377974⟩,
  ⟨3045917,3377939⟩,
  ⟨3045877,3377905⟩,
  ⟨3045836,3377870⟩,
  ⟨3045796,3377836⟩,
  ⟨3045755,3377801⟩,
  ⟨3045715,3377767⟩,
  ⟨3045674,3377732⟩,
  ⟨3045634,3377698⟩,
  ⟨3045593,3377663⟩,
  ⟨3045553,3377629⟩,
  ⟨3045512,3377594⟩,
  ⟨3045472,3377560⟩,
  ⟨3045431,3377525⟩,
  ⟨3045391,3377491⟩,
  ⟨3045350,3377456⟩,
  ⟨3045310,3377422⟩,
  ⟨3045269,3377387⟩,
  ⟨3045229,3377353⟩,
  ⟨3045189,3377319⟩,
  ⟨3045148,3377284⟩,
  ⟨3045108,3377250⟩
]

theorem screenA125000Block15936_15968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15936 screenA125000Boundary15968 screenA125000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15936 screenA125000Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15968_16000 : List CellEndpoint := [
  ⟨3045067,3377215⟩,
  ⟨3045027,3377181⟩,
  ⟨3044986,3377146⟩,
  ⟨3044946,3377112⟩,
  ⟨3044905,3377077⟩,
  ⟨3044865,3377043⟩,
  ⟨3044824,3377009⟩,
  ⟨3044784,3376974⟩,
  ⟨3044744,3376940⟩,
  ⟨3044703,3376905⟩,
  ⟨3044663,3376871⟩,
  ⟨3044622,3376836⟩,
  ⟨3044582,3376802⟩,
  ⟨3044541,3376768⟩,
  ⟨3044501,3376733⟩,
  ⟨3044460,3376699⟩,
  ⟨3044420,3376664⟩,
  ⟨3044380,3376630⟩,
  ⟨3044339,3376595⟩,
  ⟨3044299,3376561⟩,
  ⟨3044258,3376527⟩,
  ⟨3044218,3376492⟩,
  ⟨3044178,3376458⟩,
  ⟨3044137,3376423⟩,
  ⟨3044097,3376389⟩,
  ⟨3044056,3376355⟩,
  ⟨3044016,3376320⟩,
  ⟨3043975,3376286⟩,
  ⟨3043935,3376251⟩,
  ⟨3043895,3376217⟩,
  ⟨3043854,3376183⟩,
  ⟨3043814,3376148⟩
]

theorem screenA125000Block15968_16000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15968 screenA125000Boundary16000 screenA125000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15968 screenA125000Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16000_16032 : List CellEndpoint := [
  ⟨3043773,3376114⟩,
  ⟨3043733,3376079⟩,
  ⟨3043693,3376045⟩,
  ⟨3043652,3376011⟩,
  ⟨3043612,3375976⟩,
  ⟨3043571,3375942⟩,
  ⟨3043531,3375907⟩,
  ⟨3043491,3375873⟩,
  ⟨3043450,3375839⟩,
  ⟨3043410,3375804⟩,
  ⟨3043370,3375770⟩,
  ⟨3043329,3375736⟩,
  ⟨3043289,3375701⟩,
  ⟨3043248,3375667⟩,
  ⟨3043208,3375633⟩,
  ⟨3043168,3375598⟩,
  ⟨3043127,3375564⟩,
  ⟨3043087,3375529⟩,
  ⟨3043047,3375495⟩,
  ⟨3043006,3375461⟩,
  ⟨3042966,3375426⟩,
  ⟨3042925,3375392⟩,
  ⟨3042885,3375358⟩,
  ⟨3042845,3375323⟩,
  ⟨3042804,3375289⟩,
  ⟨3042764,3375255⟩,
  ⟨3042724,3375220⟩,
  ⟨3042683,3375186⟩,
  ⟨3042643,3375152⟩,
  ⟨3042603,3375117⟩,
  ⟨3042562,3375083⟩,
  ⟨3042522,3375049⟩
]

theorem screenA125000Block16000_16032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16000 screenA125000Boundary16032 screenA125000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16000 screenA125000Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16032_16064 : List CellEndpoint := [
  ⟨3042482,3375014⟩,
  ⟨3042441,3374980⟩,
  ⟨3042401,3374946⟩,
  ⟨3042361,3374911⟩,
  ⟨3042320,3374877⟩,
  ⟨3042280,3374843⟩,
  ⟨3042240,3374808⟩,
  ⟨3042199,3374774⟩,
  ⟨3042159,3374740⟩,
  ⟨3042119,3374705⟩,
  ⟨3042078,3374671⟩,
  ⟨3042038,3374637⟩,
  ⟨3041998,3374602⟩,
  ⟨3041957,3374568⟩,
  ⟨3041917,3374534⟩,
  ⟨3041877,3374499⟩,
  ⟨3041836,3374465⟩,
  ⟨3041796,3374431⟩,
  ⟨3041756,3374397⟩,
  ⟨3041715,3374362⟩,
  ⟨3041675,3374328⟩,
  ⟨3041635,3374294⟩,
  ⟨3041594,3374259⟩,
  ⟨3041554,3374225⟩,
  ⟨3041514,3374191⟩,
  ⟨3041473,3374157⟩,
  ⟨3041433,3374122⟩,
  ⟨3041393,3374088⟩,
  ⟨3041353,3374054⟩,
  ⟨3041312,3374019⟩,
  ⟨3041272,3373985⟩,
  ⟨3041232,3373951⟩
]

theorem screenA125000Block16032_16064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16032 screenA125000Boundary16064 screenA125000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16032 screenA125000Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16064_16096 : List CellEndpoint := [
  ⟨3041191,3373917⟩,
  ⟨3041151,3373882⟩,
  ⟨3041111,3373848⟩,
  ⟨3041070,3373814⟩,
  ⟨3041030,3373779⟩,
  ⟨3040990,3373745⟩,
  ⟨3040950,3373711⟩,
  ⟨3040909,3373677⟩,
  ⟨3040869,3373642⟩,
  ⟨3040829,3373608⟩,
  ⟨3040789,3373574⟩,
  ⟨3040748,3373540⟩,
  ⟨3040708,3373505⟩,
  ⟨3040668,3373471⟩,
  ⟨3040627,3373437⟩,
  ⟨3040587,3373403⟩,
  ⟨3040547,3373368⟩,
  ⟨3040507,3373334⟩,
  ⟨3040466,3373300⟩,
  ⟨3040426,3373266⟩,
  ⟨3040386,3373231⟩,
  ⟨3040346,3373197⟩,
  ⟨3040305,3373163⟩,
  ⟨3040265,3373129⟩,
  ⟨3040225,3373095⟩,
  ⟨3040185,3373060⟩,
  ⟨3040144,3373026⟩,
  ⟨3040104,3372992⟩,
  ⟨3040064,3372958⟩,
  ⟨3040024,3372923⟩,
  ⟨3039983,3372889⟩,
  ⟨3039943,3372855⟩
]

theorem screenA125000Block16064_16096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16064 screenA125000Boundary16096 screenA125000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16064 screenA125000Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16096_16128 : List CellEndpoint := [
  ⟨3039903,3372821⟩,
  ⟨3039863,3372787⟩,
  ⟨3039822,3372752⟩,
  ⟨3039782,3372718⟩,
  ⟨3039742,3372684⟩,
  ⟨3039702,3372650⟩,
  ⟨3039661,3372616⟩,
  ⟨3039621,3372581⟩,
  ⟨3039581,3372547⟩,
  ⟨3039541,3372513⟩,
  ⟨3039501,3372479⟩,
  ⟨3039460,3372445⟩,
  ⟨3039420,3372410⟩,
  ⟨3039380,3372376⟩,
  ⟨3039340,3372342⟩,
  ⟨3039300,3372308⟩,
  ⟨3039259,3372274⟩,
  ⟨3039219,3372239⟩,
  ⟨3039179,3372205⟩,
  ⟨3039139,3372171⟩,
  ⟨3039099,3372137⟩,
  ⟨3039058,3372103⟩,
  ⟨3039018,3372068⟩,
  ⟨3038978,3372034⟩,
  ⟨3038938,3372000⟩,
  ⟨3038898,3371966⟩,
  ⟨3038857,3371932⟩,
  ⟨3038817,3371898⟩,
  ⟨3038777,3371863⟩,
  ⟨3038737,3371829⟩,
  ⟨3038697,3371795⟩,
  ⟨3038656,3371761⟩
]

theorem screenA125000Block16096_16128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16096 screenA125000Boundary16128 screenA125000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16096 screenA125000Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16128_16160 : List CellEndpoint := [
  ⟨3038616,3371727⟩,
  ⟨3038576,3371693⟩,
  ⟨3038536,3371659⟩,
  ⟨3038496,3371624⟩,
  ⟨3038456,3371590⟩,
  ⟨3038415,3371556⟩,
  ⟨3038375,3371522⟩,
  ⟨3038335,3371488⟩,
  ⟨3038295,3371454⟩,
  ⟨3038255,3371420⟩,
  ⟨3038215,3371385⟩,
  ⟨3038174,3371351⟩,
  ⟨3038134,3371317⟩,
  ⟨3038094,3371283⟩,
  ⟨3038054,3371249⟩,
  ⟨3038014,3371215⟩,
  ⟨3037974,3371181⟩,
  ⟨3037933,3371146⟩,
  ⟨3037893,3371112⟩,
  ⟨3037853,3371078⟩,
  ⟨3037813,3371044⟩,
  ⟨3037773,3371010⟩,
  ⟨3037733,3370976⟩,
  ⟨3037693,3370942⟩,
  ⟨3037652,3370908⟩,
  ⟨3037612,3370874⟩,
  ⟨3037572,3370839⟩,
  ⟨3037532,3370805⟩,
  ⟨3037492,3370771⟩,
  ⟨3037452,3370737⟩,
  ⟨3037412,3370703⟩,
  ⟨3037372,3370669⟩
]

theorem screenA125000Block16128_16160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16128 screenA125000Boundary16160 screenA125000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16128 screenA125000Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16160_16192 : List CellEndpoint := [
  ⟨3037331,3370635⟩,
  ⟨3037291,3370601⟩,
  ⟨3037251,3370567⟩,
  ⟨3037211,3370532⟩,
  ⟨3037171,3370498⟩,
  ⟨3037131,3370464⟩,
  ⟨3037091,3370430⟩,
  ⟨3037051,3370396⟩,
  ⟨3037011,3370362⟩,
  ⟨3036970,3370328⟩,
  ⟨3036930,3370294⟩,
  ⟨3036890,3370260⟩,
  ⟨3036850,3370226⟩,
  ⟨3036810,3370192⟩,
  ⟨3036770,3370158⟩,
  ⟨3036730,3370124⟩,
  ⟨3036690,3370089⟩,
  ⟨3036650,3370055⟩,
  ⟨3036610,3370021⟩,
  ⟨3036569,3369987⟩,
  ⟨3036529,3369953⟩,
  ⟨3036489,3369919⟩,
  ⟨3036449,3369885⟩,
  ⟨3036409,3369851⟩,
  ⟨3036369,3369817⟩,
  ⟨3036329,3369783⟩,
  ⟨3036289,3369749⟩,
  ⟨3036249,3369715⟩,
  ⟨3036209,3369681⟩,
  ⟨3036169,3369647⟩,
  ⟨3036129,3369613⟩,
  ⟨3036089,3369579⟩
]

theorem screenA125000Block16160_16192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16160 screenA125000Boundary16192 screenA125000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16160 screenA125000Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16192_16224 : List CellEndpoint := [
  ⟨3036048,3369545⟩,
  ⟨3036008,3369511⟩,
  ⟨3035968,3369476⟩,
  ⟨3035928,3369442⟩,
  ⟨3035888,3369408⟩,
  ⟨3035848,3369374⟩,
  ⟨3035808,3369340⟩,
  ⟨3035768,3369306⟩,
  ⟨3035728,3369272⟩,
  ⟨3035688,3369238⟩,
  ⟨3035648,3369204⟩,
  ⟨3035608,3369170⟩,
  ⟨3035568,3369136⟩,
  ⟨3035528,3369102⟩,
  ⟨3035488,3369068⟩,
  ⟨3035448,3369034⟩,
  ⟨3035408,3369000⟩,
  ⟨3035368,3368966⟩,
  ⟨3035327,3368932⟩,
  ⟨3035287,3368898⟩,
  ⟨3035247,3368864⟩,
  ⟨3035207,3368830⟩,
  ⟨3035167,3368796⟩,
  ⟨3035127,3368762⟩,
  ⟨3035087,3368728⟩,
  ⟨3035047,3368694⟩,
  ⟨3035007,3368660⟩,
  ⟨3034967,3368626⟩,
  ⟨3034927,3368592⟩,
  ⟨3034887,3368558⟩,
  ⟨3034847,3368524⟩,
  ⟨3034807,3368490⟩
]

theorem screenA125000Block16192_16224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16192 screenA125000Boundary16224 screenA125000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16192 screenA125000Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16224_16256 : List CellEndpoint := [
  ⟨3034767,3368456⟩,
  ⟨3034727,3368422⟩,
  ⟨3034687,3368388⟩,
  ⟨3034647,3368354⟩,
  ⟨3034607,3368320⟩,
  ⟨3034567,3368286⟩,
  ⟨3034527,3368252⟩,
  ⟨3034487,3368218⟩,
  ⟨3034447,3368184⟩,
  ⟨3034407,3368150⟩,
  ⟨3034367,3368116⟩,
  ⟨3034327,3368082⟩,
  ⟨3034287,3368049⟩,
  ⟨3034247,3368015⟩,
  ⟨3034207,3367981⟩,
  ⟨3034167,3367947⟩,
  ⟨3034127,3367913⟩,
  ⟨3034087,3367879⟩,
  ⟨3034047,3367845⟩,
  ⟨3034007,3367811⟩,
  ⟨3033967,3367777⟩,
  ⟨3033927,3367743⟩,
  ⟨3033887,3367709⟩,
  ⟨3033847,3367675⟩,
  ⟨3033807,3367641⟩,
  ⟨3033767,3367607⟩,
  ⟨3033727,3367573⟩,
  ⟨3033687,3367539⟩,
  ⟨3033647,3367505⟩,
  ⟨3033607,3367471⟩,
  ⟨3033567,3367438⟩,
  ⟨3033527,3367404⟩
]

theorem screenA125000Block16224_16256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16224 screenA125000Boundary16256 screenA125000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16224 screenA125000Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16256_16288 : List CellEndpoint := [
  ⟨3033487,3367370⟩,
  ⟨3033447,3367336⟩,
  ⟨3033407,3367302⟩,
  ⟨3033368,3367268⟩,
  ⟨3033328,3367234⟩,
  ⟨3033288,3367200⟩,
  ⟨3033248,3367166⟩,
  ⟨3033208,3367132⟩,
  ⟨3033168,3367098⟩,
  ⟨3033128,3367064⟩,
  ⟨3033088,3367030⟩,
  ⟨3033048,3366997⟩,
  ⟨3033008,3366963⟩,
  ⟨3032968,3366929⟩,
  ⟨3032928,3366895⟩,
  ⟨3032888,3366861⟩,
  ⟨3032848,3366827⟩,
  ⟨3032808,3366793⟩,
  ⟨3032768,3366759⟩,
  ⟨3032728,3366725⟩,
  ⟨3032689,3366692⟩,
  ⟨3032649,3366658⟩,
  ⟨3032609,3366624⟩,
  ⟨3032569,3366590⟩,
  ⟨3032529,3366556⟩,
  ⟨3032489,3366522⟩,
  ⟨3032449,3366488⟩,
  ⟨3032409,3366454⟩,
  ⟨3032369,3366420⟩,
  ⟨3032329,3366387⟩,
  ⟨3032289,3366353⟩,
  ⟨3032249,3366319⟩
]

theorem screenA125000Block16256_16288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16256 screenA125000Boundary16288 screenA125000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16256 screenA125000Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16288_16320 : List CellEndpoint := [
  ⟨3032210,3366285⟩,
  ⟨3032170,3366251⟩,
  ⟨3032130,3366217⟩,
  ⟨3032090,3366183⟩,
  ⟨3032050,3366149⟩,
  ⟨3032010,3366116⟩,
  ⟨3031970,3366082⟩,
  ⟨3031930,3366048⟩,
  ⟨3031890,3366014⟩,
  ⟨3031851,3365980⟩,
  ⟨3031811,3365946⟩,
  ⟨3031771,3365913⟩,
  ⟨3031731,3365879⟩,
  ⟨3031691,3365845⟩,
  ⟨3031651,3365811⟩,
  ⟨3031611,3365777⟩,
  ⟨3031571,3365743⟩,
  ⟨3031531,3365709⟩,
  ⟨3031492,3365676⟩,
  ⟨3031452,3365642⟩,
  ⟨3031412,3365608⟩,
  ⟨3031372,3365574⟩,
  ⟨3031332,3365540⟩,
  ⟨3031292,3365506⟩,
  ⟨3031252,3365473⟩,
  ⟨3031212,3365439⟩,
  ⟨3031173,3365405⟩,
  ⟨3031133,3365371⟩,
  ⟨3031093,3365337⟩,
  ⟨3031053,3365304⟩,
  ⟨3031013,3365270⟩,
  ⟨3030973,3365236⟩
]

theorem screenA125000Block16288_16320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16288 screenA125000Boundary16320 screenA125000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16288 screenA125000Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16320_16352 : List CellEndpoint := [
  ⟨3030933,3365202⟩,
  ⟨3030894,3365168⟩,
  ⟨3030854,3365134⟩,
  ⟨3030814,3365101⟩,
  ⟨3030774,3365067⟩,
  ⟨3030734,3365033⟩,
  ⟨3030694,3364999⟩,
  ⟨3030655,3364965⟩,
  ⟨3030615,3364932⟩,
  ⟨3030575,3364898⟩,
  ⟨3030535,3364864⟩,
  ⟨3030495,3364830⟩,
  ⟨3030455,3364796⟩,
  ⟨3030416,3364763⟩,
  ⟨3030376,3364729⟩,
  ⟨3030336,3364695⟩,
  ⟨3030296,3364661⟩,
  ⟨3030256,3364628⟩,
  ⟨3030216,3364594⟩,
  ⟨3030177,3364560⟩,
  ⟨3030137,3364526⟩,
  ⟨3030097,3364492⟩,
  ⟨3030057,3364459⟩,
  ⟨3030017,3364425⟩,
  ⟨3029978,3364391⟩,
  ⟨3029938,3364357⟩,
  ⟨3029898,3364324⟩,
  ⟨3029858,3364290⟩,
  ⟨3029818,3364256⟩,
  ⟨3029779,3364222⟩,
  ⟨3029739,3364189⟩,
  ⟨3029699,3364155⟩
]

theorem screenA125000Block16320_16352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16320 screenA125000Boundary16352 screenA125000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16320 screenA125000Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows16352_16384 : List CellEndpoint := [
  ⟨3029659,3364121⟩,
  ⟨3029619,3364087⟩,
  ⟨3029580,3364054⟩,
  ⟨3029540,3364020⟩,
  ⟨3029500,3363986⟩,
  ⟨3029460,3363952⟩,
  ⟨3029420,3363919⟩,
  ⟨3029381,3363885⟩,
  ⟨3029341,3363851⟩,
  ⟨3029301,3363817⟩,
  ⟨3029261,3363784⟩,
  ⟨3029221,3363750⟩,
  ⟨3029182,3363716⟩,
  ⟨3029142,3363682⟩,
  ⟨3029102,3363649⟩,
  ⟨3029062,3363615⟩,
  ⟨3029023,3363581⟩,
  ⟨3028983,3363547⟩,
  ⟨3028943,3363514⟩,
  ⟨3028903,3363480⟩,
  ⟨3028864,3363446⟩,
  ⟨3028824,3363413⟩,
  ⟨3028784,3363379⟩,
  ⟨3028744,3363345⟩,
  ⟨3028704,3363311⟩,
  ⟨3028665,3363278⟩,
  ⟨3028625,3363244⟩,
  ⟨3028585,3363210⟩,
  ⟨3028545,3363177⟩,
  ⟨3028506,3363143⟩,
  ⟨3028466,3363109⟩,
  ⟨3028426,3363075⟩
]

theorem screenA125000Block16352_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16352 screenA125000Boundary16384 screenA125000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 16352 screenA125000Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15872_15936 : List CellEndpoint := screenA125000Rows15872_15904++screenA125000Rows15904_15936
theorem screenA125000Block15872_15936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15872 screenA125000Boundary15936 screenA125000Rows15872_15936 :=
  screenA125000Block15872_15904.append screenA125000Block15904_15936

def screenA125000Rows15936_16000 : List CellEndpoint := screenA125000Rows15936_15968++screenA125000Rows15968_16000
theorem screenA125000Block15936_16000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15936 screenA125000Boundary16000 screenA125000Rows15936_16000 :=
  screenA125000Block15936_15968.append screenA125000Block15968_16000

def screenA125000Rows15872_16000 : List CellEndpoint := screenA125000Rows15872_15936++screenA125000Rows15936_16000
theorem screenA125000Block15872_16000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15872 screenA125000Boundary16000 screenA125000Rows15872_16000 :=
  screenA125000Block15872_15936.append screenA125000Block15936_16000

def screenA125000Rows16000_16064 : List CellEndpoint := screenA125000Rows16000_16032++screenA125000Rows16032_16064
theorem screenA125000Block16000_16064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16000 screenA125000Boundary16064 screenA125000Rows16000_16064 :=
  screenA125000Block16000_16032.append screenA125000Block16032_16064

def screenA125000Rows16064_16128 : List CellEndpoint := screenA125000Rows16064_16096++screenA125000Rows16096_16128
theorem screenA125000Block16064_16128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16064 screenA125000Boundary16128 screenA125000Rows16064_16128 :=
  screenA125000Block16064_16096.append screenA125000Block16096_16128

def screenA125000Rows16000_16128 : List CellEndpoint := screenA125000Rows16000_16064++screenA125000Rows16064_16128
theorem screenA125000Block16000_16128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16000 screenA125000Boundary16128 screenA125000Rows16000_16128 :=
  screenA125000Block16000_16064.append screenA125000Block16064_16128

def screenA125000Rows15872_16128 : List CellEndpoint := screenA125000Rows15872_16000++screenA125000Rows16000_16128
theorem screenA125000Block15872_16128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15872 screenA125000Boundary16128 screenA125000Rows15872_16128 :=
  screenA125000Block15872_16000.append screenA125000Block16000_16128

def screenA125000Rows16128_16192 : List CellEndpoint := screenA125000Rows16128_16160++screenA125000Rows16160_16192
theorem screenA125000Block16128_16192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16128 screenA125000Boundary16192 screenA125000Rows16128_16192 :=
  screenA125000Block16128_16160.append screenA125000Block16160_16192

def screenA125000Rows16192_16256 : List CellEndpoint := screenA125000Rows16192_16224++screenA125000Rows16224_16256
theorem screenA125000Block16192_16256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16192 screenA125000Boundary16256 screenA125000Rows16192_16256 :=
  screenA125000Block16192_16224.append screenA125000Block16224_16256

def screenA125000Rows16128_16256 : List CellEndpoint := screenA125000Rows16128_16192++screenA125000Rows16192_16256
theorem screenA125000Block16128_16256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16128 screenA125000Boundary16256 screenA125000Rows16128_16256 :=
  screenA125000Block16128_16192.append screenA125000Block16192_16256

def screenA125000Rows16256_16320 : List CellEndpoint := screenA125000Rows16256_16288++screenA125000Rows16288_16320
theorem screenA125000Block16256_16320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16256 screenA125000Boundary16320 screenA125000Rows16256_16320 :=
  screenA125000Block16256_16288.append screenA125000Block16288_16320

def screenA125000Rows16320_16384 : List CellEndpoint := screenA125000Rows16320_16352++screenA125000Rows16352_16384
theorem screenA125000Block16320_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16320 screenA125000Boundary16384 screenA125000Rows16320_16384 :=
  screenA125000Block16320_16352.append screenA125000Block16352_16384

def screenA125000Rows16256_16384 : List CellEndpoint := screenA125000Rows16256_16320++screenA125000Rows16320_16384
theorem screenA125000Block16256_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16256 screenA125000Boundary16384 screenA125000Rows16256_16384 :=
  screenA125000Block16256_16320.append screenA125000Block16320_16384

def screenA125000Rows16128_16384 : List CellEndpoint := screenA125000Rows16128_16256++screenA125000Rows16256_16384
theorem screenA125000Block16128_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary16128 screenA125000Boundary16384 screenA125000Rows16128_16384 :=
  screenA125000Block16128_16256.append screenA125000Block16256_16384

def screenA125000Rows15872_16384 : List CellEndpoint := screenA125000Rows15872_16128++screenA125000Rows16128_16384
theorem screenA125000Block15872_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15872 screenA125000Boundary16384 screenA125000Rows15872_16384 :=
  screenA125000Block15872_16128.append screenA125000Block16128_16384

end V8.RealModel.ScreenGrid
