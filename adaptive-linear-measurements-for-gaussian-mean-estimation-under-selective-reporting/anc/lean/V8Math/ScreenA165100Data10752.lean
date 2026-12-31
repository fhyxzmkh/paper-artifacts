import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows10752_10784 : List CellEndpoint := [
  ⟨3369388,3664650⟩,
  ⟨3369335,3664602⟩,
  ⟨3369283,3664554⟩,
  ⟨3369230,3664507⟩,
  ⟨3369178,3664459⟩,
  ⟨3369125,3664412⟩,
  ⟨3369072,3664364⟩,
  ⟨3369020,3664316⟩,
  ⟨3368967,3664269⟩,
  ⟨3368915,3664221⟩,
  ⟨3368862,3664174⟩,
  ⟨3368810,3664126⟩,
  ⟨3368757,3664079⟩,
  ⟨3368704,3664031⟩,
  ⟨3368652,3663983⟩,
  ⟨3368599,3663936⟩,
  ⟨3368547,3663888⟩,
  ⟨3368494,3663841⟩,
  ⟨3368442,3663793⟩,
  ⟨3368389,3663746⟩,
  ⟨3368337,3663698⟩,
  ⟨3368284,3663651⟩,
  ⟨3368232,3663603⟩,
  ⟨3368179,3663556⟩,
  ⟨3368127,3663508⟩,
  ⟨3368074,3663461⟩,
  ⟨3368021,3663413⟩,
  ⟨3367969,3663366⟩,
  ⟨3367916,3663318⟩,
  ⟨3367864,3663271⟩,
  ⟨3367811,3663223⟩,
  ⟨3367759,3663176⟩
]

theorem screenA165100Block10752_10784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10752 screenA165100Boundary10784 screenA165100Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10752 screenA165100Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10784_10816 : List CellEndpoint := [
  ⟨3367706,3663128⟩,
  ⟨3367654,3663081⟩,
  ⟨3367601,3663033⟩,
  ⟨3367549,3662986⟩,
  ⟨3367497,3662938⟩,
  ⟨3367444,3662891⟩,
  ⟨3367392,3662843⟩,
  ⟨3367339,3662796⟩,
  ⟨3367287,3662748⟩,
  ⟨3367234,3662701⟩,
  ⟨3367182,3662653⟩,
  ⟨3367129,3662606⟩,
  ⟨3367077,3662558⟩,
  ⟨3367024,3662511⟩,
  ⟨3366972,3662464⟩,
  ⟨3366920,3662416⟩,
  ⟨3366867,3662369⟩,
  ⟨3366815,3662321⟩,
  ⟨3366762,3662274⟩,
  ⟨3366710,3662227⟩,
  ⟨3366657,3662179⟩,
  ⟨3366605,3662132⟩,
  ⟨3366553,3662084⟩,
  ⟨3366500,3662037⟩,
  ⟨3366448,3661989⟩,
  ⟨3366395,3661942⟩,
  ⟨3366343,3661895⟩,
  ⟨3366291,3661847⟩,
  ⟨3366238,3661800⟩,
  ⟨3366186,3661753⟩,
  ⟨3366134,3661705⟩,
  ⟨3366081,3661658⟩
]

theorem screenA165100Block10784_10816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10784 screenA165100Boundary10816 screenA165100Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10784 screenA165100Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10816_10848 : List CellEndpoint := [
  ⟨3366029,3661610⟩,
  ⟨3365976,3661563⟩,
  ⟨3365924,3661516⟩,
  ⟨3365872,3661468⟩,
  ⟨3365819,3661421⟩,
  ⟨3365767,3661374⟩,
  ⟨3365715,3661326⟩,
  ⟨3365662,3661279⟩,
  ⟨3365610,3661232⟩,
  ⟨3365558,3661184⟩,
  ⟨3365505,3661137⟩,
  ⟨3365453,3661090⟩,
  ⟨3365401,3661042⟩,
  ⟨3365348,3660995⟩,
  ⟨3365296,3660948⟩,
  ⟨3365244,3660900⟩,
  ⟨3365191,3660853⟩,
  ⟨3365139,3660806⟩,
  ⟨3365087,3660759⟩,
  ⟨3365034,3660711⟩,
  ⟨3364982,3660664⟩,
  ⟨3364930,3660617⟩,
  ⟨3364878,3660569⟩,
  ⟨3364825,3660522⟩,
  ⟨3364773,3660475⟩,
  ⟨3364721,3660428⟩,
  ⟨3364668,3660380⟩,
  ⟨3364616,3660333⟩,
  ⟨3364564,3660286⟩,
  ⟨3364512,3660239⟩,
  ⟨3364459,3660191⟩,
  ⟨3364407,3660144⟩
]

theorem screenA165100Block10816_10848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10816 screenA165100Boundary10848 screenA165100Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10816 screenA165100Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10848_10880 : List CellEndpoint := [
  ⟨3364355,3660097⟩,
  ⟨3364303,3660050⟩,
  ⟨3364250,3660002⟩,
  ⟨3364198,3659955⟩,
  ⟨3364146,3659908⟩,
  ⟨3364094,3659861⟩,
  ⟨3364041,3659813⟩,
  ⟨3363989,3659766⟩,
  ⟨3363937,3659719⟩,
  ⟨3363885,3659672⟩,
  ⟨3363832,3659625⟩,
  ⟨3363780,3659577⟩,
  ⟨3363728,3659530⟩,
  ⟨3363676,3659483⟩,
  ⟨3363624,3659436⟩,
  ⟨3363571,3659389⟩,
  ⟨3363519,3659341⟩,
  ⟨3363467,3659294⟩,
  ⟨3363415,3659247⟩,
  ⟨3363363,3659200⟩,
  ⟨3363310,3659153⟩,
  ⟨3363258,3659106⟩,
  ⟨3363206,3659058⟩,
  ⟨3363154,3659011⟩,
  ⟨3363102,3658964⟩,
  ⟨3363050,3658917⟩,
  ⟨3362998,3658870⟩,
  ⟨3362945,3658823⟩,
  ⟨3362893,3658776⟩,
  ⟨3362841,3658728⟩,
  ⟨3362789,3658681⟩,
  ⟨3362737,3658634⟩
]

theorem screenA165100Block10848_10880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10848 screenA165100Boundary10880 screenA165100Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10848 screenA165100Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10880_10912 : List CellEndpoint := [
  ⟨3362685,3658587⟩,
  ⟨3362633,3658540⟩,
  ⟨3362580,3658493⟩,
  ⟨3362528,3658446⟩,
  ⟨3362476,3658399⟩,
  ⟨3362424,3658351⟩,
  ⟨3362372,3658304⟩,
  ⟨3362320,3658257⟩,
  ⟨3362268,3658210⟩,
  ⟨3362216,3658163⟩,
  ⟨3362164,3658116⟩,
  ⟨3362112,3658069⟩,
  ⟨3362059,3658022⟩,
  ⟨3362007,3657975⟩,
  ⟨3361955,3657928⟩,
  ⟨3361903,3657881⟩,
  ⟨3361851,3657834⟩,
  ⟨3361799,3657787⟩,
  ⟨3361747,3657739⟩,
  ⟨3361695,3657692⟩,
  ⟨3361643,3657645⟩,
  ⟨3361591,3657598⟩,
  ⟨3361539,3657551⟩,
  ⟨3361487,3657504⟩,
  ⟨3361435,3657457⟩,
  ⟨3361383,3657410⟩,
  ⟨3361331,3657363⟩,
  ⟨3361279,3657316⟩,
  ⟨3361227,3657269⟩,
  ⟨3361175,3657222⟩,
  ⟨3361123,3657175⟩,
  ⟨3361071,3657128⟩
]

theorem screenA165100Block10880_10912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10880 screenA165100Boundary10912 screenA165100Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10880 screenA165100Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10912_10944 : List CellEndpoint := [
  ⟨3361019,3657081⟩,
  ⟨3360967,3657034⟩,
  ⟨3360915,3656987⟩,
  ⟨3360863,3656940⟩,
  ⟨3360811,3656893⟩,
  ⟨3360759,3656846⟩,
  ⟨3360707,3656799⟩,
  ⟨3360655,3656752⟩,
  ⟨3360603,3656705⟩,
  ⟨3360551,3656658⟩,
  ⟨3360499,3656611⟩,
  ⟨3360447,3656564⟩,
  ⟨3360395,3656517⟩,
  ⟨3360343,3656470⟩,
  ⟨3360291,3656424⟩,
  ⟨3360239,3656377⟩,
  ⟨3360187,3656330⟩,
  ⟨3360135,3656283⟩,
  ⟨3360083,3656236⟩,
  ⟨3360031,3656189⟩,
  ⟨3359979,3656142⟩,
  ⟨3359927,3656095⟩,
  ⟨3359875,3656048⟩,
  ⟨3359823,3656001⟩,
  ⟨3359771,3655954⟩,
  ⟨3359719,3655907⟩,
  ⟨3359668,3655860⟩,
  ⟨3359616,3655814⟩,
  ⟨3359564,3655767⟩,
  ⟨3359512,3655720⟩,
  ⟨3359460,3655673⟩,
  ⟨3359408,3655626⟩
]

theorem screenA165100Block10912_10944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10912 screenA165100Boundary10944 screenA165100Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10912 screenA165100Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10944_10976 : List CellEndpoint := [
  ⟨3359356,3655579⟩,
  ⟨3359304,3655532⟩,
  ⟨3359252,3655485⟩,
  ⟨3359200,3655439⟩,
  ⟨3359149,3655392⟩,
  ⟨3359097,3655345⟩,
  ⟨3359045,3655298⟩,
  ⟨3358993,3655251⟩,
  ⟨3358941,3655204⟩,
  ⟨3358889,3655157⟩,
  ⟨3358837,3655111⟩,
  ⟨3358785,3655064⟩,
  ⟨3358734,3655017⟩,
  ⟨3358682,3654970⟩,
  ⟨3358630,3654923⟩,
  ⟨3358578,3654876⟩,
  ⟨3358526,3654830⟩,
  ⟨3358474,3654783⟩,
  ⟨3358423,3654736⟩,
  ⟨3358371,3654689⟩,
  ⟨3358319,3654642⟩,
  ⟨3358267,3654596⟩,
  ⟨3358215,3654549⟩,
  ⟨3358163,3654502⟩,
  ⟨3358112,3654455⟩,
  ⟨3358060,3654408⟩,
  ⟨3358008,3654362⟩,
  ⟨3357956,3654315⟩,
  ⟨3357904,3654268⟩,
  ⟨3357853,3654221⟩,
  ⟨3357801,3654174⟩,
  ⟨3357749,3654128⟩
]

theorem screenA165100Block10944_10976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10944 screenA165100Boundary10976 screenA165100Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10944 screenA165100Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10976_11008 : List CellEndpoint := [
  ⟨3357697,3654081⟩,
  ⟨3357645,3654034⟩,
  ⟨3357594,3653987⟩,
  ⟨3357542,3653941⟩,
  ⟨3357490,3653894⟩,
  ⟨3357438,3653847⟩,
  ⟨3357387,3653800⟩,
  ⟨3357335,3653754⟩,
  ⟨3357283,3653707⟩,
  ⟨3357231,3653660⟩,
  ⟨3357180,3653614⟩,
  ⟨3357128,3653567⟩,
  ⟨3357076,3653520⟩,
  ⟨3357024,3653473⟩,
  ⟨3356973,3653427⟩,
  ⟨3356921,3653380⟩,
  ⟨3356869,3653333⟩,
  ⟨3356818,3653287⟩,
  ⟨3356766,3653240⟩,
  ⟨3356714,3653193⟩,
  ⟨3356662,3653147⟩,
  ⟨3356611,3653100⟩,
  ⟨3356559,3653053⟩,
  ⟨3356507,3653006⟩,
  ⟨3356456,3652960⟩,
  ⟨3356404,3652913⟩,
  ⟨3356352,3652866⟩,
  ⟨3356301,3652820⟩,
  ⟨3356249,3652773⟩,
  ⟨3356197,3652727⟩,
  ⟨3356146,3652680⟩,
  ⟨3356094,3652633⟩
]

theorem screenA165100Block10976_11008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10976 screenA165100Boundary11008 screenA165100Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10976 screenA165100Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11008_11040 : List CellEndpoint := [
  ⟨3356042,3652587⟩,
  ⟨3355991,3652540⟩,
  ⟨3355939,3652493⟩,
  ⟨3355887,3652447⟩,
  ⟨3355836,3652400⟩,
  ⟨3355784,3652353⟩,
  ⟨3355732,3652307⟩,
  ⟨3355681,3652260⟩,
  ⟨3355629,3652214⟩,
  ⟨3355577,3652167⟩,
  ⟨3355526,3652120⟩,
  ⟨3355474,3652074⟩,
  ⟨3355423,3652027⟩,
  ⟨3355371,3651981⟩,
  ⟨3355319,3651934⟩,
  ⟨3355268,3651887⟩,
  ⟨3355216,3651841⟩,
  ⟨3355165,3651794⟩,
  ⟨3355113,3651748⟩,
  ⟨3355061,3651701⟩,
  ⟨3355010,3651655⟩,
  ⟨3354958,3651608⟩,
  ⟨3354907,3651561⟩,
  ⟨3354855,3651515⟩,
  ⟨3354804,3651468⟩,
  ⟨3354752,3651422⟩,
  ⟨3354700,3651375⟩,
  ⟨3354649,3651329⟩,
  ⟨3354597,3651282⟩,
  ⟨3354546,3651236⟩,
  ⟨3354494,3651189⟩,
  ⟨3354443,3651143⟩
]

theorem screenA165100Block11008_11040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11008 screenA165100Boundary11040 screenA165100Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11008 screenA165100Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11040_11072 : List CellEndpoint := [
  ⟨3354391,3651096⟩,
  ⟨3354340,3651050⟩,
  ⟨3354288,3651003⟩,
  ⟨3354237,3650956⟩,
  ⟨3354185,3650910⟩,
  ⟨3354133,3650863⟩,
  ⟨3354082,3650817⟩,
  ⟨3354030,3650770⟩,
  ⟨3353979,3650724⟩,
  ⟨3353927,3650677⟩,
  ⟨3353876,3650631⟩,
  ⟨3353824,3650585⟩,
  ⟨3353773,3650538⟩,
  ⟨3353721,3650492⟩,
  ⟨3353670,3650445⟩,
  ⟨3353618,3650399⟩,
  ⟨3353567,3650352⟩,
  ⟨3353515,3650306⟩,
  ⟨3353464,3650259⟩,
  ⟨3353413,3650213⟩,
  ⟨3353361,3650166⟩,
  ⟨3353310,3650120⟩,
  ⟨3353258,3650073⟩,
  ⟨3353207,3650027⟩,
  ⟨3353155,3649981⟩,
  ⟨3353104,3649934⟩,
  ⟨3353052,3649888⟩,
  ⟨3353001,3649841⟩,
  ⟨3352949,3649795⟩,
  ⟨3352898,3649748⟩,
  ⟨3352846,3649702⟩,
  ⟨3352795,3649656⟩
]

theorem screenA165100Block11040_11072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11040 screenA165100Boundary11072 screenA165100Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11040 screenA165100Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11072_11104 : List CellEndpoint := [
  ⟨3352744,3649609⟩,
  ⟨3352692,3649563⟩,
  ⟨3352641,3649516⟩,
  ⟨3352589,3649470⟩,
  ⟨3352538,3649424⟩,
  ⟨3352486,3649377⟩,
  ⟨3352435,3649331⟩,
  ⟨3352384,3649284⟩,
  ⟨3352332,3649238⟩,
  ⟨3352281,3649192⟩,
  ⟨3352229,3649145⟩,
  ⟨3352178,3649099⟩,
  ⟨3352127,3649053⟩,
  ⟨3352075,3649006⟩,
  ⟨3352024,3648960⟩,
  ⟨3351973,3648914⟩,
  ⟨3351921,3648867⟩,
  ⟨3351870,3648821⟩,
  ⟨3351818,3648775⟩,
  ⟨3351767,3648728⟩,
  ⟨3351716,3648682⟩,
  ⟨3351664,3648636⟩,
  ⟨3351613,3648589⟩,
  ⟨3351562,3648543⟩,
  ⟨3351510,3648497⟩,
  ⟨3351459,3648450⟩,
  ⟨3351408,3648404⟩,
  ⟨3351356,3648358⟩,
  ⟨3351305,3648311⟩,
  ⟨3351254,3648265⟩,
  ⟨3351202,3648219⟩,
  ⟨3351151,3648172⟩
]

theorem screenA165100Block11072_11104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11072 screenA165100Boundary11104 screenA165100Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11072 screenA165100Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11104_11136 : List CellEndpoint := [
  ⟨3351100,3648126⟩,
  ⟨3351048,3648080⟩,
  ⟨3350997,3648034⟩,
  ⟨3350946,3647987⟩,
  ⟨3350894,3647941⟩,
  ⟨3350843,3647895⟩,
  ⟨3350792,3647849⟩,
  ⟨3350741,3647802⟩,
  ⟨3350689,3647756⟩,
  ⟨3350638,3647710⟩,
  ⟨3350587,3647664⟩,
  ⟨3350535,3647617⟩,
  ⟨3350484,3647571⟩,
  ⟨3350433,3647525⟩,
  ⟨3350382,3647479⟩,
  ⟨3350330,3647432⟩,
  ⟨3350279,3647386⟩,
  ⟨3350228,3647340⟩,
  ⟨3350177,3647294⟩,
  ⟨3350125,3647247⟩,
  ⟨3350074,3647201⟩,
  ⟨3350023,3647155⟩,
  ⟨3349972,3647109⟩,
  ⟨3349920,3647063⟩,
  ⟨3349869,3647016⟩,
  ⟨3349818,3646970⟩,
  ⟨3349767,3646924⟩,
  ⟨3349715,3646878⟩,
  ⟨3349664,3646832⟩,
  ⟨3349613,3646785⟩,
  ⟨3349562,3646739⟩,
  ⟨3349511,3646693⟩
]

theorem screenA165100Block11104_11136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11104 screenA165100Boundary11136 screenA165100Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11104 screenA165100Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11136_11168 : List CellEndpoint := [
  ⟨3349459,3646647⟩,
  ⟨3349408,3646601⟩,
  ⟨3349357,3646555⟩,
  ⟨3349306,3646508⟩,
  ⟨3349255,3646462⟩,
  ⟨3349203,3646416⟩,
  ⟨3349152,3646370⟩,
  ⟨3349101,3646324⟩,
  ⟨3349050,3646278⟩,
  ⟨3348999,3646232⟩,
  ⟨3348948,3646185⟩,
  ⟨3348896,3646139⟩,
  ⟨3348845,3646093⟩,
  ⟨3348794,3646047⟩,
  ⟨3348743,3646001⟩,
  ⟨3348692,3645955⟩,
  ⟨3348641,3645909⟩,
  ⟨3348590,3645863⟩,
  ⟨3348538,3645816⟩,
  ⟨3348487,3645770⟩,
  ⟨3348436,3645724⟩,
  ⟨3348385,3645678⟩,
  ⟨3348334,3645632⟩,
  ⟨3348283,3645586⟩,
  ⟨3348232,3645540⟩,
  ⟨3348181,3645494⟩,
  ⟨3348129,3645448⟩,
  ⟨3348078,3645402⟩,
  ⟨3348027,3645356⟩,
  ⟨3347976,3645310⟩,
  ⟨3347925,3645263⟩,
  ⟨3347874,3645217⟩
]

theorem screenA165100Block11136_11168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11136 screenA165100Boundary11168 screenA165100Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11136 screenA165100Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11168_11200 : List CellEndpoint := [
  ⟨3347823,3645171⟩,
  ⟨3347772,3645125⟩,
  ⟨3347721,3645079⟩,
  ⟨3347670,3645033⟩,
  ⟨3347619,3644987⟩,
  ⟨3347568,3644941⟩,
  ⟨3347516,3644895⟩,
  ⟨3347465,3644849⟩,
  ⟨3347414,3644803⟩,
  ⟨3347363,3644757⟩,
  ⟨3347312,3644711⟩,
  ⟨3347261,3644665⟩,
  ⟨3347210,3644619⟩,
  ⟨3347159,3644573⟩,
  ⟨3347108,3644527⟩,
  ⟨3347057,3644481⟩,
  ⟨3347006,3644435⟩,
  ⟨3346955,3644389⟩,
  ⟨3346904,3644343⟩,
  ⟨3346853,3644297⟩,
  ⟨3346802,3644251⟩,
  ⟨3346751,3644205⟩,
  ⟨3346700,3644159⟩,
  ⟨3346649,3644113⟩,
  ⟨3346598,3644067⟩,
  ⟨3346547,3644021⟩,
  ⟨3346496,3643975⟩,
  ⟨3346445,3643929⟩,
  ⟨3346394,3643883⟩,
  ⟨3346343,3643837⟩,
  ⟨3346292,3643791⟩,
  ⟨3346241,3643745⟩
]

theorem screenA165100Block11168_11200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11168 screenA165100Boundary11200 screenA165100Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11168 screenA165100Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11200_11232 : List CellEndpoint := [
  ⟨3346190,3643699⟩,
  ⟨3346139,3643653⟩,
  ⟨3346088,3643608⟩,
  ⟨3346037,3643562⟩,
  ⟨3345986,3643516⟩,
  ⟨3345935,3643470⟩,
  ⟨3345884,3643424⟩,
  ⟨3345833,3643378⟩,
  ⟨3345782,3643332⟩,
  ⟨3345731,3643286⟩,
  ⟨3345680,3643240⟩,
  ⟨3345629,3643194⟩,
  ⟨3345578,3643148⟩,
  ⟨3345528,3643103⟩,
  ⟨3345477,3643057⟩,
  ⟨3345426,3643011⟩,
  ⟨3345375,3642965⟩,
  ⟨3345324,3642919⟩,
  ⟨3345273,3642873⟩,
  ⟨3345222,3642827⟩,
  ⟨3345171,3642781⟩,
  ⟨3345120,3642736⟩,
  ⟨3345069,3642690⟩,
  ⟨3345018,3642644⟩,
  ⟨3344967,3642598⟩,
  ⟨3344917,3642552⟩,
  ⟨3344866,3642506⟩,
  ⟨3344815,3642460⟩,
  ⟨3344764,3642415⟩,
  ⟨3344713,3642369⟩,
  ⟨3344662,3642323⟩,
  ⟨3344611,3642277⟩
]

theorem screenA165100Block11200_11232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11200 screenA165100Boundary11232 screenA165100Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11200 screenA165100Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11232_11264 : List CellEndpoint := [
  ⟨3344560,3642231⟩,
  ⟨3344510,3642185⟩,
  ⟨3344459,3642140⟩,
  ⟨3344408,3642094⟩,
  ⟨3344357,3642048⟩,
  ⟨3344306,3642002⟩,
  ⟨3344255,3641956⟩,
  ⟨3344204,3641911⟩,
  ⟨3344154,3641865⟩,
  ⟨3344103,3641819⟩,
  ⟨3344052,3641773⟩,
  ⟨3344001,3641727⟩,
  ⟨3343950,3641682⟩,
  ⟨3343900,3641636⟩,
  ⟨3343849,3641590⟩,
  ⟨3343798,3641544⟩,
  ⟨3343747,3641498⟩,
  ⟨3343696,3641453⟩,
  ⟨3343646,3641407⟩,
  ⟨3343595,3641361⟩,
  ⟨3343544,3641315⟩,
  ⟨3343493,3641270⟩,
  ⟨3343442,3641224⟩,
  ⟨3343392,3641178⟩,
  ⟨3343341,3641132⟩,
  ⟨3343290,3641087⟩,
  ⟨3343239,3641041⟩,
  ⟨3343188,3640995⟩,
  ⟨3343138,3640950⟩,
  ⟨3343087,3640904⟩,
  ⟨3343036,3640858⟩,
  ⟨3342985,3640812⟩
]

theorem screenA165100Block11232_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11232 screenA165100Boundary11264 screenA165100Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11232 screenA165100Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10752_10816 : List CellEndpoint := screenA165100Rows10752_10784++screenA165100Rows10784_10816
theorem screenA165100Block10752_10816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10752 screenA165100Boundary10816 screenA165100Rows10752_10816 :=
  screenA165100Block10752_10784.append screenA165100Block10784_10816

def screenA165100Rows10816_10880 : List CellEndpoint := screenA165100Rows10816_10848++screenA165100Rows10848_10880
theorem screenA165100Block10816_10880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10816 screenA165100Boundary10880 screenA165100Rows10816_10880 :=
  screenA165100Block10816_10848.append screenA165100Block10848_10880

def screenA165100Rows10752_10880 : List CellEndpoint := screenA165100Rows10752_10816++screenA165100Rows10816_10880
theorem screenA165100Block10752_10880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10752 screenA165100Boundary10880 screenA165100Rows10752_10880 :=
  screenA165100Block10752_10816.append screenA165100Block10816_10880

def screenA165100Rows10880_10944 : List CellEndpoint := screenA165100Rows10880_10912++screenA165100Rows10912_10944
theorem screenA165100Block10880_10944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10880 screenA165100Boundary10944 screenA165100Rows10880_10944 :=
  screenA165100Block10880_10912.append screenA165100Block10912_10944

def screenA165100Rows10944_11008 : List CellEndpoint := screenA165100Rows10944_10976++screenA165100Rows10976_11008
theorem screenA165100Block10944_11008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10944 screenA165100Boundary11008 screenA165100Rows10944_11008 :=
  screenA165100Block10944_10976.append screenA165100Block10976_11008

def screenA165100Rows10880_11008 : List CellEndpoint := screenA165100Rows10880_10944++screenA165100Rows10944_11008
theorem screenA165100Block10880_11008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10880 screenA165100Boundary11008 screenA165100Rows10880_11008 :=
  screenA165100Block10880_10944.append screenA165100Block10944_11008

def screenA165100Rows10752_11008 : List CellEndpoint := screenA165100Rows10752_10880++screenA165100Rows10880_11008
theorem screenA165100Block10752_11008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10752 screenA165100Boundary11008 screenA165100Rows10752_11008 :=
  screenA165100Block10752_10880.append screenA165100Block10880_11008

def screenA165100Rows11008_11072 : List CellEndpoint := screenA165100Rows11008_11040++screenA165100Rows11040_11072
theorem screenA165100Block11008_11072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11008 screenA165100Boundary11072 screenA165100Rows11008_11072 :=
  screenA165100Block11008_11040.append screenA165100Block11040_11072

def screenA165100Rows11072_11136 : List CellEndpoint := screenA165100Rows11072_11104++screenA165100Rows11104_11136
theorem screenA165100Block11072_11136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11072 screenA165100Boundary11136 screenA165100Rows11072_11136 :=
  screenA165100Block11072_11104.append screenA165100Block11104_11136

def screenA165100Rows11008_11136 : List CellEndpoint := screenA165100Rows11008_11072++screenA165100Rows11072_11136
theorem screenA165100Block11008_11136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11008 screenA165100Boundary11136 screenA165100Rows11008_11136 :=
  screenA165100Block11008_11072.append screenA165100Block11072_11136

def screenA165100Rows11136_11200 : List CellEndpoint := screenA165100Rows11136_11168++screenA165100Rows11168_11200
theorem screenA165100Block11136_11200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11136 screenA165100Boundary11200 screenA165100Rows11136_11200 :=
  screenA165100Block11136_11168.append screenA165100Block11168_11200

def screenA165100Rows11200_11264 : List CellEndpoint := screenA165100Rows11200_11232++screenA165100Rows11232_11264
theorem screenA165100Block11200_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11200 screenA165100Boundary11264 screenA165100Rows11200_11264 :=
  screenA165100Block11200_11232.append screenA165100Block11232_11264

def screenA165100Rows11136_11264 : List CellEndpoint := screenA165100Rows11136_11200++screenA165100Rows11200_11264
theorem screenA165100Block11136_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11136 screenA165100Boundary11264 screenA165100Rows11136_11264 :=
  screenA165100Block11136_11200.append screenA165100Block11200_11264

def screenA165100Rows11008_11264 : List CellEndpoint := screenA165100Rows11008_11136++screenA165100Rows11136_11264
theorem screenA165100Block11008_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11008 screenA165100Boundary11264 screenA165100Rows11008_11264 :=
  screenA165100Block11008_11136.append screenA165100Block11136_11264

def screenA165100Rows10752_11264 : List CellEndpoint := screenA165100Rows10752_11008++screenA165100Rows11008_11264
theorem screenA165100Block10752_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10752 screenA165100Boundary11264 screenA165100Rows10752_11264 :=
  screenA165100Block10752_11008.append screenA165100Block11008_11264

end V8.RealModel.ScreenGrid
