import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows12288_12320 : List CellEndpoint := [
  ⟨3659913,3935524⟩,
  ⟨3659870,3935485⟩,
  ⟨3659827,3935445⟩,
  ⟨3659784,3935406⟩,
  ⟨3659742,3935367⟩,
  ⟨3659699,3935328⟩,
  ⟨3659656,3935289⟩,
  ⟨3659613,3935250⟩,
  ⟨3659570,3935211⟩,
  ⟨3659528,3935172⟩,
  ⟨3659485,3935133⟩,
  ⟨3659442,3935094⟩,
  ⟨3659399,3935055⟩,
  ⟨3659356,3935016⟩,
  ⟨3659314,3934977⟩,
  ⟨3659271,3934938⟩,
  ⟨3659228,3934899⟩,
  ⟨3659185,3934860⟩,
  ⟨3659142,3934821⟩,
  ⟨3659100,3934781⟩,
  ⟨3659057,3934742⟩,
  ⟨3659014,3934703⟩,
  ⟨3658971,3934664⟩,
  ⟨3658928,3934625⟩,
  ⟨3658886,3934586⟩,
  ⟨3658843,3934547⟩,
  ⟨3658800,3934508⟩,
  ⟨3658757,3934469⟩,
  ⟨3658714,3934430⟩,
  ⟨3658672,3934391⟩,
  ⟨3658629,3934352⟩,
  ⟨3658586,3934313⟩
]

theorem screenB599700Block12288_12320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary12320 screenB599700Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12288 screenB599700Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12320_12352 : List CellEndpoint := [
  ⟨3658543,3934274⟩,
  ⟨3658501,3934235⟩,
  ⟨3658458,3934196⟩,
  ⟨3658415,3934157⟩,
  ⟨3658372,3934118⟩,
  ⟨3658330,3934079⟩,
  ⟨3658287,3934040⟩,
  ⟨3658244,3934001⟩,
  ⟨3658201,3933962⟩,
  ⟨3658159,3933923⟩,
  ⟨3658116,3933884⟩,
  ⟨3658073,3933846⟩,
  ⟨3658031,3933807⟩,
  ⟨3657988,3933768⟩,
  ⟨3657945,3933729⟩,
  ⟨3657902,3933690⟩,
  ⟨3657860,3933651⟩,
  ⟨3657817,3933612⟩,
  ⟨3657774,3933573⟩,
  ⟨3657732,3933534⟩,
  ⟨3657689,3933495⟩,
  ⟨3657646,3933456⟩,
  ⟨3657604,3933417⟩,
  ⟨3657561,3933378⟩,
  ⟨3657518,3933339⟩,
  ⟨3657475,3933300⟩,
  ⟨3657433,3933261⟩,
  ⟨3657390,3933222⟩,
  ⟨3657347,3933184⟩,
  ⟨3657305,3933145⟩,
  ⟨3657262,3933106⟩,
  ⟨3657219,3933067⟩
]

theorem screenB599700Block12320_12352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12320 screenB599700Boundary12352 screenB599700Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12320 screenB599700Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12352_12384 : List CellEndpoint := [
  ⟨3657177,3933028⟩,
  ⟨3657134,3932989⟩,
  ⟨3657091,3932950⟩,
  ⟨3657049,3932911⟩,
  ⟨3657006,3932872⟩,
  ⟨3656963,3932833⟩,
  ⟨3656921,3932794⟩,
  ⟨3656878,3932756⟩,
  ⟨3656836,3932717⟩,
  ⟨3656793,3932678⟩,
  ⟨3656750,3932639⟩,
  ⟨3656708,3932600⟩,
  ⟨3656665,3932561⟩,
  ⟨3656622,3932522⟩,
  ⟨3656580,3932483⟩,
  ⟨3656537,3932445⟩,
  ⟨3656495,3932406⟩,
  ⟨3656452,3932367⟩,
  ⟨3656409,3932328⟩,
  ⟨3656367,3932289⟩,
  ⟨3656324,3932250⟩,
  ⟨3656281,3932211⟩,
  ⟨3656239,3932173⟩,
  ⟨3656196,3932134⟩,
  ⟨3656154,3932095⟩,
  ⟨3656111,3932056⟩,
  ⟨3656069,3932017⟩,
  ⟨3656026,3931978⟩,
  ⟨3655983,3931940⟩,
  ⟨3655941,3931901⟩,
  ⟨3655898,3931862⟩,
  ⟨3655856,3931823⟩
]

theorem screenB599700Block12352_12384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12352 screenB599700Boundary12384 screenB599700Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12352 screenB599700Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12384_12416 : List CellEndpoint := [
  ⟨3655813,3931784⟩,
  ⟨3655770,3931746⟩,
  ⟨3655728,3931707⟩,
  ⟨3655685,3931668⟩,
  ⟨3655643,3931629⟩,
  ⟨3655600,3931590⟩,
  ⟨3655558,3931551⟩,
  ⟨3655515,3931513⟩,
  ⟨3655473,3931474⟩,
  ⟨3655430,3931435⟩,
  ⟨3655387,3931396⟩,
  ⟨3655345,3931358⟩,
  ⟨3655302,3931319⟩,
  ⟨3655260,3931280⟩,
  ⟨3655217,3931241⟩,
  ⟨3655175,3931202⟩,
  ⟨3655132,3931164⟩,
  ⟨3655090,3931125⟩,
  ⟨3655047,3931086⟩,
  ⟨3655005,3931047⟩,
  ⟨3654962,3931009⟩,
  ⟨3654920,3930970⟩,
  ⟨3654877,3930931⟩,
  ⟨3654835,3930892⟩,
  ⟨3654792,3930854⟩,
  ⟨3654750,3930815⟩,
  ⟨3654707,3930776⟩,
  ⟨3654665,3930737⟩,
  ⟨3654622,3930699⟩,
  ⟨3654580,3930660⟩,
  ⟨3654537,3930621⟩,
  ⟨3654495,3930582⟩
]

theorem screenB599700Block12384_12416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12384 screenB599700Boundary12416 screenB599700Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12384 screenB599700Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12416_12448 : List CellEndpoint := [
  ⟨3654452,3930544⟩,
  ⟨3654410,3930505⟩,
  ⟨3654367,3930466⟩,
  ⟨3654325,3930427⟩,
  ⟨3654282,3930389⟩,
  ⟨3654240,3930350⟩,
  ⟨3654197,3930311⟩,
  ⟨3654155,3930273⟩,
  ⟨3654112,3930234⟩,
  ⟨3654070,3930195⟩,
  ⟨3654027,3930157⟩,
  ⟨3653985,3930118⟩,
  ⟨3653943,3930079⟩,
  ⟨3653900,3930040⟩,
  ⟨3653858,3930002⟩,
  ⟨3653815,3929963⟩,
  ⟨3653773,3929924⟩,
  ⟨3653730,3929886⟩,
  ⟨3653688,3929847⟩,
  ⟨3653645,3929808⟩,
  ⟨3653603,3929770⟩,
  ⟨3653561,3929731⟩,
  ⟨3653518,3929692⟩,
  ⟨3653476,3929654⟩,
  ⟨3653433,3929615⟩,
  ⟨3653391,3929576⟩,
  ⟨3653349,3929538⟩,
  ⟨3653306,3929499⟩,
  ⟨3653264,3929460⟩,
  ⟨3653221,3929422⟩,
  ⟨3653179,3929383⟩,
  ⟨3653136,3929344⟩
]

theorem screenB599700Block12416_12448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12416 screenB599700Boundary12448 screenB599700Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12416 screenB599700Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12448_12480 : List CellEndpoint := [
  ⟨3653094,3929306⟩,
  ⟨3653052,3929267⟩,
  ⟨3653009,3929229⟩,
  ⟨3652967,3929190⟩,
  ⟨3652924,3929151⟩,
  ⟨3652882,3929113⟩,
  ⟨3652840,3929074⟩,
  ⟨3652797,3929035⟩,
  ⟨3652755,3928997⟩,
  ⟨3652712,3928958⟩,
  ⟨3652670,3928920⟩,
  ⟨3652628,3928881⟩,
  ⟨3652585,3928842⟩,
  ⟨3652543,3928804⟩,
  ⟨3652501,3928765⟩,
  ⟨3652458,3928727⟩,
  ⟨3652416,3928688⟩,
  ⟨3652374,3928649⟩,
  ⟨3652331,3928611⟩,
  ⟨3652289,3928572⟩,
  ⟨3652246,3928534⟩,
  ⟨3652204,3928495⟩,
  ⟨3652162,3928456⟩,
  ⟨3652119,3928418⟩,
  ⟨3652077,3928379⟩,
  ⟨3652035,3928341⟩,
  ⟨3651992,3928302⟩,
  ⟨3651950,3928264⟩,
  ⟨3651908,3928225⟩,
  ⟨3651865,3928186⟩,
  ⟨3651823,3928148⟩,
  ⟨3651781,3928109⟩
]

theorem screenB599700Block12448_12480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12448 screenB599700Boundary12480 screenB599700Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12448 screenB599700Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12480_12512 : List CellEndpoint := [
  ⟨3651738,3928071⟩,
  ⟨3651696,3928032⟩,
  ⟨3651654,3927994⟩,
  ⟨3651612,3927955⟩,
  ⟨3651569,3927917⟩,
  ⟨3651527,3927878⟩,
  ⟨3651485,3927840⟩,
  ⟨3651442,3927801⟩,
  ⟨3651400,3927762⟩,
  ⟨3651358,3927724⟩,
  ⟨3651315,3927685⟩,
  ⟨3651273,3927647⟩,
  ⟨3651231,3927608⟩,
  ⟨3651189,3927570⟩,
  ⟨3651146,3927531⟩,
  ⟨3651104,3927493⟩,
  ⟨3651062,3927454⟩,
  ⟨3651019,3927416⟩,
  ⟨3650977,3927377⟩,
  ⟨3650935,3927339⟩,
  ⟨3650893,3927300⟩,
  ⟨3650850,3927262⟩,
  ⟨3650808,3927223⟩,
  ⟨3650766,3927185⟩,
  ⟨3650724,3927146⟩,
  ⟨3650681,3927108⟩,
  ⟨3650639,3927069⟩,
  ⟨3650597,3927031⟩,
  ⟨3650555,3926992⟩,
  ⟨3650512,3926954⟩,
  ⟨3650470,3926916⟩,
  ⟨3650428,3926877⟩
]

theorem screenB599700Block12480_12512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12480 screenB599700Boundary12512 screenB599700Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12480 screenB599700Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12512_12544 : List CellEndpoint := [
  ⟨3650386,3926839⟩,
  ⟨3650343,3926800⟩,
  ⟨3650301,3926762⟩,
  ⟨3650259,3926723⟩,
  ⟨3650217,3926685⟩,
  ⟨3650175,3926646⟩,
  ⟨3650132,3926608⟩,
  ⟨3650090,3926569⟩,
  ⟨3650048,3926531⟩,
  ⟨3650006,3926493⟩,
  ⟨3649964,3926454⟩,
  ⟨3649921,3926416⟩,
  ⟨3649879,3926377⟩,
  ⟨3649837,3926339⟩,
  ⟨3649795,3926300⟩,
  ⟨3649753,3926262⟩,
  ⟨3649710,3926224⟩,
  ⟨3649668,3926185⟩,
  ⟨3649626,3926147⟩,
  ⟨3649584,3926108⟩,
  ⟨3649542,3926070⟩,
  ⟨3649500,3926031⟩,
  ⟨3649457,3925993⟩,
  ⟨3649415,3925955⟩,
  ⟨3649373,3925916⟩,
  ⟨3649331,3925878⟩,
  ⟨3649289,3925839⟩,
  ⟨3649247,3925801⟩,
  ⟨3649204,3925763⟩,
  ⟨3649162,3925724⟩,
  ⟨3649120,3925686⟩,
  ⟨3649078,3925648⟩
]

theorem screenB599700Block12512_12544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12512 screenB599700Boundary12544 screenB599700Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12512 screenB599700Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12544_12576 : List CellEndpoint := [
  ⟨3649036,3925609⟩,
  ⟨3648994,3925571⟩,
  ⟨3648952,3925532⟩,
  ⟨3648909,3925494⟩,
  ⟨3648867,3925456⟩,
  ⟨3648825,3925417⟩,
  ⟨3648783,3925379⟩,
  ⟨3648741,3925341⟩,
  ⟨3648699,3925302⟩,
  ⟨3648657,3925264⟩,
  ⟨3648615,3925226⟩,
  ⟨3648572,3925187⟩,
  ⟨3648530,3925149⟩,
  ⟨3648488,3925111⟩,
  ⟨3648446,3925072⟩,
  ⟨3648404,3925034⟩,
  ⟨3648362,3924996⟩,
  ⟨3648320,3924957⟩,
  ⟨3648278,3924919⟩,
  ⟨3648236,3924881⟩,
  ⟨3648194,3924842⟩,
  ⟨3648152,3924804⟩,
  ⟨3648109,3924766⟩,
  ⟨3648067,3924727⟩,
  ⟨3648025,3924689⟩,
  ⟨3647983,3924651⟩,
  ⟨3647941,3924612⟩,
  ⟨3647899,3924574⟩,
  ⟨3647857,3924536⟩,
  ⟨3647815,3924497⟩,
  ⟨3647773,3924459⟩,
  ⟨3647731,3924421⟩
]

theorem screenB599700Block12544_12576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12544 screenB599700Boundary12576 screenB599700Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12544 screenB599700Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12576_12608 : List CellEndpoint := [
  ⟨3647689,3924383⟩,
  ⟨3647647,3924344⟩,
  ⟨3647605,3924306⟩,
  ⟨3647563,3924268⟩,
  ⟨3647521,3924229⟩,
  ⟨3647479,3924191⟩,
  ⟨3647436,3924153⟩,
  ⟨3647394,3924115⟩,
  ⟨3647352,3924076⟩,
  ⟨3647310,3924038⟩,
  ⟨3647268,3924000⟩,
  ⟨3647226,3923962⟩,
  ⟨3647184,3923923⟩,
  ⟨3647142,3923885⟩,
  ⟨3647100,3923847⟩,
  ⟨3647058,3923809⟩,
  ⟨3647016,3923770⟩,
  ⟨3646974,3923732⟩,
  ⟨3646932,3923694⟩,
  ⟨3646890,3923656⟩,
  ⟨3646848,3923617⟩,
  ⟨3646806,3923579⟩,
  ⟨3646764,3923541⟩,
  ⟨3646722,3923503⟩,
  ⟨3646680,3923464⟩,
  ⟨3646638,3923426⟩,
  ⟨3646596,3923388⟩,
  ⟨3646554,3923350⟩,
  ⟨3646512,3923312⟩,
  ⟨3646470,3923273⟩,
  ⟨3646428,3923235⟩,
  ⟨3646386,3923197⟩
]

theorem screenB599700Block12576_12608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12576 screenB599700Boundary12608 screenB599700Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12576 screenB599700Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12608_12640 : List CellEndpoint := [
  ⟨3646344,3923159⟩,
  ⟨3646302,3923121⟩,
  ⟨3646260,3923082⟩,
  ⟨3646218,3923044⟩,
  ⟨3646176,3923006⟩,
  ⟨3646134,3922968⟩,
  ⟨3646093,3922930⟩,
  ⟨3646051,3922891⟩,
  ⟨3646009,3922853⟩,
  ⟨3645967,3922815⟩,
  ⟨3645925,3922777⟩,
  ⟨3645883,3922739⟩,
  ⟨3645841,3922700⟩,
  ⟨3645799,3922662⟩,
  ⟨3645757,3922624⟩,
  ⟨3645715,3922586⟩,
  ⟨3645673,3922548⟩,
  ⟨3645631,3922510⟩,
  ⟨3645589,3922472⟩,
  ⟨3645547,3922433⟩,
  ⟨3645505,3922395⟩,
  ⟨3645463,3922357⟩,
  ⟨3645421,3922319⟩,
  ⟨3645380,3922281⟩,
  ⟨3645338,3922243⟩,
  ⟨3645296,3922205⟩,
  ⟨3645254,3922166⟩,
  ⟨3645212,3922128⟩,
  ⟨3645170,3922090⟩,
  ⟨3645128,3922052⟩,
  ⟨3645086,3922014⟩,
  ⟨3645044,3921976⟩
]

theorem screenB599700Block12608_12640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12608 screenB599700Boundary12640 screenB599700Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12608 screenB599700Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12640_12672 : List CellEndpoint := [
  ⟨3645002,3921938⟩,
  ⟨3644960,3921900⟩,
  ⟨3644919,3921861⟩,
  ⟨3644877,3921823⟩,
  ⟨3644835,3921785⟩,
  ⟨3644793,3921747⟩,
  ⟨3644751,3921709⟩,
  ⟨3644709,3921671⟩,
  ⟨3644667,3921633⟩,
  ⟨3644625,3921595⟩,
  ⟨3644584,3921557⟩,
  ⟨3644542,3921519⟩,
  ⟨3644500,3921480⟩,
  ⟨3644458,3921442⟩,
  ⟨3644416,3921404⟩,
  ⟨3644374,3921366⟩,
  ⟨3644332,3921328⟩,
  ⟨3644291,3921290⟩,
  ⟨3644249,3921252⟩,
  ⟨3644207,3921214⟩,
  ⟨3644165,3921176⟩,
  ⟨3644123,3921138⟩,
  ⟨3644081,3921100⟩,
  ⟨3644040,3921062⟩,
  ⟨3643998,3921024⟩,
  ⟨3643956,3920986⟩,
  ⟨3643914,3920948⟩,
  ⟨3643872,3920909⟩,
  ⟨3643830,3920871⟩,
  ⟨3643789,3920833⟩,
  ⟨3643747,3920795⟩,
  ⟨3643705,3920757⟩
]

theorem screenB599700Block12640_12672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12640 screenB599700Boundary12672 screenB599700Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12640 screenB599700Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12672_12704 : List CellEndpoint := [
  ⟨3643663,3920719⟩,
  ⟨3643621,3920681⟩,
  ⟨3643580,3920643⟩,
  ⟨3643538,3920605⟩,
  ⟨3643496,3920567⟩,
  ⟨3643454,3920529⟩,
  ⟨3643412,3920491⟩,
  ⟨3643371,3920453⟩,
  ⟨3643329,3920415⟩,
  ⟨3643287,3920377⟩,
  ⟨3643245,3920339⟩,
  ⟨3643204,3920301⟩,
  ⟨3643162,3920263⟩,
  ⟨3643120,3920225⟩,
  ⟨3643078,3920187⟩,
  ⟨3643037,3920149⟩,
  ⟨3642995,3920111⟩,
  ⟨3642953,3920073⟩,
  ⟨3642911,3920035⟩,
  ⟨3642870,3919997⟩,
  ⟨3642828,3919959⟩,
  ⟨3642786,3919921⟩,
  ⟨3642744,3919883⟩,
  ⟨3642703,3919845⟩,
  ⟨3642661,3919807⟩,
  ⟨3642619,3919769⟩,
  ⟨3642577,3919731⟩,
  ⟨3642536,3919693⟩,
  ⟨3642494,3919656⟩,
  ⟨3642452,3919618⟩,
  ⟨3642410,3919580⟩,
  ⟨3642369,3919542⟩
]

theorem screenB599700Block12672_12704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12672 screenB599700Boundary12704 screenB599700Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12672 screenB599700Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12704_12736 : List CellEndpoint := [
  ⟨3642327,3919504⟩,
  ⟨3642285,3919466⟩,
  ⟨3642244,3919428⟩,
  ⟨3642202,3919390⟩,
  ⟨3642160,3919352⟩,
  ⟨3642118,3919314⟩,
  ⟨3642077,3919276⟩,
  ⟨3642035,3919238⟩,
  ⟨3641993,3919200⟩,
  ⟨3641952,3919162⟩,
  ⟨3641910,3919124⟩,
  ⟨3641868,3919086⟩,
  ⟨3641827,3919049⟩,
  ⟨3641785,3919011⟩,
  ⟨3641743,3918973⟩,
  ⟨3641701,3918935⟩,
  ⟨3641660,3918897⟩,
  ⟨3641618,3918859⟩,
  ⟨3641576,3918821⟩,
  ⟨3641535,3918783⟩,
  ⟨3641493,3918745⟩,
  ⟨3641451,3918707⟩,
  ⟨3641410,3918670⟩,
  ⟨3641368,3918632⟩,
  ⟨3641326,3918594⟩,
  ⟨3641285,3918556⟩,
  ⟨3641243,3918518⟩,
  ⟨3641202,3918480⟩,
  ⟨3641160,3918442⟩,
  ⟨3641118,3918404⟩,
  ⟨3641077,3918367⟩,
  ⟨3641035,3918329⟩
]

theorem screenB599700Block12704_12736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12704 screenB599700Boundary12736 screenB599700Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12704 screenB599700Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12736_12768 : List CellEndpoint := [
  ⟨3640993,3918291⟩,
  ⟨3640952,3918253⟩,
  ⟨3640910,3918215⟩,
  ⟨3640868,3918177⟩,
  ⟨3640827,3918139⟩,
  ⟨3640785,3918102⟩,
  ⟨3640743,3918064⟩,
  ⟨3640702,3918026⟩,
  ⟨3640660,3917988⟩,
  ⟨3640619,3917950⟩,
  ⟨3640577,3917912⟩,
  ⟨3640535,3917875⟩,
  ⟨3640494,3917837⟩,
  ⟨3640452,3917799⟩,
  ⟨3640411,3917761⟩,
  ⟨3640369,3917723⟩,
  ⟨3640327,3917685⟩,
  ⟨3640286,3917648⟩,
  ⟨3640244,3917610⟩,
  ⟨3640203,3917572⟩,
  ⟨3640161,3917534⟩,
  ⟨3640119,3917496⟩,
  ⟨3640078,3917459⟩,
  ⟨3640036,3917421⟩,
  ⟨3639995,3917383⟩,
  ⟨3639953,3917345⟩,
  ⟨3639911,3917307⟩,
  ⟨3639870,3917270⟩,
  ⟨3639828,3917232⟩,
  ⟨3639787,3917194⟩,
  ⟨3639745,3917156⟩,
  ⟨3639704,3917118⟩
]

theorem screenB599700Block12736_12768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12736 screenB599700Boundary12768 screenB599700Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12736 screenB599700Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12768_12800 : List CellEndpoint := [
  ⟨3639662,3917081⟩,
  ⟨3639621,3917043⟩,
  ⟨3639579,3917005⟩,
  ⟨3639537,3916967⟩,
  ⟨3639496,3916930⟩,
  ⟨3639454,3916892⟩,
  ⟨3639413,3916854⟩,
  ⟨3639371,3916816⟩,
  ⟨3639330,3916779⟩,
  ⟨3639288,3916741⟩,
  ⟨3639247,3916703⟩,
  ⟨3639205,3916665⟩,
  ⟨3639164,3916628⟩,
  ⟨3639122,3916590⟩,
  ⟨3639081,3916552⟩,
  ⟨3639039,3916514⟩,
  ⟨3638998,3916477⟩,
  ⟨3638956,3916439⟩,
  ⟨3638915,3916401⟩,
  ⟨3638873,3916363⟩,
  ⟨3638832,3916326⟩,
  ⟨3638790,3916288⟩,
  ⟨3638749,3916250⟩,
  ⟨3638707,3916213⟩,
  ⟨3638666,3916175⟩,
  ⟨3638624,3916137⟩,
  ⟨3638583,3916099⟩,
  ⟨3638541,3916062⟩,
  ⟨3638500,3916024⟩,
  ⟨3638458,3915986⟩,
  ⟨3638417,3915949⟩,
  ⟨3638375,3915911⟩
]

theorem screenB599700Block12768_12800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12768 screenB599700Boundary12800 screenB599700Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12768 screenB599700Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12800_12832 : List CellEndpoint := [
  ⟨3638334,3915873⟩,
  ⟨3638292,3915835⟩,
  ⟨3638251,3915798⟩,
  ⟨3638209,3915760⟩,
  ⟨3638168,3915722⟩,
  ⟨3638126,3915685⟩,
  ⟨3638085,3915647⟩,
  ⟨3638043,3915609⟩,
  ⟨3638002,3915572⟩,
  ⟨3637961,3915534⟩,
  ⟨3637919,3915496⟩,
  ⟨3637878,3915459⟩,
  ⟨3637836,3915421⟩,
  ⟨3637795,3915383⟩,
  ⟨3637753,3915346⟩,
  ⟨3637712,3915308⟩,
  ⟨3637670,3915270⟩,
  ⟨3637629,3915233⟩,
  ⟨3637588,3915195⟩,
  ⟨3637546,3915158⟩,
  ⟨3637505,3915120⟩,
  ⟨3637463,3915082⟩,
  ⟨3637422,3915045⟩,
  ⟨3637380,3915007⟩,
  ⟨3637339,3914969⟩,
  ⟨3637298,3914932⟩,
  ⟨3637256,3914894⟩,
  ⟨3637215,3914856⟩,
  ⟨3637173,3914819⟩,
  ⟨3637132,3914781⟩,
  ⟨3637091,3914744⟩,
  ⟨3637049,3914706⟩
]

theorem screenB599700Block12800_12832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12800 screenB599700Boundary12832 screenB599700Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12800 screenB599700Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12832_12864 : List CellEndpoint := [
  ⟨3637008,3914668⟩,
  ⟨3636966,3914631⟩,
  ⟨3636925,3914593⟩,
  ⟨3636884,3914556⟩,
  ⟨3636842,3914518⟩,
  ⟨3636801,3914480⟩,
  ⟨3636760,3914443⟩,
  ⟨3636718,3914405⟩,
  ⟨3636677,3914368⟩,
  ⟨3636635,3914330⟩,
  ⟨3636594,3914292⟩,
  ⟨3636553,3914255⟩,
  ⟨3636511,3914217⟩,
  ⟨3636470,3914180⟩,
  ⟨3636429,3914142⟩,
  ⟨3636387,3914105⟩,
  ⟨3636346,3914067⟩,
  ⟨3636305,3914029⟩,
  ⟨3636263,3913992⟩,
  ⟨3636222,3913954⟩,
  ⟨3636181,3913917⟩,
  ⟨3636139,3913879⟩,
  ⟨3636098,3913842⟩,
  ⟨3636057,3913804⟩,
  ⟨3636015,3913767⟩,
  ⟨3635974,3913729⟩,
  ⟨3635933,3913691⟩,
  ⟨3635891,3913654⟩,
  ⟨3635850,3913616⟩,
  ⟨3635809,3913579⟩,
  ⟨3635767,3913541⟩,
  ⟨3635726,3913504⟩
]

theorem screenB599700Block12832_12864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12832 screenB599700Boundary12864 screenB599700Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12832 screenB599700Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12864_12896 : List CellEndpoint := [
  ⟨3635685,3913466⟩,
  ⟨3635643,3913429⟩,
  ⟨3635602,3913391⟩,
  ⟨3635561,3913354⟩,
  ⟨3635519,3913316⟩,
  ⟨3635478,3913279⟩,
  ⟨3635437,3913241⟩,
  ⟨3635396,3913204⟩,
  ⟨3635354,3913166⟩,
  ⟨3635313,3913129⟩,
  ⟨3635272,3913091⟩,
  ⟨3635230,3913054⟩,
  ⟨3635189,3913016⟩,
  ⟨3635148,3912979⟩,
  ⟨3635107,3912941⟩,
  ⟨3635065,3912904⟩,
  ⟨3635024,3912866⟩,
  ⟨3634983,3912829⟩,
  ⟨3634941,3912791⟩,
  ⟨3634900,3912754⟩,
  ⟨3634859,3912716⟩,
  ⟨3634818,3912679⟩,
  ⟨3634776,3912641⟩,
  ⟨3634735,3912604⟩,
  ⟨3634694,3912566⟩,
  ⟨3634653,3912529⟩,
  ⟨3634611,3912491⟩,
  ⟨3634570,3912454⟩,
  ⟨3634529,3912417⟩,
  ⟨3634488,3912379⟩,
  ⟨3634446,3912342⟩,
  ⟨3634405,3912304⟩
]

theorem screenB599700Block12864_12896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12864 screenB599700Boundary12896 screenB599700Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12864 screenB599700Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12896_12928 : List CellEndpoint := [
  ⟨3634364,3912267⟩,
  ⟨3634323,3912229⟩,
  ⟨3634282,3912192⟩,
  ⟨3634240,3912154⟩,
  ⟨3634199,3912117⟩,
  ⟨3634158,3912080⟩,
  ⟨3634117,3912042⟩,
  ⟨3634075,3912005⟩,
  ⟨3634034,3911967⟩,
  ⟨3633993,3911930⟩,
  ⟨3633952,3911892⟩,
  ⟨3633911,3911855⟩,
  ⟨3633869,3911818⟩,
  ⟨3633828,3911780⟩,
  ⟨3633787,3911743⟩,
  ⟨3633746,3911705⟩,
  ⟨3633705,3911668⟩,
  ⟨3633663,3911631⟩,
  ⟨3633622,3911593⟩,
  ⟨3633581,3911556⟩,
  ⟨3633540,3911518⟩,
  ⟨3633499,3911481⟩,
  ⟨3633458,3911444⟩,
  ⟨3633416,3911406⟩,
  ⟨3633375,3911369⟩,
  ⟨3633334,3911332⟩,
  ⟨3633293,3911294⟩,
  ⟨3633252,3911257⟩,
  ⟨3633211,3911219⟩,
  ⟨3633169,3911182⟩,
  ⟨3633128,3911145⟩,
  ⟨3633087,3911107⟩
]

theorem screenB599700Block12896_12928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12896 screenB599700Boundary12928 screenB599700Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12896 screenB599700Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12928_12960 : List CellEndpoint := [
  ⟨3633046,3911070⟩,
  ⟨3633005,3911033⟩,
  ⟨3632964,3910995⟩,
  ⟨3632923,3910958⟩,
  ⟨3632881,3910921⟩,
  ⟨3632840,3910883⟩,
  ⟨3632799,3910846⟩,
  ⟨3632758,3910808⟩,
  ⟨3632717,3910771⟩,
  ⟨3632676,3910734⟩,
  ⟨3632635,3910696⟩,
  ⟨3632594,3910659⟩,
  ⟨3632552,3910622⟩,
  ⟨3632511,3910584⟩,
  ⟨3632470,3910547⟩,
  ⟨3632429,3910510⟩,
  ⟨3632388,3910473⟩,
  ⟨3632347,3910435⟩,
  ⟨3632306,3910398⟩,
  ⟨3632265,3910361⟩,
  ⟨3632224,3910323⟩,
  ⟨3632183,3910286⟩,
  ⟨3632141,3910249⟩,
  ⟨3632100,3910211⟩,
  ⟨3632059,3910174⟩,
  ⟨3632018,3910137⟩,
  ⟨3631977,3910099⟩,
  ⟨3631936,3910062⟩,
  ⟨3631895,3910025⟩,
  ⟨3631854,3909988⟩,
  ⟨3631813,3909950⟩,
  ⟨3631772,3909913⟩
]

theorem screenB599700Block12928_12960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12928 screenB599700Boundary12960 screenB599700Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12928 screenB599700Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12960_12992 : List CellEndpoint := [
  ⟨3631731,3909876⟩,
  ⟨3631690,3909838⟩,
  ⟨3631649,3909801⟩,
  ⟨3631607,3909764⟩,
  ⟨3631566,3909727⟩,
  ⟨3631525,3909689⟩,
  ⟨3631484,3909652⟩,
  ⟨3631443,3909615⟩,
  ⟨3631402,3909578⟩,
  ⟨3631361,3909540⟩,
  ⟨3631320,3909503⟩,
  ⟨3631279,3909466⟩,
  ⟨3631238,3909429⟩,
  ⟨3631197,3909391⟩,
  ⟨3631156,3909354⟩,
  ⟨3631115,3909317⟩,
  ⟨3631074,3909280⟩,
  ⟨3631033,3909242⟩,
  ⟨3630992,3909205⟩,
  ⟨3630951,3909168⟩,
  ⟨3630910,3909131⟩,
  ⟨3630869,3909093⟩,
  ⟨3630828,3909056⟩,
  ⟨3630787,3909019⟩,
  ⟨3630746,3908982⟩,
  ⟨3630705,3908945⟩,
  ⟨3630664,3908907⟩,
  ⟨3630623,3908870⟩,
  ⟨3630582,3908833⟩,
  ⟨3630541,3908796⟩,
  ⟨3630500,3908759⟩,
  ⟨3630459,3908721⟩
]

theorem screenB599700Block12960_12992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12960 screenB599700Boundary12992 screenB599700Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12960 screenB599700Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12992_13024 : List CellEndpoint := [
  ⟨3630418,3908684⟩,
  ⟨3630377,3908647⟩,
  ⟨3630336,3908610⟩,
  ⟨3630295,3908573⟩,
  ⟨3630254,3908535⟩,
  ⟨3630213,3908498⟩,
  ⟨3630172,3908461⟩,
  ⟨3630131,3908424⟩,
  ⟨3630090,3908387⟩,
  ⟨3630049,3908350⟩,
  ⟨3630008,3908312⟩,
  ⟨3629967,3908275⟩,
  ⟨3629926,3908238⟩,
  ⟨3629885,3908201⟩,
  ⟨3629844,3908164⟩,
  ⟨3629803,3908127⟩,
  ⟨3629762,3908089⟩,
  ⟨3629721,3908052⟩,
  ⟨3629680,3908015⟩,
  ⟨3629639,3907978⟩,
  ⟨3629598,3907941⟩,
  ⟨3629558,3907904⟩,
  ⟨3629517,3907866⟩,
  ⟨3629476,3907829⟩,
  ⟨3629435,3907792⟩,
  ⟨3629394,3907755⟩,
  ⟨3629353,3907718⟩,
  ⟨3629312,3907681⟩,
  ⟨3629271,3907644⟩,
  ⟨3629230,3907607⟩,
  ⟨3629189,3907569⟩,
  ⟨3629148,3907532⟩
]

theorem screenB599700Block12992_13024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12992 screenB599700Boundary13024 screenB599700Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 12992 screenB599700Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13024_13056 : List CellEndpoint := [
  ⟨3629107,3907495⟩,
  ⟨3629066,3907458⟩,
  ⟨3629026,3907421⟩,
  ⟨3628985,3907384⟩,
  ⟨3628944,3907347⟩,
  ⟨3628903,3907310⟩,
  ⟨3628862,3907273⟩,
  ⟨3628821,3907235⟩,
  ⟨3628780,3907198⟩,
  ⟨3628739,3907161⟩,
  ⟨3628698,3907124⟩,
  ⟨3628658,3907087⟩,
  ⟨3628617,3907050⟩,
  ⟨3628576,3907013⟩,
  ⟨3628535,3906976⟩,
  ⟨3628494,3906939⟩,
  ⟨3628453,3906902⟩,
  ⟨3628412,3906865⟩,
  ⟨3628371,3906828⟩,
  ⟨3628331,3906790⟩,
  ⟨3628290,3906753⟩,
  ⟨3628249,3906716⟩,
  ⟨3628208,3906679⟩,
  ⟨3628167,3906642⟩,
  ⟨3628126,3906605⟩,
  ⟨3628085,3906568⟩,
  ⟨3628045,3906531⟩,
  ⟨3628004,3906494⟩,
  ⟨3627963,3906457⟩,
  ⟨3627922,3906420⟩,
  ⟨3627881,3906383⟩,
  ⟨3627840,3906346⟩
]

theorem screenB599700Block13024_13056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13024 screenB599700Boundary13056 screenB599700Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13024 screenB599700Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13056_13088 : List CellEndpoint := [
  ⟨3627800,3906309⟩,
  ⟨3627759,3906272⟩,
  ⟨3627718,3906235⟩,
  ⟨3627677,3906198⟩,
  ⟨3627636,3906161⟩,
  ⟨3627595,3906124⟩,
  ⟨3627555,3906087⟩,
  ⟨3627514,3906050⟩,
  ⟨3627473,3906013⟩,
  ⟨3627432,3905976⟩,
  ⟨3627391,3905939⟩,
  ⟨3627351,3905902⟩,
  ⟨3627310,3905865⟩,
  ⟨3627269,3905828⟩,
  ⟨3627228,3905791⟩,
  ⟨3627187,3905754⟩,
  ⟨3627147,3905717⟩,
  ⟨3627106,3905680⟩,
  ⟨3627065,3905643⟩,
  ⟨3627024,3905606⟩,
  ⟨3626984,3905569⟩,
  ⟨3626943,3905532⟩,
  ⟨3626902,3905495⟩,
  ⟨3626861,3905458⟩,
  ⟨3626820,3905421⟩,
  ⟨3626780,3905384⟩,
  ⟨3626739,3905347⟩,
  ⟨3626698,3905310⟩,
  ⟨3626657,3905273⟩,
  ⟨3626617,3905236⟩,
  ⟨3626576,3905199⟩,
  ⟨3626535,3905162⟩
]

theorem screenB599700Block13056_13088 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13056 screenB599700Boundary13088 screenB599700Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13056 screenB599700Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13088_13120 : List CellEndpoint := [
  ⟨3626494,3905125⟩,
  ⟨3626454,3905088⟩,
  ⟨3626413,3905051⟩,
  ⟨3626372,3905014⟩,
  ⟨3626331,3904977⟩,
  ⟨3626291,3904940⟩,
  ⟨3626250,3904903⟩,
  ⟨3626209,3904866⟩,
  ⟨3626168,3904829⟩,
  ⟨3626128,3904793⟩,
  ⟨3626087,3904756⟩,
  ⟨3626046,3904719⟩,
  ⟨3626006,3904682⟩,
  ⟨3625965,3904645⟩,
  ⟨3625924,3904608⟩,
  ⟨3625883,3904571⟩,
  ⟨3625843,3904534⟩,
  ⟨3625802,3904497⟩,
  ⟨3625761,3904460⟩,
  ⟨3625721,3904423⟩,
  ⟨3625680,3904386⟩,
  ⟨3625639,3904350⟩,
  ⟨3625598,3904313⟩,
  ⟨3625558,3904276⟩,
  ⟨3625517,3904239⟩,
  ⟨3625476,3904202⟩,
  ⟨3625436,3904165⟩,
  ⟨3625395,3904128⟩,
  ⟨3625354,3904091⟩,
  ⟨3625314,3904054⟩,
  ⟨3625273,3904018⟩,
  ⟨3625232,3903981⟩
]

theorem screenB599700Block13088_13120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13088 screenB599700Boundary13120 screenB599700Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13088 screenB599700Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13120_13152 : List CellEndpoint := [
  ⟨3625192,3903944⟩,
  ⟨3625151,3903907⟩,
  ⟨3625110,3903870⟩,
  ⟨3625070,3903833⟩,
  ⟨3625029,3903796⟩,
  ⟨3624988,3903759⟩,
  ⟨3624948,3903723⟩,
  ⟨3624907,3903686⟩,
  ⟨3624866,3903649⟩,
  ⟨3624826,3903612⟩,
  ⟨3624785,3903575⟩,
  ⟨3624744,3903538⟩,
  ⟨3624704,3903501⟩,
  ⟨3624663,3903465⟩,
  ⟨3624623,3903428⟩,
  ⟨3624582,3903391⟩,
  ⟨3624541,3903354⟩,
  ⟨3624501,3903317⟩,
  ⟨3624460,3903280⟩,
  ⟨3624419,3903244⟩,
  ⟨3624379,3903207⟩,
  ⟨3624338,3903170⟩,
  ⟨3624297,3903133⟩,
  ⟨3624257,3903096⟩,
  ⟨3624216,3903060⟩,
  ⟨3624176,3903023⟩,
  ⟨3624135,3902986⟩,
  ⟨3624094,3902949⟩,
  ⟨3624054,3902912⟩,
  ⟨3624013,3902875⟩,
  ⟨3623973,3902839⟩,
  ⟨3623932,3902802⟩
]

theorem screenB599700Block13120_13152 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13120 screenB599700Boundary13152 screenB599700Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13120 screenB599700Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13152_13184 : List CellEndpoint := [
  ⟨3623891,3902765⟩,
  ⟨3623851,3902728⟩,
  ⟨3623810,3902692⟩,
  ⟨3623770,3902655⟩,
  ⟨3623729,3902618⟩,
  ⟨3623689,3902581⟩,
  ⟨3623648,3902544⟩,
  ⟨3623607,3902508⟩,
  ⟨3623567,3902471⟩,
  ⟨3623526,3902434⟩,
  ⟨3623486,3902397⟩,
  ⟨3623445,3902361⟩,
  ⟨3623405,3902324⟩,
  ⟨3623364,3902287⟩,
  ⟨3623323,3902250⟩,
  ⟨3623283,3902213⟩,
  ⟨3623242,3902177⟩,
  ⟨3623202,3902140⟩,
  ⟨3623161,3902103⟩,
  ⟨3623121,3902066⟩,
  ⟨3623080,3902030⟩,
  ⟨3623040,3901993⟩,
  ⟨3622999,3901956⟩,
  ⟨3622958,3901920⟩,
  ⟨3622918,3901883⟩,
  ⟨3622877,3901846⟩,
  ⟨3622837,3901809⟩,
  ⟨3622796,3901773⟩,
  ⟨3622756,3901736⟩,
  ⟨3622715,3901699⟩,
  ⟨3622675,3901662⟩,
  ⟨3622634,3901626⟩
]

theorem screenB599700Block13152_13184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13152 screenB599700Boundary13184 screenB599700Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13152 screenB599700Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13184_13216 : List CellEndpoint := [
  ⟨3622594,3901589⟩,
  ⟨3622553,3901552⟩,
  ⟨3622513,3901516⟩,
  ⟨3622472,3901479⟩,
  ⟨3622432,3901442⟩,
  ⟨3622391,3901405⟩,
  ⟨3622351,3901369⟩,
  ⟨3622310,3901332⟩,
  ⟨3622270,3901295⟩,
  ⟨3622229,3901259⟩,
  ⟨3622189,3901222⟩,
  ⟨3622148,3901185⟩,
  ⟨3622108,3901149⟩,
  ⟨3622067,3901112⟩,
  ⟨3622027,3901075⟩,
  ⟨3621986,3901039⟩,
  ⟨3621946,3901002⟩,
  ⟨3621905,3900965⟩,
  ⟨3621865,3900929⟩,
  ⟨3621824,3900892⟩,
  ⟨3621784,3900855⟩,
  ⟨3621743,3900819⟩,
  ⟨3621703,3900782⟩,
  ⟨3621662,3900745⟩,
  ⟨3621622,3900709⟩,
  ⟨3621582,3900672⟩,
  ⟨3621541,3900635⟩,
  ⟨3621501,3900599⟩,
  ⟨3621460,3900562⟩,
  ⟨3621420,3900525⟩,
  ⟨3621379,3900489⟩,
  ⟨3621339,3900452⟩
]

theorem screenB599700Block13184_13216 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13184 screenB599700Boundary13216 screenB599700Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13184 screenB599700Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13216_13248 : List CellEndpoint := [
  ⟨3621298,3900415⟩,
  ⟨3621258,3900379⟩,
  ⟨3621218,3900342⟩,
  ⟨3621177,3900305⟩,
  ⟨3621137,3900269⟩,
  ⟨3621096,3900232⟩,
  ⟨3621056,3900196⟩,
  ⟨3621015,3900159⟩,
  ⟨3620975,3900122⟩,
  ⟨3620935,3900086⟩,
  ⟨3620894,3900049⟩,
  ⟨3620854,3900013⟩,
  ⟨3620813,3899976⟩,
  ⟨3620773,3899939⟩,
  ⟨3620732,3899903⟩,
  ⟨3620692,3899866⟩,
  ⟨3620652,3899830⟩,
  ⟨3620611,3899793⟩,
  ⟨3620571,3899756⟩,
  ⟨3620530,3899720⟩,
  ⟨3620490,3899683⟩,
  ⟨3620450,3899647⟩,
  ⟨3620409,3899610⟩,
  ⟨3620369,3899573⟩,
  ⟨3620329,3899537⟩,
  ⟨3620288,3899500⟩,
  ⟨3620248,3899464⟩,
  ⟨3620207,3899427⟩,
  ⟨3620167,3899391⟩,
  ⟨3620127,3899354⟩,
  ⟨3620086,3899317⟩,
  ⟨3620046,3899281⟩
]

theorem screenB599700Block13216_13248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13216 screenB599700Boundary13248 screenB599700Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13216 screenB599700Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13248_13280 : List CellEndpoint := [
  ⟨3620006,3899244⟩,
  ⟨3619965,3899208⟩,
  ⟨3619925,3899171⟩,
  ⟨3619885,3899135⟩,
  ⟨3619844,3899098⟩,
  ⟨3619804,3899062⟩,
  ⟨3619763,3899025⟩,
  ⟨3619723,3898988⟩,
  ⟨3619683,3898952⟩,
  ⟨3619642,3898915⟩,
  ⟨3619602,3898879⟩,
  ⟨3619562,3898842⟩,
  ⟨3619521,3898806⟩,
  ⟨3619481,3898769⟩,
  ⟨3619441,3898733⟩,
  ⟨3619400,3898696⟩,
  ⟨3619360,3898660⟩,
  ⟨3619320,3898623⟩,
  ⟨3619280,3898587⟩,
  ⟨3619239,3898550⟩,
  ⟨3619199,3898514⟩,
  ⟨3619159,3898477⟩,
  ⟨3619118,3898441⟩,
  ⟨3619078,3898404⟩,
  ⟨3619038,3898368⟩,
  ⟨3618997,3898331⟩,
  ⟨3618957,3898295⟩,
  ⟨3618917,3898258⟩,
  ⟨3618877,3898222⟩,
  ⟨3618836,3898185⟩,
  ⟨3618796,3898149⟩,
  ⟨3618756,3898112⟩
]

theorem screenB599700Block13248_13280 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13248 screenB599700Boundary13280 screenB599700Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13248 screenB599700Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13280_13312 : List CellEndpoint := [
  ⟨3618715,3898076⟩,
  ⟨3618675,3898039⟩,
  ⟨3618635,3898003⟩,
  ⟨3618595,3897966⟩,
  ⟨3618554,3897930⟩,
  ⟨3618514,3897893⟩,
  ⟨3618474,3897857⟩,
  ⟨3618433,3897820⟩,
  ⟨3618393,3897784⟩,
  ⟨3618353,3897748⟩,
  ⟨3618313,3897711⟩,
  ⟨3618272,3897675⟩,
  ⟨3618232,3897638⟩,
  ⟨3618192,3897602⟩,
  ⟨3618152,3897565⟩,
  ⟨3618111,3897529⟩,
  ⟨3618071,3897492⟩,
  ⟨3618031,3897456⟩,
  ⟨3617991,3897420⟩,
  ⟨3617950,3897383⟩,
  ⟨3617910,3897347⟩,
  ⟨3617870,3897310⟩,
  ⟨3617830,3897274⟩,
  ⟨3617790,3897237⟩,
  ⟨3617749,3897201⟩,
  ⟨3617709,3897165⟩,
  ⟨3617669,3897128⟩,
  ⟨3617629,3897092⟩,
  ⟨3617588,3897055⟩,
  ⟨3617548,3897019⟩,
  ⟨3617508,3896982⟩,
  ⟨3617468,3896946⟩
]

theorem screenB599700Block13280_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13280 screenB599700Boundary13312 screenB599700Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13280 screenB599700Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows12288_12352 : List CellEndpoint := screenB599700Rows12288_12320++screenB599700Rows12320_12352
theorem screenB599700Block12288_12352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary12352 screenB599700Rows12288_12352 :=
  screenB599700Block12288_12320.append screenB599700Block12320_12352

def screenB599700Rows12352_12416 : List CellEndpoint := screenB599700Rows12352_12384++screenB599700Rows12384_12416
theorem screenB599700Block12352_12416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12352 screenB599700Boundary12416 screenB599700Rows12352_12416 :=
  screenB599700Block12352_12384.append screenB599700Block12384_12416

def screenB599700Rows12288_12416 : List CellEndpoint := screenB599700Rows12288_12352++screenB599700Rows12352_12416
theorem screenB599700Block12288_12416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary12416 screenB599700Rows12288_12416 :=
  screenB599700Block12288_12352.append screenB599700Block12352_12416

def screenB599700Rows12416_12480 : List CellEndpoint := screenB599700Rows12416_12448++screenB599700Rows12448_12480
theorem screenB599700Block12416_12480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12416 screenB599700Boundary12480 screenB599700Rows12416_12480 :=
  screenB599700Block12416_12448.append screenB599700Block12448_12480

def screenB599700Rows12480_12544 : List CellEndpoint := screenB599700Rows12480_12512++screenB599700Rows12512_12544
theorem screenB599700Block12480_12544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12480 screenB599700Boundary12544 screenB599700Rows12480_12544 :=
  screenB599700Block12480_12512.append screenB599700Block12512_12544

def screenB599700Rows12416_12544 : List CellEndpoint := screenB599700Rows12416_12480++screenB599700Rows12480_12544
theorem screenB599700Block12416_12544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12416 screenB599700Boundary12544 screenB599700Rows12416_12544 :=
  screenB599700Block12416_12480.append screenB599700Block12480_12544

def screenB599700Rows12288_12544 : List CellEndpoint := screenB599700Rows12288_12416++screenB599700Rows12416_12544
theorem screenB599700Block12288_12544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary12544 screenB599700Rows12288_12544 :=
  screenB599700Block12288_12416.append screenB599700Block12416_12544

def screenB599700Rows12544_12608 : List CellEndpoint := screenB599700Rows12544_12576++screenB599700Rows12576_12608
theorem screenB599700Block12544_12608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12544 screenB599700Boundary12608 screenB599700Rows12544_12608 :=
  screenB599700Block12544_12576.append screenB599700Block12576_12608

def screenB599700Rows12608_12672 : List CellEndpoint := screenB599700Rows12608_12640++screenB599700Rows12640_12672
theorem screenB599700Block12608_12672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12608 screenB599700Boundary12672 screenB599700Rows12608_12672 :=
  screenB599700Block12608_12640.append screenB599700Block12640_12672

def screenB599700Rows12544_12672 : List CellEndpoint := screenB599700Rows12544_12608++screenB599700Rows12608_12672
theorem screenB599700Block12544_12672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12544 screenB599700Boundary12672 screenB599700Rows12544_12672 :=
  screenB599700Block12544_12608.append screenB599700Block12608_12672

def screenB599700Rows12672_12736 : List CellEndpoint := screenB599700Rows12672_12704++screenB599700Rows12704_12736
theorem screenB599700Block12672_12736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12672 screenB599700Boundary12736 screenB599700Rows12672_12736 :=
  screenB599700Block12672_12704.append screenB599700Block12704_12736

def screenB599700Rows12736_12800 : List CellEndpoint := screenB599700Rows12736_12768++screenB599700Rows12768_12800
theorem screenB599700Block12736_12800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12736 screenB599700Boundary12800 screenB599700Rows12736_12800 :=
  screenB599700Block12736_12768.append screenB599700Block12768_12800

def screenB599700Rows12672_12800 : List CellEndpoint := screenB599700Rows12672_12736++screenB599700Rows12736_12800
theorem screenB599700Block12672_12800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12672 screenB599700Boundary12800 screenB599700Rows12672_12800 :=
  screenB599700Block12672_12736.append screenB599700Block12736_12800

def screenB599700Rows12544_12800 : List CellEndpoint := screenB599700Rows12544_12672++screenB599700Rows12672_12800
theorem screenB599700Block12544_12800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12544 screenB599700Boundary12800 screenB599700Rows12544_12800 :=
  screenB599700Block12544_12672.append screenB599700Block12672_12800

def screenB599700Rows12288_12800 : List CellEndpoint := screenB599700Rows12288_12544++screenB599700Rows12544_12800
theorem screenB599700Block12288_12800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary12800 screenB599700Rows12288_12800 :=
  screenB599700Block12288_12544.append screenB599700Block12544_12800

def screenB599700Rows12800_12864 : List CellEndpoint := screenB599700Rows12800_12832++screenB599700Rows12832_12864
theorem screenB599700Block12800_12864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12800 screenB599700Boundary12864 screenB599700Rows12800_12864 :=
  screenB599700Block12800_12832.append screenB599700Block12832_12864

def screenB599700Rows12864_12928 : List CellEndpoint := screenB599700Rows12864_12896++screenB599700Rows12896_12928
theorem screenB599700Block12864_12928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12864 screenB599700Boundary12928 screenB599700Rows12864_12928 :=
  screenB599700Block12864_12896.append screenB599700Block12896_12928

def screenB599700Rows12800_12928 : List CellEndpoint := screenB599700Rows12800_12864++screenB599700Rows12864_12928
theorem screenB599700Block12800_12928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12800 screenB599700Boundary12928 screenB599700Rows12800_12928 :=
  screenB599700Block12800_12864.append screenB599700Block12864_12928

def screenB599700Rows12928_12992 : List CellEndpoint := screenB599700Rows12928_12960++screenB599700Rows12960_12992
theorem screenB599700Block12928_12992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12928 screenB599700Boundary12992 screenB599700Rows12928_12992 :=
  screenB599700Block12928_12960.append screenB599700Block12960_12992

def screenB599700Rows12992_13056 : List CellEndpoint := screenB599700Rows12992_13024++screenB599700Rows13024_13056
theorem screenB599700Block12992_13056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12992 screenB599700Boundary13056 screenB599700Rows12992_13056 :=
  screenB599700Block12992_13024.append screenB599700Block13024_13056

def screenB599700Rows12928_13056 : List CellEndpoint := screenB599700Rows12928_12992++screenB599700Rows12992_13056
theorem screenB599700Block12928_13056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12928 screenB599700Boundary13056 screenB599700Rows12928_13056 :=
  screenB599700Block12928_12992.append screenB599700Block12992_13056

def screenB599700Rows12800_13056 : List CellEndpoint := screenB599700Rows12800_12928++screenB599700Rows12928_13056
theorem screenB599700Block12800_13056 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12800 screenB599700Boundary13056 screenB599700Rows12800_13056 :=
  screenB599700Block12800_12928.append screenB599700Block12928_13056

def screenB599700Rows13056_13120 : List CellEndpoint := screenB599700Rows13056_13088++screenB599700Rows13088_13120
theorem screenB599700Block13056_13120 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13056 screenB599700Boundary13120 screenB599700Rows13056_13120 :=
  screenB599700Block13056_13088.append screenB599700Block13088_13120

def screenB599700Rows13120_13184 : List CellEndpoint := screenB599700Rows13120_13152++screenB599700Rows13152_13184
theorem screenB599700Block13120_13184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13120 screenB599700Boundary13184 screenB599700Rows13120_13184 :=
  screenB599700Block13120_13152.append screenB599700Block13152_13184

def screenB599700Rows13056_13184 : List CellEndpoint := screenB599700Rows13056_13120++screenB599700Rows13120_13184
theorem screenB599700Block13056_13184 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13056 screenB599700Boundary13184 screenB599700Rows13056_13184 :=
  screenB599700Block13056_13120.append screenB599700Block13120_13184

def screenB599700Rows13184_13248 : List CellEndpoint := screenB599700Rows13184_13216++screenB599700Rows13216_13248
theorem screenB599700Block13184_13248 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13184 screenB599700Boundary13248 screenB599700Rows13184_13248 :=
  screenB599700Block13184_13216.append screenB599700Block13216_13248

def screenB599700Rows13248_13312 : List CellEndpoint := screenB599700Rows13248_13280++screenB599700Rows13280_13312
theorem screenB599700Block13248_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13248 screenB599700Boundary13312 screenB599700Rows13248_13312 :=
  screenB599700Block13248_13280.append screenB599700Block13280_13312

def screenB599700Rows13184_13312 : List CellEndpoint := screenB599700Rows13184_13248++screenB599700Rows13248_13312
theorem screenB599700Block13184_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13184 screenB599700Boundary13312 screenB599700Rows13184_13312 :=
  screenB599700Block13184_13248.append screenB599700Block13248_13312

def screenB599700Rows13056_13312 : List CellEndpoint := screenB599700Rows13056_13184++screenB599700Rows13184_13312
theorem screenB599700Block13056_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13056 screenB599700Boundary13312 screenB599700Rows13056_13312 :=
  screenB599700Block13056_13184.append screenB599700Block13184_13312

def screenB599700Rows12800_13312 : List CellEndpoint := screenB599700Rows12800_13056++screenB599700Rows13056_13312
theorem screenB599700Block12800_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12800 screenB599700Boundary13312 screenB599700Rows12800_13312 :=
  screenB599700Block12800_13056.append screenB599700Block13056_13312

def screenB599700Rows12288_13312 : List CellEndpoint := screenB599700Rows12288_12800++screenB599700Rows12800_13312
theorem screenB599700Block12288_13312 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary13312 screenB599700Rows12288_13312 :=
  screenB599700Block12288_12800.append screenB599700Block12800_13312

end V8.RealModel.ScreenGrid
