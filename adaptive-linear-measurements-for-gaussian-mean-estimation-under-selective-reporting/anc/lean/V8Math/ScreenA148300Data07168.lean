import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows07168_07200 : List CellEndpoint := [
  ⟨3561069,3840582⟩,
  ⟨3560995,3840514⟩,
  ⟨3560921,3840445⟩,
  ⟨3560847,3840377⟩,
  ⟨3560774,3840308⟩,
  ⟨3560700,3840240⟩,
  ⟨3560626,3840172⟩,
  ⟨3560552,3840103⟩,
  ⟨3560479,3840035⟩,
  ⟨3560405,3839966⟩,
  ⟨3560331,3839898⟩,
  ⟨3560258,3839830⟩,
  ⟨3560184,3839761⟩,
  ⟨3560110,3839693⟩,
  ⟨3560037,3839624⟩,
  ⟨3559963,3839556⟩,
  ⟨3559889,3839488⟩,
  ⟨3559816,3839419⟩,
  ⟨3559742,3839351⟩,
  ⟨3559668,3839283⟩,
  ⟨3559595,3839214⟩,
  ⟨3559521,3839146⟩,
  ⟨3559448,3839078⟩,
  ⟨3559374,3839009⟩,
  ⟨3559301,3838941⟩,
  ⟨3559227,3838873⟩,
  ⟨3559153,3838804⟩,
  ⟨3559080,3838736⟩,
  ⟨3559006,3838668⟩,
  ⟨3558933,3838600⟩,
  ⟨3558859,3838531⟩,
  ⟨3558786,3838463⟩
]

theorem screenA148300Block07168_07200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary07200 screenA148300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7168 screenA148300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07200_07232 : List CellEndpoint := [
  ⟨3558712,3838395⟩,
  ⟨3558639,3838327⟩,
  ⟨3558565,3838259⟩,
  ⟨3558492,3838190⟩,
  ⟨3558418,3838122⟩,
  ⟨3558345,3838054⟩,
  ⟨3558271,3837986⟩,
  ⟨3558198,3837918⟩,
  ⟨3558125,3837850⟩,
  ⟨3558051,3837781⟩,
  ⟨3557978,3837713⟩,
  ⟨3557904,3837645⟩,
  ⟨3557831,3837577⟩,
  ⟨3557758,3837509⟩,
  ⟨3557684,3837441⟩,
  ⟨3557611,3837373⟩,
  ⟨3557537,3837305⟩,
  ⟨3557464,3837236⟩,
  ⟨3557391,3837168⟩,
  ⟨3557317,3837100⟩,
  ⟨3557244,3837032⟩,
  ⟨3557171,3836964⟩,
  ⟨3557097,3836896⟩,
  ⟨3557024,3836828⟩,
  ⟨3556951,3836760⟩,
  ⟨3556878,3836692⟩,
  ⟨3556804,3836624⟩,
  ⟨3556731,3836556⟩,
  ⟨3556658,3836488⟩,
  ⟨3556584,3836420⟩,
  ⟨3556511,3836352⟩,
  ⟨3556438,3836284⟩
]

theorem screenA148300Block07200_07232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07200 screenA148300Boundary07232 screenA148300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7200 screenA148300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07232_07264 : List CellEndpoint := [
  ⟨3556365,3836216⟩,
  ⟨3556292,3836148⟩,
  ⟨3556218,3836080⟩,
  ⟨3556145,3836012⟩,
  ⟨3556072,3835945⟩,
  ⟨3555999,3835877⟩,
  ⟨3555926,3835809⟩,
  ⟨3555852,3835741⟩,
  ⟨3555779,3835673⟩,
  ⟨3555706,3835605⟩,
  ⟨3555633,3835537⟩,
  ⟨3555560,3835469⟩,
  ⟨3555487,3835401⟩,
  ⟨3555413,3835334⟩,
  ⟨3555340,3835266⟩,
  ⟨3555267,3835198⟩,
  ⟨3555194,3835130⟩,
  ⟨3555121,3835062⟩,
  ⟨3555048,3834994⟩,
  ⟨3554975,3834927⟩,
  ⟨3554902,3834859⟩,
  ⟨3554829,3834791⟩,
  ⟨3554756,3834723⟩,
  ⟨3554683,3834656⟩,
  ⟨3554610,3834588⟩,
  ⟨3554537,3834520⟩,
  ⟨3554464,3834452⟩,
  ⟨3554391,3834385⟩,
  ⟨3554318,3834317⟩,
  ⟨3554245,3834249⟩,
  ⟨3554172,3834181⟩,
  ⟨3554099,3834114⟩
]

theorem screenA148300Block07232_07264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07232 screenA148300Boundary07264 screenA148300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7232 screenA148300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07264_07296 : List CellEndpoint := [
  ⟨3554026,3834046⟩,
  ⟨3553953,3833978⟩,
  ⟨3553880,3833911⟩,
  ⟨3553807,3833843⟩,
  ⟨3553734,3833775⟩,
  ⟨3553661,3833708⟩,
  ⟨3553588,3833640⟩,
  ⟨3553515,3833572⟩,
  ⟨3553443,3833505⟩,
  ⟨3553370,3833437⟩,
  ⟨3553297,3833370⟩,
  ⟨3553224,3833302⟩,
  ⟨3553151,3833234⟩,
  ⟨3553078,3833167⟩,
  ⟨3553005,3833099⟩,
  ⟨3552933,3833032⟩,
  ⟨3552860,3832964⟩,
  ⟨3552787,3832897⟩,
  ⟨3552714,3832829⟩,
  ⟨3552641,3832761⟩,
  ⟨3552569,3832694⟩,
  ⟨3552496,3832626⟩,
  ⟨3552423,3832559⟩,
  ⟨3552350,3832491⟩,
  ⟨3552277,3832424⟩,
  ⟨3552205,3832356⟩,
  ⟨3552132,3832289⟩,
  ⟨3552059,3832221⟩,
  ⟨3551987,3832154⟩,
  ⟨3551914,3832087⟩,
  ⟨3551841,3832019⟩,
  ⟨3551768,3831952⟩
]

theorem screenA148300Block07264_07296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07264 screenA148300Boundary07296 screenA148300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7264 screenA148300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07296_07328 : List CellEndpoint := [
  ⟨3551696,3831884⟩,
  ⟨3551623,3831817⟩,
  ⟨3551550,3831749⟩,
  ⟨3551478,3831682⟩,
  ⟨3551405,3831615⟩,
  ⟨3551332,3831547⟩,
  ⟨3551260,3831480⟩,
  ⟨3551187,3831412⟩,
  ⟨3551114,3831345⟩,
  ⟨3551042,3831278⟩,
  ⟨3550969,3831210⟩,
  ⟨3550897,3831143⟩,
  ⟨3550824,3831076⟩,
  ⟨3550751,3831008⟩,
  ⟨3550679,3830941⟩,
  ⟨3550606,3830874⟩,
  ⟨3550534,3830806⟩,
  ⟨3550461,3830739⟩,
  ⟨3550389,3830672⟩,
  ⟨3550316,3830605⟩,
  ⟨3550243,3830537⟩,
  ⟨3550171,3830470⟩,
  ⟨3550098,3830403⟩,
  ⟨3550026,3830336⟩,
  ⟨3549953,3830268⟩,
  ⟨3549881,3830201⟩,
  ⟨3549808,3830134⟩,
  ⟨3549736,3830067⟩,
  ⟨3549664,3830000⟩,
  ⟨3549591,3829932⟩,
  ⟨3549519,3829865⟩,
  ⟨3549446,3829798⟩
]

theorem screenA148300Block07296_07328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07296 screenA148300Boundary07328 screenA148300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7296 screenA148300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07328_07360 : List CellEndpoint := [
  ⟨3549374,3829731⟩,
  ⟨3549301,3829664⟩,
  ⟨3549229,3829596⟩,
  ⟨3549157,3829529⟩,
  ⟨3549084,3829462⟩,
  ⟨3549012,3829395⟩,
  ⟨3548939,3829328⟩,
  ⟨3548867,3829261⟩,
  ⟨3548795,3829194⟩,
  ⟨3548722,3829127⟩,
  ⟨3548650,3829060⟩,
  ⟨3548578,3828992⟩,
  ⟨3548505,3828925⟩,
  ⟨3548433,3828858⟩,
  ⟨3548361,3828791⟩,
  ⟨3548288,3828724⟩,
  ⟨3548216,3828657⟩,
  ⟨3548144,3828590⟩,
  ⟨3548071,3828523⟩,
  ⟨3547999,3828456⟩,
  ⟨3547927,3828389⟩,
  ⟨3547855,3828322⟩,
  ⟨3547782,3828255⟩,
  ⟨3547710,3828188⟩,
  ⟨3547638,3828121⟩,
  ⟨3547566,3828054⟩,
  ⟨3547494,3827987⟩,
  ⟨3547421,3827920⟩,
  ⟨3547349,3827853⟩,
  ⟨3547277,3827786⟩,
  ⟨3547205,3827720⟩,
  ⟨3547133,3827653⟩
]

theorem screenA148300Block07328_07360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07328 screenA148300Boundary07360 screenA148300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7328 screenA148300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07360_07392 : List CellEndpoint := [
  ⟨3547060,3827586⟩,
  ⟨3546988,3827519⟩,
  ⟨3546916,3827452⟩,
  ⟨3546844,3827385⟩,
  ⟨3546772,3827318⟩,
  ⟨3546700,3827251⟩,
  ⟨3546628,3827184⟩,
  ⟨3546556,3827118⟩,
  ⟨3546483,3827051⟩,
  ⟨3546411,3826984⟩,
  ⟨3546339,3826917⟩,
  ⟨3546267,3826850⟩,
  ⟨3546195,3826783⟩,
  ⟨3546123,3826717⟩,
  ⟨3546051,3826650⟩,
  ⟨3545979,3826583⟩,
  ⟨3545907,3826516⟩,
  ⟨3545835,3826449⟩,
  ⟨3545763,3826383⟩,
  ⟨3545691,3826316⟩,
  ⟨3545619,3826249⟩,
  ⟨3545547,3826182⟩,
  ⟨3545475,3826116⟩,
  ⟨3545403,3826049⟩,
  ⟨3545331,3825982⟩,
  ⟨3545259,3825916⟩,
  ⟨3545187,3825849⟩,
  ⟨3545115,3825782⟩,
  ⟨3545043,3825715⟩,
  ⟨3544971,3825649⟩,
  ⟨3544899,3825582⟩,
  ⟨3544828,3825515⟩
]

theorem screenA148300Block07360_07392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07360 screenA148300Boundary07392 screenA148300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7360 screenA148300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07392_07424 : List CellEndpoint := [
  ⟨3544756,3825449⟩,
  ⟨3544684,3825382⟩,
  ⟨3544612,3825316⟩,
  ⟨3544540,3825249⟩,
  ⟨3544468,3825182⟩,
  ⟨3544396,3825116⟩,
  ⟨3544324,3825049⟩,
  ⟨3544252,3824982⟩,
  ⟨3544181,3824916⟩,
  ⟨3544109,3824849⟩,
  ⟨3544037,3824783⟩,
  ⟨3543965,3824716⟩,
  ⟨3543893,3824650⟩,
  ⟨3543821,3824583⟩,
  ⟨3543750,3824516⟩,
  ⟨3543678,3824450⟩,
  ⟨3543606,3824383⟩,
  ⟨3543534,3824317⟩,
  ⟨3543463,3824250⟩,
  ⟨3543391,3824184⟩,
  ⟨3543319,3824117⟩,
  ⟨3543247,3824051⟩,
  ⟨3543176,3823984⟩,
  ⟨3543104,3823918⟩,
  ⟨3543032,3823851⟩,
  ⟨3542960,3823785⟩,
  ⟨3542889,3823719⟩,
  ⟨3542817,3823652⟩,
  ⟨3542745,3823586⟩,
  ⟨3542674,3823519⟩,
  ⟨3542602,3823453⟩,
  ⟨3542530,3823386⟩
]

theorem screenA148300Block07392_07424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07392 screenA148300Boundary07424 screenA148300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7392 screenA148300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07424_07456 : List CellEndpoint := [
  ⟨3542459,3823320⟩,
  ⟨3542387,3823254⟩,
  ⟨3542315,3823187⟩,
  ⟨3542244,3823121⟩,
  ⟨3542172,3823055⟩,
  ⟨3542101,3822988⟩,
  ⟨3542029,3822922⟩,
  ⟨3541957,3822856⟩,
  ⟨3541886,3822789⟩,
  ⟨3541814,3822723⟩,
  ⟨3541743,3822657⟩,
  ⟨3541671,3822590⟩,
  ⟨3541600,3822524⟩,
  ⟨3541528,3822458⟩,
  ⟨3541457,3822391⟩,
  ⟨3541385,3822325⟩,
  ⟨3541313,3822259⟩,
  ⟨3541242,3822193⟩,
  ⟨3541170,3822126⟩,
  ⟨3541099,3822060⟩,
  ⟨3541028,3821994⟩,
  ⟨3540956,3821928⟩,
  ⟨3540885,3821861⟩,
  ⟨3540813,3821795⟩,
  ⟨3540742,3821729⟩,
  ⟨3540670,3821663⟩,
  ⟨3540599,3821596⟩,
  ⟨3540527,3821530⟩,
  ⟨3540456,3821464⟩,
  ⟨3540385,3821398⟩,
  ⟨3540313,3821332⟩,
  ⟨3540242,3821266⟩
]

theorem screenA148300Block07424_07456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07424 screenA148300Boundary07456 screenA148300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7424 screenA148300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07456_07488 : List CellEndpoint := [
  ⟨3540170,3821199⟩,
  ⟨3540099,3821133⟩,
  ⟨3540028,3821067⟩,
  ⟨3539956,3821001⟩,
  ⟨3539885,3820935⟩,
  ⟨3539814,3820869⟩,
  ⟨3539742,3820803⟩,
  ⟨3539671,3820737⟩,
  ⟨3539600,3820671⟩,
  ⟨3539528,3820604⟩,
  ⟨3539457,3820538⟩,
  ⟨3539386,3820472⟩,
  ⟨3539314,3820406⟩,
  ⟨3539243,3820340⟩,
  ⟨3539172,3820274⟩,
  ⟨3539101,3820208⟩,
  ⟨3539029,3820142⟩,
  ⟨3538958,3820076⟩,
  ⟨3538887,3820010⟩,
  ⟨3538816,3819944⟩,
  ⟨3538744,3819878⟩,
  ⟨3538673,3819812⟩,
  ⟨3538602,3819746⟩,
  ⟨3538531,3819680⟩,
  ⟨3538459,3819614⟩,
  ⟨3538388,3819548⟩,
  ⟨3538317,3819482⟩,
  ⟨3538246,3819416⟩,
  ⟨3538175,3819351⟩,
  ⟨3538104,3819285⟩,
  ⟨3538032,3819219⟩,
  ⟨3537961,3819153⟩
]

theorem screenA148300Block07456_07488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07456 screenA148300Boundary07488 screenA148300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7456 screenA148300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07488_07520 : List CellEndpoint := [
  ⟨3537890,3819087⟩,
  ⟨3537819,3819021⟩,
  ⟨3537748,3818955⟩,
  ⟨3537677,3818889⟩,
  ⟨3537606,3818823⟩,
  ⟨3537534,3818758⟩,
  ⟨3537463,3818692⟩,
  ⟨3537392,3818626⟩,
  ⟨3537321,3818560⟩,
  ⟨3537250,3818494⟩,
  ⟨3537179,3818428⟩,
  ⟨3537108,3818363⟩,
  ⟨3537037,3818297⟩,
  ⟨3536966,3818231⟩,
  ⟨3536895,3818165⟩,
  ⟨3536824,3818099⟩,
  ⟨3536753,3818034⟩,
  ⟨3536682,3817968⟩,
  ⟨3536611,3817902⟩,
  ⟨3536540,3817836⟩,
  ⟨3536469,3817771⟩,
  ⟨3536398,3817705⟩,
  ⟨3536327,3817639⟩,
  ⟨3536256,3817573⟩,
  ⟨3536185,3817508⟩,
  ⟨3536114,3817442⟩,
  ⟨3536043,3817376⟩,
  ⟨3535972,3817311⟩,
  ⟨3535901,3817245⟩,
  ⟨3535830,3817179⟩,
  ⟨3535759,3817114⟩,
  ⟨3535689,3817048⟩
]

theorem screenA148300Block07488_07520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07488 screenA148300Boundary07520 screenA148300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7488 screenA148300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07520_07552 : List CellEndpoint := [
  ⟨3535618,3816982⟩,
  ⟨3535547,3816917⟩,
  ⟨3535476,3816851⟩,
  ⟨3535405,3816785⟩,
  ⟨3535334,3816720⟩,
  ⟨3535263,3816654⟩,
  ⟨3535192,3816589⟩,
  ⟨3535122,3816523⟩,
  ⟨3535051,3816457⟩,
  ⟨3534980,3816392⟩,
  ⟨3534909,3816326⟩,
  ⟨3534838,3816261⟩,
  ⟨3534768,3816195⟩,
  ⟨3534697,3816130⟩,
  ⟨3534626,3816064⟩,
  ⟨3534555,3815998⟩,
  ⟨3534484,3815933⟩,
  ⟨3534414,3815867⟩,
  ⟨3534343,3815802⟩,
  ⟨3534272,3815736⟩,
  ⟨3534202,3815671⟩,
  ⟨3534131,3815605⟩,
  ⟨3534060,3815540⟩,
  ⟨3533989,3815474⟩,
  ⟨3533919,3815409⟩,
  ⟨3533848,3815344⟩,
  ⟨3533777,3815278⟩,
  ⟨3533707,3815213⟩,
  ⟨3533636,3815147⟩,
  ⟨3533565,3815082⟩,
  ⟨3533495,3815016⟩,
  ⟨3533424,3814951⟩
]

theorem screenA148300Block07520_07552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07520 screenA148300Boundary07552 screenA148300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7520 screenA148300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07552_07584 : List CellEndpoint := [
  ⟨3533353,3814886⟩,
  ⟨3533283,3814820⟩,
  ⟨3533212,3814755⟩,
  ⟨3533142,3814689⟩,
  ⟨3533071,3814624⟩,
  ⟨3533000,3814559⟩,
  ⟨3532930,3814493⟩,
  ⟨3532859,3814428⟩,
  ⟨3532789,3814363⟩,
  ⟨3532718,3814297⟩,
  ⟨3532648,3814232⟩,
  ⟨3532577,3814167⟩,
  ⟨3532506,3814101⟩,
  ⟨3532436,3814036⟩,
  ⟨3532365,3813971⟩,
  ⟨3532295,3813905⟩,
  ⟨3532224,3813840⟩,
  ⟨3532154,3813775⟩,
  ⟨3532083,3813710⟩,
  ⟨3532013,3813644⟩,
  ⟨3531942,3813579⟩,
  ⟨3531872,3813514⟩,
  ⟨3531802,3813449⟩,
  ⟨3531731,3813383⟩,
  ⟨3531661,3813318⟩,
  ⟨3531590,3813253⟩,
  ⟨3531520,3813188⟩,
  ⟨3531449,3813123⟩,
  ⟨3531379,3813057⟩,
  ⟨3531308,3812992⟩,
  ⟨3531238,3812927⟩,
  ⟨3531168,3812862⟩
]

theorem screenA148300Block07552_07584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07552 screenA148300Boundary07584 screenA148300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7552 screenA148300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07584_07616 : List CellEndpoint := [
  ⟨3531097,3812797⟩,
  ⟨3531027,3812732⟩,
  ⟨3530957,3812666⟩,
  ⟨3530886,3812601⟩,
  ⟨3530816,3812536⟩,
  ⟨3530745,3812471⟩,
  ⟨3530675,3812406⟩,
  ⟨3530605,3812341⟩,
  ⟨3530534,3812276⟩,
  ⟨3530464,3812211⟩,
  ⟨3530394,3812146⟩,
  ⟨3530323,3812080⟩,
  ⟨3530253,3812015⟩,
  ⟨3530183,3811950⟩,
  ⟨3530113,3811885⟩,
  ⟨3530042,3811820⟩,
  ⟨3529972,3811755⟩,
  ⟨3529902,3811690⟩,
  ⟨3529831,3811625⟩,
  ⟨3529761,3811560⟩,
  ⟨3529691,3811495⟩,
  ⟨3529621,3811430⟩,
  ⟨3529551,3811365⟩,
  ⟨3529480,3811300⟩,
  ⟨3529410,3811235⟩,
  ⟨3529340,3811170⟩,
  ⟨3529270,3811105⟩,
  ⟨3529199,3811040⟩,
  ⟨3529129,3810975⟩,
  ⟨3529059,3810910⟩,
  ⟨3528989,3810845⟩,
  ⟨3528919,3810781⟩
]

theorem screenA148300Block07584_07616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07584 screenA148300Boundary07616 screenA148300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7584 screenA148300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07616_07648 : List CellEndpoint := [
  ⟨3528849,3810716⟩,
  ⟨3528778,3810651⟩,
  ⟨3528708,3810586⟩,
  ⟨3528638,3810521⟩,
  ⟨3528568,3810456⟩,
  ⟨3528498,3810391⟩,
  ⟨3528428,3810326⟩,
  ⟨3528358,3810261⟩,
  ⟨3528288,3810197⟩,
  ⟨3528218,3810132⟩,
  ⟨3528148,3810067⟩,
  ⟨3528078,3810002⟩,
  ⟨3528007,3809937⟩,
  ⟨3527937,3809872⟩,
  ⟨3527867,3809808⟩,
  ⟨3527797,3809743⟩,
  ⟨3527727,3809678⟩,
  ⟨3527657,3809613⟩,
  ⟨3527587,3809548⟩,
  ⟨3527517,3809484⟩,
  ⟨3527447,3809419⟩,
  ⟨3527377,3809354⟩,
  ⟨3527307,3809289⟩,
  ⟨3527237,3809225⟩,
  ⟨3527167,3809160⟩,
  ⟨3527097,3809095⟩,
  ⟨3527027,3809030⟩,
  ⟨3526958,3808966⟩,
  ⟨3526888,3808901⟩,
  ⟨3526818,3808836⟩,
  ⟨3526748,3808772⟩,
  ⟨3526678,3808707⟩
]

theorem screenA148300Block07616_07648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07616 screenA148300Boundary07648 screenA148300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7616 screenA148300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07648_07680 : List CellEndpoint := [
  ⟨3526608,3808642⟩,
  ⟨3526538,3808578⟩,
  ⟨3526468,3808513⟩,
  ⟨3526398,3808448⟩,
  ⟨3526328,3808384⟩,
  ⟨3526259,3808319⟩,
  ⟨3526189,3808254⟩,
  ⟨3526119,3808190⟩,
  ⟨3526049,3808125⟩,
  ⟨3525979,3808061⟩,
  ⟨3525909,3807996⟩,
  ⟨3525840,3807931⟩,
  ⟨3525770,3807867⟩,
  ⟨3525700,3807802⟩,
  ⟨3525630,3807738⟩,
  ⟨3525560,3807673⟩,
  ⟨3525491,3807608⟩,
  ⟨3525421,3807544⟩,
  ⟨3525351,3807479⟩,
  ⟨3525281,3807415⟩,
  ⟨3525212,3807350⟩,
  ⟨3525142,3807286⟩,
  ⟨3525072,3807221⟩,
  ⟨3525002,3807157⟩,
  ⟨3524933,3807092⟩,
  ⟨3524863,3807028⟩,
  ⟨3524793,3806963⟩,
  ⟨3524724,3806899⟩,
  ⟨3524654,3806834⟩,
  ⟨3524584,3806770⟩,
  ⟨3524514,3806705⟩,
  ⟨3524445,3806641⟩
]

theorem screenA148300Block07648_07680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07648 screenA148300Boundary07680 screenA148300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 7648 screenA148300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows07168_07232 : List CellEndpoint := screenA148300Rows07168_07200++screenA148300Rows07200_07232
theorem screenA148300Block07168_07232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary07232 screenA148300Rows07168_07232 :=
  screenA148300Block07168_07200.append screenA148300Block07200_07232

def screenA148300Rows07232_07296 : List CellEndpoint := screenA148300Rows07232_07264++screenA148300Rows07264_07296
theorem screenA148300Block07232_07296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07232 screenA148300Boundary07296 screenA148300Rows07232_07296 :=
  screenA148300Block07232_07264.append screenA148300Block07264_07296

def screenA148300Rows07168_07296 : List CellEndpoint := screenA148300Rows07168_07232++screenA148300Rows07232_07296
theorem screenA148300Block07168_07296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary07296 screenA148300Rows07168_07296 :=
  screenA148300Block07168_07232.append screenA148300Block07232_07296

def screenA148300Rows07296_07360 : List CellEndpoint := screenA148300Rows07296_07328++screenA148300Rows07328_07360
theorem screenA148300Block07296_07360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07296 screenA148300Boundary07360 screenA148300Rows07296_07360 :=
  screenA148300Block07296_07328.append screenA148300Block07328_07360

def screenA148300Rows07360_07424 : List CellEndpoint := screenA148300Rows07360_07392++screenA148300Rows07392_07424
theorem screenA148300Block07360_07424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07360 screenA148300Boundary07424 screenA148300Rows07360_07424 :=
  screenA148300Block07360_07392.append screenA148300Block07392_07424

def screenA148300Rows07296_07424 : List CellEndpoint := screenA148300Rows07296_07360++screenA148300Rows07360_07424
theorem screenA148300Block07296_07424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07296 screenA148300Boundary07424 screenA148300Rows07296_07424 :=
  screenA148300Block07296_07360.append screenA148300Block07360_07424

def screenA148300Rows07168_07424 : List CellEndpoint := screenA148300Rows07168_07296++screenA148300Rows07296_07424
theorem screenA148300Block07168_07424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary07424 screenA148300Rows07168_07424 :=
  screenA148300Block07168_07296.append screenA148300Block07296_07424

def screenA148300Rows07424_07488 : List CellEndpoint := screenA148300Rows07424_07456++screenA148300Rows07456_07488
theorem screenA148300Block07424_07488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07424 screenA148300Boundary07488 screenA148300Rows07424_07488 :=
  screenA148300Block07424_07456.append screenA148300Block07456_07488

def screenA148300Rows07488_07552 : List CellEndpoint := screenA148300Rows07488_07520++screenA148300Rows07520_07552
theorem screenA148300Block07488_07552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07488 screenA148300Boundary07552 screenA148300Rows07488_07552 :=
  screenA148300Block07488_07520.append screenA148300Block07520_07552

def screenA148300Rows07424_07552 : List CellEndpoint := screenA148300Rows07424_07488++screenA148300Rows07488_07552
theorem screenA148300Block07424_07552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07424 screenA148300Boundary07552 screenA148300Rows07424_07552 :=
  screenA148300Block07424_07488.append screenA148300Block07488_07552

def screenA148300Rows07552_07616 : List CellEndpoint := screenA148300Rows07552_07584++screenA148300Rows07584_07616
theorem screenA148300Block07552_07616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07552 screenA148300Boundary07616 screenA148300Rows07552_07616 :=
  screenA148300Block07552_07584.append screenA148300Block07584_07616

def screenA148300Rows07616_07680 : List CellEndpoint := screenA148300Rows07616_07648++screenA148300Rows07648_07680
theorem screenA148300Block07616_07680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07616 screenA148300Boundary07680 screenA148300Rows07616_07680 :=
  screenA148300Block07616_07648.append screenA148300Block07648_07680

def screenA148300Rows07552_07680 : List CellEndpoint := screenA148300Rows07552_07616++screenA148300Rows07616_07680
theorem screenA148300Block07552_07680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07552 screenA148300Boundary07680 screenA148300Rows07552_07680 :=
  screenA148300Block07552_07616.append screenA148300Block07616_07680

def screenA148300Rows07424_07680 : List CellEndpoint := screenA148300Rows07424_07552++screenA148300Rows07552_07680
theorem screenA148300Block07424_07680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07424 screenA148300Boundary07680 screenA148300Rows07424_07680 :=
  screenA148300Block07424_07552.append screenA148300Block07552_07680

def screenA148300Rows07168_07680 : List CellEndpoint := screenA148300Rows07168_07424++screenA148300Rows07424_07680
theorem screenA148300Block07168_07680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary07680 screenA148300Rows07168_07680 :=
  screenA148300Block07168_07424.append screenA148300Block07424_07680

end V8.RealModel.ScreenGrid
