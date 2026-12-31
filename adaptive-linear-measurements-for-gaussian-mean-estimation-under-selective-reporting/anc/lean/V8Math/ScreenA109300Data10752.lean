import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows10752_10784 : List CellEndpoint := [
  ⟨3245025,3549969⟩,
  ⟨3244970,3549920⟩,
  ⟨3244915,3549871⟩,
  ⟨3244861,3549822⟩,
  ⟨3244806,3549773⟩,
  ⟨3244752,3549724⟩,
  ⟨3244697,3549676⟩,
  ⟨3244643,3549627⟩,
  ⟨3244588,3549578⟩,
  ⟨3244534,3549529⟩,
  ⟨3244479,3549480⟩,
  ⟨3244425,3549431⟩,
  ⟨3244370,3549382⟩,
  ⟨3244316,3549333⟩,
  ⟨3244261,3549284⟩,
  ⟨3244206,3549235⟩,
  ⟨3244152,3549186⟩,
  ⟨3244097,3549137⟩,
  ⟨3244043,3549088⟩,
  ⟨3243989,3549040⟩,
  ⟨3243934,3548991⟩,
  ⟨3243880,3548942⟩,
  ⟨3243825,3548893⟩,
  ⟨3243771,3548844⟩,
  ⟨3243716,3548795⟩,
  ⟨3243662,3548746⟩,
  ⟨3243607,3548697⟩,
  ⟨3243553,3548649⟩,
  ⟨3243498,3548600⟩,
  ⟨3243444,3548551⟩,
  ⟨3243389,3548502⟩,
  ⟨3243335,3548453⟩
]

theorem screenA109300Block10752_10784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10752 screenA109300Boundary10784 screenA109300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10752 screenA109300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10784_10816 : List CellEndpoint := [
  ⟨3243281,3548404⟩,
  ⟨3243226,3548355⟩,
  ⟨3243172,3548307⟩,
  ⟨3243117,3548258⟩,
  ⟨3243063,3548209⟩,
  ⟨3243008,3548160⟩,
  ⟨3242954,3548111⟩,
  ⟨3242900,3548062⟩,
  ⟨3242845,3548014⟩,
  ⟨3242791,3547965⟩,
  ⟨3242736,3547916⟩,
  ⟨3242682,3547867⟩,
  ⟨3242628,3547818⟩,
  ⟨3242573,3547770⟩,
  ⟨3242519,3547721⟩,
  ⟨3242464,3547672⟩,
  ⟨3242410,3547623⟩,
  ⟨3242356,3547575⟩,
  ⟨3242301,3547526⟩,
  ⟨3242247,3547477⟩,
  ⟨3242193,3547428⟩,
  ⟨3242138,3547379⟩,
  ⟨3242084,3547331⟩,
  ⟨3242030,3547282⟩,
  ⟨3241975,3547233⟩,
  ⟨3241921,3547184⟩,
  ⟨3241867,3547136⟩,
  ⟨3241812,3547087⟩,
  ⟨3241758,3547038⟩,
  ⟨3241704,3546990⟩,
  ⟨3241649,3546941⟩,
  ⟨3241595,3546892⟩
]

theorem screenA109300Block10784_10816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10784 screenA109300Boundary10816 screenA109300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10784 screenA109300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10816_10848 : List CellEndpoint := [
  ⟨3241541,3546843⟩,
  ⟨3241486,3546795⟩,
  ⟨3241432,3546746⟩,
  ⟨3241378,3546697⟩,
  ⟨3241323,3546648⟩,
  ⟨3241269,3546600⟩,
  ⟨3241215,3546551⟩,
  ⟨3241161,3546502⟩,
  ⟨3241106,3546454⟩,
  ⟨3241052,3546405⟩,
  ⟨3240998,3546356⟩,
  ⟨3240943,3546308⟩,
  ⟨3240889,3546259⟩,
  ⟨3240835,3546210⟩,
  ⟨3240781,3546162⟩,
  ⟨3240726,3546113⟩,
  ⟨3240672,3546064⟩,
  ⟨3240618,3546016⟩,
  ⟨3240564,3545967⟩,
  ⟨3240509,3545918⟩,
  ⟨3240455,3545870⟩,
  ⟨3240401,3545821⟩,
  ⟨3240347,3545773⟩,
  ⟨3240292,3545724⟩,
  ⟨3240238,3545675⟩,
  ⟨3240184,3545627⟩,
  ⟨3240130,3545578⟩,
  ⟨3240075,3545529⟩,
  ⟨3240021,3545481⟩,
  ⟨3239967,3545432⟩,
  ⟨3239913,3545384⟩,
  ⟨3239859,3545335⟩
]

theorem screenA109300Block10816_10848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10816 screenA109300Boundary10848 screenA109300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10816 screenA109300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10848_10880 : List CellEndpoint := [
  ⟨3239804,3545286⟩,
  ⟨3239750,3545238⟩,
  ⟨3239696,3545189⟩,
  ⟨3239642,3545141⟩,
  ⟨3239588,3545092⟩,
  ⟨3239534,3545043⟩,
  ⟨3239479,3544995⟩,
  ⟨3239425,3544946⟩,
  ⟨3239371,3544898⟩,
  ⟨3239317,3544849⟩,
  ⟨3239263,3544801⟩,
  ⟨3239209,3544752⟩,
  ⟨3239154,3544704⟩,
  ⟨3239100,3544655⟩,
  ⟨3239046,3544606⟩,
  ⟨3238992,3544558⟩,
  ⟨3238938,3544509⟩,
  ⟨3238884,3544461⟩,
  ⟨3238830,3544412⟩,
  ⟨3238775,3544364⟩,
  ⟨3238721,3544315⟩,
  ⟨3238667,3544267⟩,
  ⟨3238613,3544218⟩,
  ⟨3238559,3544170⟩,
  ⟨3238505,3544121⟩,
  ⟨3238451,3544073⟩,
  ⟨3238397,3544024⟩,
  ⟨3238343,3543976⟩,
  ⟨3238289,3543927⟩,
  ⟨3238234,3543879⟩,
  ⟨3238180,3543830⟩,
  ⟨3238126,3543782⟩
]

theorem screenA109300Block10848_10880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10848 screenA109300Boundary10880 screenA109300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10848 screenA109300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10880_10912 : List CellEndpoint := [
  ⟨3238072,3543733⟩,
  ⟨3238018,3543685⟩,
  ⟨3237964,3543636⟩,
  ⟨3237910,3543588⟩,
  ⟨3237856,3543540⟩,
  ⟨3237802,3543491⟩,
  ⟨3237748,3543443⟩,
  ⟨3237694,3543394⟩,
  ⟨3237640,3543346⟩,
  ⟨3237586,3543297⟩,
  ⟨3237532,3543249⟩,
  ⟨3237478,3543200⟩,
  ⟨3237424,3543152⟩,
  ⟨3237370,3543104⟩,
  ⟨3237316,3543055⟩,
  ⟨3237262,3543007⟩,
  ⟨3237208,3542958⟩,
  ⟨3237154,3542910⟩,
  ⟨3237099,3542862⟩,
  ⟨3237045,3542813⟩,
  ⟨3236991,3542765⟩,
  ⟨3236937,3542716⟩,
  ⟨3236883,3542668⟩,
  ⟨3236830,3542620⟩,
  ⟨3236776,3542571⟩,
  ⟨3236722,3542523⟩,
  ⟨3236668,3542475⟩,
  ⟨3236614,3542426⟩,
  ⟨3236560,3542378⟩,
  ⟨3236506,3542329⟩,
  ⟨3236452,3542281⟩,
  ⟨3236398,3542233⟩
]

theorem screenA109300Block10880_10912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10880 screenA109300Boundary10912 screenA109300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10880 screenA109300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10912_10944 : List CellEndpoint := [
  ⟨3236344,3542184⟩,
  ⟨3236290,3542136⟩,
  ⟨3236236,3542088⟩,
  ⟨3236182,3542039⟩,
  ⟨3236128,3541991⟩,
  ⟨3236074,3541943⟩,
  ⟨3236020,3541894⟩,
  ⟨3235966,3541846⟩,
  ⟨3235912,3541798⟩,
  ⟨3235858,3541749⟩,
  ⟨3235804,3541701⟩,
  ⟨3235751,3541653⟩,
  ⟨3235697,3541605⟩,
  ⟨3235643,3541556⟩,
  ⟨3235589,3541508⟩,
  ⟨3235535,3541460⟩,
  ⟨3235481,3541411⟩,
  ⟨3235427,3541363⟩,
  ⟨3235373,3541315⟩,
  ⟨3235319,3541267⟩,
  ⟨3235265,3541218⟩,
  ⟨3235212,3541170⟩,
  ⟨3235158,3541122⟩,
  ⟨3235104,3541073⟩,
  ⟨3235050,3541025⟩,
  ⟨3234996,3540977⟩,
  ⟨3234942,3540929⟩,
  ⟨3234888,3540880⟩,
  ⟨3234835,3540832⟩,
  ⟨3234781,3540784⟩,
  ⟨3234727,3540736⟩,
  ⟨3234673,3540688⟩
]

theorem screenA109300Block10912_10944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10912 screenA109300Boundary10944 screenA109300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10912 screenA109300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10944_10976 : List CellEndpoint := [
  ⟨3234619,3540639⟩,
  ⟨3234565,3540591⟩,
  ⟨3234512,3540543⟩,
  ⟨3234458,3540495⟩,
  ⟨3234404,3540446⟩,
  ⟨3234350,3540398⟩,
  ⟨3234296,3540350⟩,
  ⟨3234242,3540302⟩,
  ⟨3234189,3540254⟩,
  ⟨3234135,3540205⟩,
  ⟨3234081,3540157⟩,
  ⟨3234027,3540109⟩,
  ⟨3233973,3540061⟩,
  ⟨3233920,3540013⟩,
  ⟨3233866,3539965⟩,
  ⟨3233812,3539916⟩,
  ⟨3233758,3539868⟩,
  ⟨3233705,3539820⟩,
  ⟨3233651,3539772⟩,
  ⟨3233597,3539724⟩,
  ⟨3233543,3539676⟩,
  ⟨3233490,3539628⟩,
  ⟨3233436,3539579⟩,
  ⟨3233382,3539531⟩,
  ⟨3233328,3539483⟩,
  ⟨3233275,3539435⟩,
  ⟨3233221,3539387⟩,
  ⟨3233167,3539339⟩,
  ⟨3233113,3539291⟩,
  ⟨3233060,3539243⟩,
  ⟨3233006,3539194⟩,
  ⟨3232952,3539146⟩
]

theorem screenA109300Block10944_10976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10944 screenA109300Boundary10976 screenA109300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10944 screenA109300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10976_11008 : List CellEndpoint := [
  ⟨3232898,3539098⟩,
  ⟨3232845,3539050⟩,
  ⟨3232791,3539002⟩,
  ⟨3232737,3538954⟩,
  ⟨3232684,3538906⟩,
  ⟨3232630,3538858⟩,
  ⟨3232576,3538810⟩,
  ⟨3232523,3538762⟩,
  ⟨3232469,3538714⟩,
  ⟨3232415,3538665⟩,
  ⟨3232362,3538617⟩,
  ⟨3232308,3538569⟩,
  ⟨3232254,3538521⟩,
  ⟨3232201,3538473⟩,
  ⟨3232147,3538425⟩,
  ⟨3232093,3538377⟩,
  ⟨3232040,3538329⟩,
  ⟨3231986,3538281⟩,
  ⟨3231932,3538233⟩,
  ⟨3231879,3538185⟩,
  ⟨3231825,3538137⟩,
  ⟨3231771,3538089⟩,
  ⟨3231718,3538041⟩,
  ⟨3231664,3537993⟩,
  ⟨3231611,3537945⟩,
  ⟨3231557,3537897⟩,
  ⟨3231503,3537849⟩,
  ⟨3231450,3537801⟩,
  ⟨3231396,3537753⟩,
  ⟨3231342,3537705⟩,
  ⟨3231289,3537657⟩,
  ⟨3231235,3537609⟩
]

theorem screenA109300Block10976_11008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10976 screenA109300Boundary11008 screenA109300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10976 screenA109300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11008_11040 : List CellEndpoint := [
  ⟨3231182,3537561⟩,
  ⟨3231128,3537513⟩,
  ⟨3231074,3537465⟩,
  ⟨3231021,3537417⟩,
  ⟨3230967,3537369⟩,
  ⟨3230914,3537321⟩,
  ⟨3230860,3537273⟩,
  ⟨3230807,3537225⟩,
  ⟨3230753,3537177⟩,
  ⟨3230699,3537129⟩,
  ⟨3230646,3537081⟩,
  ⟨3230592,3537033⟩,
  ⟨3230539,3536985⟩,
  ⟨3230485,3536938⟩,
  ⟨3230432,3536890⟩,
  ⟨3230378,3536842⟩,
  ⟨3230324,3536794⟩,
  ⟨3230271,3536746⟩,
  ⟨3230217,3536698⟩,
  ⟨3230164,3536650⟩,
  ⟨3230110,3536602⟩,
  ⟨3230057,3536554⟩,
  ⟨3230003,3536506⟩,
  ⟨3229950,3536458⟩,
  ⟨3229896,3536411⟩,
  ⟨3229843,3536363⟩,
  ⟨3229789,3536315⟩,
  ⟨3229736,3536267⟩,
  ⟨3229682,3536219⟩,
  ⟨3229629,3536171⟩,
  ⟨3229575,3536123⟩,
  ⟨3229522,3536075⟩
]

theorem screenA109300Block11008_11040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11008 screenA109300Boundary11040 screenA109300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11008 screenA109300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11040_11072 : List CellEndpoint := [
  ⟨3229468,3536028⟩,
  ⟨3229415,3535980⟩,
  ⟨3229361,3535932⟩,
  ⟨3229308,3535884⟩,
  ⟨3229254,3535836⟩,
  ⟨3229201,3535788⟩,
  ⟨3229148,3535740⟩,
  ⟨3229094,3535693⟩,
  ⟨3229041,3535645⟩,
  ⟨3228987,3535597⟩,
  ⟨3228934,3535549⟩,
  ⟨3228880,3535501⟩,
  ⟨3228827,3535454⟩,
  ⟨3228773,3535406⟩,
  ⟨3228720,3535358⟩,
  ⟨3228667,3535310⟩,
  ⟨3228613,3535262⟩,
  ⟨3228560,3535215⟩,
  ⟨3228506,3535167⟩,
  ⟨3228453,3535119⟩,
  ⟨3228399,3535071⟩,
  ⟨3228346,3535023⟩,
  ⟨3228293,3534976⟩,
  ⟨3228239,3534928⟩,
  ⟨3228186,3534880⟩,
  ⟨3228132,3534832⟩,
  ⟨3228079,3534785⟩,
  ⟨3228026,3534737⟩,
  ⟨3227972,3534689⟩,
  ⟨3227919,3534641⟩,
  ⟨3227866,3534594⟩,
  ⟨3227812,3534546⟩
]

theorem screenA109300Block11040_11072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11040 screenA109300Boundary11072 screenA109300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11040 screenA109300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11072_11104 : List CellEndpoint := [
  ⟨3227759,3534498⟩,
  ⟨3227705,3534450⟩,
  ⟨3227652,3534403⟩,
  ⟨3227599,3534355⟩,
  ⟨3227545,3534307⟩,
  ⟨3227492,3534259⟩,
  ⟨3227439,3534212⟩,
  ⟨3227385,3534164⟩,
  ⟨3227332,3534116⟩,
  ⟨3227279,3534069⟩,
  ⟨3227225,3534021⟩,
  ⟨3227172,3533973⟩,
  ⟨3227119,3533925⟩,
  ⟨3227065,3533878⟩,
  ⟨3227012,3533830⟩,
  ⟨3226959,3533782⟩,
  ⟨3226906,3533735⟩,
  ⟨3226852,3533687⟩,
  ⟨3226799,3533639⟩,
  ⟨3226746,3533592⟩,
  ⟨3226692,3533544⟩,
  ⟨3226639,3533496⟩,
  ⟨3226586,3533449⟩,
  ⟨3226533,3533401⟩,
  ⟨3226479,3533353⟩,
  ⟨3226426,3533306⟩,
  ⟨3226373,3533258⟩,
  ⟨3226319,3533210⟩,
  ⟨3226266,3533163⟩,
  ⟨3226213,3533115⟩,
  ⟨3226160,3533068⟩,
  ⟨3226106,3533020⟩
]

theorem screenA109300Block11072_11104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11072 screenA109300Boundary11104 screenA109300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11072 screenA109300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11104_11136 : List CellEndpoint := [
  ⟨3226053,3532972⟩,
  ⟨3226000,3532925⟩,
  ⟨3225947,3532877⟩,
  ⟨3225893,3532830⟩,
  ⟨3225840,3532782⟩,
  ⟨3225787,3532734⟩,
  ⟨3225734,3532687⟩,
  ⟨3225681,3532639⟩,
  ⟨3225627,3532592⟩,
  ⟨3225574,3532544⟩,
  ⟨3225521,3532496⟩,
  ⟨3225468,3532449⟩,
  ⟨3225414,3532401⟩,
  ⟨3225361,3532354⟩,
  ⟨3225308,3532306⟩,
  ⟨3225255,3532259⟩,
  ⟨3225202,3532211⟩,
  ⟨3225149,3532163⟩,
  ⟨3225095,3532116⟩,
  ⟨3225042,3532068⟩,
  ⟨3224989,3532021⟩,
  ⟨3224936,3531973⟩,
  ⟨3224883,3531926⟩,
  ⟨3224830,3531878⟩,
  ⟨3224776,3531831⟩,
  ⟨3224723,3531783⟩,
  ⟨3224670,3531736⟩,
  ⟨3224617,3531688⟩,
  ⟨3224564,3531641⟩,
  ⟨3224511,3531593⟩,
  ⟨3224457,3531545⟩,
  ⟨3224404,3531498⟩
]

theorem screenA109300Block11104_11136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11104 screenA109300Boundary11136 screenA109300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11104 screenA109300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11136_11168 : List CellEndpoint := [
  ⟨3224351,3531450⟩,
  ⟨3224298,3531403⟩,
  ⟨3224245,3531355⟩,
  ⟨3224192,3531308⟩,
  ⟨3224139,3531261⟩,
  ⟨3224086,3531213⟩,
  ⟨3224032,3531166⟩,
  ⟨3223979,3531118⟩,
  ⟨3223926,3531071⟩,
  ⟨3223873,3531023⟩,
  ⟨3223820,3530976⟩,
  ⟨3223767,3530928⟩,
  ⟨3223714,3530881⟩,
  ⟨3223661,3530833⟩,
  ⟨3223608,3530786⟩,
  ⟨3223555,3530738⟩,
  ⟨3223502,3530691⟩,
  ⟨3223449,3530644⟩,
  ⟨3223395,3530596⟩,
  ⟨3223342,3530549⟩,
  ⟨3223289,3530501⟩,
  ⟨3223236,3530454⟩,
  ⟨3223183,3530406⟩,
  ⟨3223130,3530359⟩,
  ⟨3223077,3530312⟩,
  ⟨3223024,3530264⟩,
  ⟨3222971,3530217⟩,
  ⟨3222918,3530169⟩,
  ⟨3222865,3530122⟩,
  ⟨3222812,3530075⟩,
  ⟨3222759,3530027⟩,
  ⟨3222706,3529980⟩
]

theorem screenA109300Block11136_11168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11136 screenA109300Boundary11168 screenA109300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11136 screenA109300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11168_11200 : List CellEndpoint := [
  ⟨3222653,3529932⟩,
  ⟨3222600,3529885⟩,
  ⟨3222547,3529838⟩,
  ⟨3222494,3529790⟩,
  ⟨3222441,3529743⟩,
  ⟨3222388,3529696⟩,
  ⟨3222335,3529648⟩,
  ⟨3222282,3529601⟩,
  ⟨3222229,3529553⟩,
  ⟨3222176,3529506⟩,
  ⟨3222123,3529459⟩,
  ⟨3222070,3529411⟩,
  ⟨3222017,3529364⟩,
  ⟨3221964,3529317⟩,
  ⟨3221911,3529269⟩,
  ⟨3221858,3529222⟩,
  ⟨3221805,3529175⟩,
  ⟨3221752,3529127⟩,
  ⟨3221699,3529080⟩,
  ⟨3221646,3529033⟩,
  ⟨3221593,3528986⟩,
  ⟨3221540,3528938⟩,
  ⟨3221487,3528891⟩,
  ⟨3221434,3528844⟩,
  ⟨3221382,3528796⟩,
  ⟨3221329,3528749⟩,
  ⟨3221276,3528702⟩,
  ⟨3221223,3528654⟩,
  ⟨3221170,3528607⟩,
  ⟨3221117,3528560⟩,
  ⟨3221064,3528513⟩,
  ⟨3221011,3528465⟩
]

theorem screenA109300Block11168_11200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11168 screenA109300Boundary11200 screenA109300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11168 screenA109300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11200_11232 : List CellEndpoint := [
  ⟨3220958,3528418⟩,
  ⟨3220905,3528371⟩,
  ⟨3220852,3528324⟩,
  ⟨3220799,3528276⟩,
  ⟨3220747,3528229⟩,
  ⟨3220694,3528182⟩,
  ⟨3220641,3528135⟩,
  ⟨3220588,3528087⟩,
  ⟨3220535,3528040⟩,
  ⟨3220482,3527993⟩,
  ⟨3220429,3527946⟩,
  ⟨3220376,3527898⟩,
  ⟨3220324,3527851⟩,
  ⟨3220271,3527804⟩,
  ⟨3220218,3527757⟩,
  ⟨3220165,3527710⟩,
  ⟨3220112,3527662⟩,
  ⟨3220059,3527615⟩,
  ⟨3220006,3527568⟩,
  ⟨3219954,3527521⟩,
  ⟨3219901,3527474⟩,
  ⟨3219848,3527426⟩,
  ⟨3219795,3527379⟩,
  ⟨3219742,3527332⟩,
  ⟨3219689,3527285⟩,
  ⟨3219637,3527238⟩,
  ⟨3219584,3527190⟩,
  ⟨3219531,3527143⟩,
  ⟨3219478,3527096⟩,
  ⟨3219425,3527049⟩,
  ⟨3219373,3527002⟩,
  ⟨3219320,3526955⟩
]

theorem screenA109300Block11200_11232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11200 screenA109300Boundary11232 screenA109300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11200 screenA109300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11232_11264 : List CellEndpoint := [
  ⟨3219267,3526908⟩,
  ⟨3219214,3526860⟩,
  ⟨3219162,3526813⟩,
  ⟨3219109,3526766⟩,
  ⟨3219056,3526719⟩,
  ⟨3219003,3526672⟩,
  ⟨3218950,3526625⟩,
  ⟨3218898,3526578⟩,
  ⟨3218845,3526530⟩,
  ⟨3218792,3526483⟩,
  ⟨3218739,3526436⟩,
  ⟨3218687,3526389⟩,
  ⟨3218634,3526342⟩,
  ⟨3218581,3526295⟩,
  ⟨3218528,3526248⟩,
  ⟨3218476,3526201⟩,
  ⟨3218423,3526154⟩,
  ⟨3218370,3526107⟩,
  ⟨3218318,3526059⟩,
  ⟨3218265,3526012⟩,
  ⟨3218212,3525965⟩,
  ⟨3218159,3525918⟩,
  ⟨3218107,3525871⟩,
  ⟨3218054,3525824⟩,
  ⟨3218001,3525777⟩,
  ⟨3217949,3525730⟩,
  ⟨3217896,3525683⟩,
  ⟨3217843,3525636⟩,
  ⟨3217791,3525589⟩,
  ⟨3217738,3525542⟩,
  ⟨3217685,3525495⟩,
  ⟨3217632,3525448⟩
]

theorem screenA109300Block11232_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11232 screenA109300Boundary11264 screenA109300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11232 screenA109300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10752_10816 : List CellEndpoint := screenA109300Rows10752_10784++screenA109300Rows10784_10816
theorem screenA109300Block10752_10816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10752 screenA109300Boundary10816 screenA109300Rows10752_10816 :=
  screenA109300Block10752_10784.append screenA109300Block10784_10816

def screenA109300Rows10816_10880 : List CellEndpoint := screenA109300Rows10816_10848++screenA109300Rows10848_10880
theorem screenA109300Block10816_10880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10816 screenA109300Boundary10880 screenA109300Rows10816_10880 :=
  screenA109300Block10816_10848.append screenA109300Block10848_10880

def screenA109300Rows10752_10880 : List CellEndpoint := screenA109300Rows10752_10816++screenA109300Rows10816_10880
theorem screenA109300Block10752_10880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10752 screenA109300Boundary10880 screenA109300Rows10752_10880 :=
  screenA109300Block10752_10816.append screenA109300Block10816_10880

def screenA109300Rows10880_10944 : List CellEndpoint := screenA109300Rows10880_10912++screenA109300Rows10912_10944
theorem screenA109300Block10880_10944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10880 screenA109300Boundary10944 screenA109300Rows10880_10944 :=
  screenA109300Block10880_10912.append screenA109300Block10912_10944

def screenA109300Rows10944_11008 : List CellEndpoint := screenA109300Rows10944_10976++screenA109300Rows10976_11008
theorem screenA109300Block10944_11008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10944 screenA109300Boundary11008 screenA109300Rows10944_11008 :=
  screenA109300Block10944_10976.append screenA109300Block10976_11008

def screenA109300Rows10880_11008 : List CellEndpoint := screenA109300Rows10880_10944++screenA109300Rows10944_11008
theorem screenA109300Block10880_11008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10880 screenA109300Boundary11008 screenA109300Rows10880_11008 :=
  screenA109300Block10880_10944.append screenA109300Block10944_11008

def screenA109300Rows10752_11008 : List CellEndpoint := screenA109300Rows10752_10880++screenA109300Rows10880_11008
theorem screenA109300Block10752_11008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10752 screenA109300Boundary11008 screenA109300Rows10752_11008 :=
  screenA109300Block10752_10880.append screenA109300Block10880_11008

def screenA109300Rows11008_11072 : List CellEndpoint := screenA109300Rows11008_11040++screenA109300Rows11040_11072
theorem screenA109300Block11008_11072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11008 screenA109300Boundary11072 screenA109300Rows11008_11072 :=
  screenA109300Block11008_11040.append screenA109300Block11040_11072

def screenA109300Rows11072_11136 : List CellEndpoint := screenA109300Rows11072_11104++screenA109300Rows11104_11136
theorem screenA109300Block11072_11136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11072 screenA109300Boundary11136 screenA109300Rows11072_11136 :=
  screenA109300Block11072_11104.append screenA109300Block11104_11136

def screenA109300Rows11008_11136 : List CellEndpoint := screenA109300Rows11008_11072++screenA109300Rows11072_11136
theorem screenA109300Block11008_11136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11008 screenA109300Boundary11136 screenA109300Rows11008_11136 :=
  screenA109300Block11008_11072.append screenA109300Block11072_11136

def screenA109300Rows11136_11200 : List CellEndpoint := screenA109300Rows11136_11168++screenA109300Rows11168_11200
theorem screenA109300Block11136_11200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11136 screenA109300Boundary11200 screenA109300Rows11136_11200 :=
  screenA109300Block11136_11168.append screenA109300Block11168_11200

def screenA109300Rows11200_11264 : List CellEndpoint := screenA109300Rows11200_11232++screenA109300Rows11232_11264
theorem screenA109300Block11200_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11200 screenA109300Boundary11264 screenA109300Rows11200_11264 :=
  screenA109300Block11200_11232.append screenA109300Block11232_11264

def screenA109300Rows11136_11264 : List CellEndpoint := screenA109300Rows11136_11200++screenA109300Rows11200_11264
theorem screenA109300Block11136_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11136 screenA109300Boundary11264 screenA109300Rows11136_11264 :=
  screenA109300Block11136_11200.append screenA109300Block11200_11264

def screenA109300Rows11008_11264 : List CellEndpoint := screenA109300Rows11008_11136++screenA109300Rows11136_11264
theorem screenA109300Block11008_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11008 screenA109300Boundary11264 screenA109300Rows11008_11264 :=
  screenA109300Block11008_11136.append screenA109300Block11136_11264

def screenA109300Rows10752_11264 : List CellEndpoint := screenA109300Rows10752_11008++screenA109300Rows11008_11264
theorem screenA109300Block10752_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10752 screenA109300Boundary11264 screenA109300Rows10752_11264 :=
  screenA109300Block10752_11008.append screenA109300Block11008_11264

end V8.RealModel.ScreenGrid
