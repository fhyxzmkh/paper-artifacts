import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows09728_09760 : List CellEndpoint := [
  ⟨3344349,3640823⟩,
  ⟨3344290,3640770⟩,
  ⟨3344232,3640717⟩,
  ⟨3344174,3640664⟩,
  ⟨3344115,3640612⟩,
  ⟨3344057,3640559⟩,
  ⟨3343999,3640506⟩,
  ⟨3343940,3640453⟩,
  ⟨3343882,3640400⟩,
  ⟨3343824,3640347⟩,
  ⟨3343766,3640294⟩,
  ⟨3343707,3640241⟩,
  ⟨3343649,3640188⟩,
  ⟨3343591,3640136⟩,
  ⟨3343532,3640083⟩,
  ⟨3343474,3640030⟩,
  ⟨3343416,3639977⟩,
  ⟨3343358,3639924⟩,
  ⟨3343299,3639871⟩,
  ⟨3343241,3639818⟩,
  ⟨3343183,3639766⟩,
  ⟨3343125,3639713⟩,
  ⟨3343066,3639660⟩,
  ⟨3343008,3639607⟩,
  ⟨3342950,3639554⟩,
  ⟨3342892,3639502⟩,
  ⟨3342833,3639449⟩,
  ⟨3342775,3639396⟩,
  ⟨3342717,3639343⟩,
  ⟨3342659,3639290⟩,
  ⟨3342601,3639238⟩,
  ⟨3342542,3639185⟩
]

theorem screenA125000Block09728_09760 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09728 screenA125000Boundary09760 screenA125000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9728 screenA125000Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09760_09792 : List CellEndpoint := [
  ⟨3342484,3639132⟩,
  ⟨3342426,3639079⟩,
  ⟨3342368,3639026⟩,
  ⟨3342310,3638974⟩,
  ⟨3342251,3638921⟩,
  ⟨3342193,3638868⟩,
  ⟨3342135,3638815⟩,
  ⟨3342077,3638763⟩,
  ⟨3342019,3638710⟩,
  ⟨3341961,3638657⟩,
  ⟨3341902,3638604⟩,
  ⟨3341844,3638552⟩,
  ⟨3341786,3638499⟩,
  ⟨3341728,3638446⟩,
  ⟨3341670,3638394⟩,
  ⟨3341612,3638341⟩,
  ⟨3341554,3638288⟩,
  ⟨3341495,3638236⟩,
  ⟨3341437,3638183⟩,
  ⟨3341379,3638130⟩,
  ⟨3341321,3638077⟩,
  ⟨3341263,3638025⟩,
  ⟨3341205,3637972⟩,
  ⟨3341147,3637919⟩,
  ⟨3341089,3637867⟩,
  ⟨3341031,3637814⟩,
  ⟨3340973,3637761⟩,
  ⟨3340915,3637709⟩,
  ⟨3340856,3637656⟩,
  ⟨3340798,3637604⟩,
  ⟨3340740,3637551⟩,
  ⟨3340682,3637498⟩
]

theorem screenA125000Block09760_09792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09760 screenA125000Boundary09792 screenA125000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9760 screenA125000Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09792_09824 : List CellEndpoint := [
  ⟨3340624,3637446⟩,
  ⟨3340566,3637393⟩,
  ⟨3340508,3637340⟩,
  ⟨3340450,3637288⟩,
  ⟨3340392,3637235⟩,
  ⟨3340334,3637183⟩,
  ⟨3340276,3637130⟩,
  ⟨3340218,3637077⟩,
  ⟨3340160,3637025⟩,
  ⟨3340102,3636972⟩,
  ⟨3340044,3636920⟩,
  ⟨3339986,3636867⟩,
  ⟨3339928,3636814⟩,
  ⟨3339870,3636762⟩,
  ⟨3339812,3636709⟩,
  ⟨3339754,3636657⟩,
  ⟨3339696,3636604⟩,
  ⟨3339638,3636552⟩,
  ⟨3339580,3636499⟩,
  ⟨3339522,3636447⟩,
  ⟨3339464,3636394⟩,
  ⟨3339406,3636342⟩,
  ⟨3339348,3636289⟩,
  ⟨3339290,3636236⟩,
  ⟨3339232,3636184⟩,
  ⟨3339174,3636131⟩,
  ⟨3339116,3636079⟩,
  ⟨3339058,3636026⟩,
  ⟨3339000,3635974⟩,
  ⟨3338943,3635921⟩,
  ⟨3338885,3635869⟩,
  ⟨3338827,3635816⟩
]

theorem screenA125000Block09792_09824 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09792 screenA125000Boundary09824 screenA125000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9792 screenA125000Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09824_09856 : List CellEndpoint := [
  ⟨3338769,3635764⟩,
  ⟨3338711,3635712⟩,
  ⟨3338653,3635659⟩,
  ⟨3338595,3635607⟩,
  ⟨3338537,3635554⟩,
  ⟨3338479,3635502⟩,
  ⟨3338422,3635449⟩,
  ⟨3338364,3635397⟩,
  ⟨3338306,3635344⟩,
  ⟨3338248,3635292⟩,
  ⟨3338190,3635240⟩,
  ⟨3338132,3635187⟩,
  ⟨3338074,3635135⟩,
  ⟨3338017,3635082⟩,
  ⟨3337959,3635030⟩,
  ⟨3337901,3634977⟩,
  ⟨3337843,3634925⟩,
  ⟨3337785,3634873⟩,
  ⟨3337727,3634820⟩,
  ⟨3337670,3634768⟩,
  ⟨3337612,3634715⟩,
  ⟨3337554,3634663⟩,
  ⟨3337496,3634611⟩,
  ⟨3337438,3634558⟩,
  ⟨3337381,3634506⟩,
  ⟨3337323,3634454⟩,
  ⟨3337265,3634401⟩,
  ⟨3337207,3634349⟩,
  ⟨3337149,3634297⟩,
  ⟨3337092,3634244⟩,
  ⟨3337034,3634192⟩,
  ⟨3336976,3634140⟩
]

theorem screenA125000Block09824_09856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09824 screenA125000Boundary09856 screenA125000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9824 screenA125000Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09856_09888 : List CellEndpoint := [
  ⟨3336918,3634087⟩,
  ⟨3336861,3634035⟩,
  ⟨3336803,3633983⟩,
  ⟨3336745,3633930⟩,
  ⟨3336687,3633878⟩,
  ⟨3336630,3633826⟩,
  ⟨3336572,3633773⟩,
  ⟨3336514,3633721⟩,
  ⟨3336456,3633669⟩,
  ⟨3336399,3633616⟩,
  ⟨3336341,3633564⟩,
  ⟨3336283,3633512⟩,
  ⟨3336226,3633460⟩,
  ⟨3336168,3633407⟩,
  ⟨3336110,3633355⟩,
  ⟨3336053,3633303⟩,
  ⟨3335995,3633251⟩,
  ⟨3335937,3633198⟩,
  ⟨3335879,3633146⟩,
  ⟨3335822,3633094⟩,
  ⟨3335764,3633042⟩,
  ⟨3335706,3632989⟩,
  ⟨3335649,3632937⟩,
  ⟨3335591,3632885⟩,
  ⟨3335534,3632833⟩,
  ⟨3335476,3632781⟩,
  ⟨3335418,3632728⟩,
  ⟨3335361,3632676⟩,
  ⟨3335303,3632624⟩,
  ⟨3335245,3632572⟩,
  ⟨3335188,3632520⟩,
  ⟨3335130,3632467⟩
]

theorem screenA125000Block09856_09888 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09856 screenA125000Boundary09888 screenA125000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9856 screenA125000Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09888_09920 : List CellEndpoint := [
  ⟨3335072,3632415⟩,
  ⟨3335015,3632363⟩,
  ⟨3334957,3632311⟩,
  ⟨3334900,3632259⟩,
  ⟨3334842,3632206⟩,
  ⟨3334785,3632154⟩,
  ⟨3334727,3632102⟩,
  ⟨3334669,3632050⟩,
  ⟨3334612,3631998⟩,
  ⟨3334554,3631946⟩,
  ⟨3334497,3631894⟩,
  ⟨3334439,3631841⟩,
  ⟨3334381,3631789⟩,
  ⟨3334324,3631737⟩,
  ⟨3334266,3631685⟩,
  ⟨3334209,3631633⟩,
  ⟨3334151,3631581⟩,
  ⟨3334094,3631529⟩,
  ⟨3334036,3631477⟩,
  ⟨3333979,3631425⟩,
  ⟨3333921,3631373⟩,
  ⟨3333864,3631320⟩,
  ⟨3333806,3631268⟩,
  ⟨3333749,3631216⟩,
  ⟨3333691,3631164⟩,
  ⟨3333634,3631112⟩,
  ⟨3333576,3631060⟩,
  ⟨3333519,3631008⟩,
  ⟨3333461,3630956⟩,
  ⟨3333404,3630904⟩,
  ⟨3333346,3630852⟩,
  ⟨3333289,3630800⟩
]

theorem screenA125000Block09888_09920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09888 screenA125000Boundary09920 screenA125000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9888 screenA125000Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09920_09952 : List CellEndpoint := [
  ⟨3333231,3630748⟩,
  ⟨3333174,3630696⟩,
  ⟨3333116,3630644⟩,
  ⟨3333059,3630592⟩,
  ⟨3333002,3630540⟩,
  ⟨3332944,3630488⟩,
  ⟨3332887,3630436⟩,
  ⟨3332829,3630384⟩,
  ⟨3332772,3630332⟩,
  ⟨3332714,3630280⟩,
  ⟨3332657,3630228⟩,
  ⟨3332599,3630176⟩,
  ⟨3332542,3630124⟩,
  ⟨3332485,3630072⟩,
  ⟨3332427,3630020⟩,
  ⟨3332370,3629968⟩,
  ⟨3332312,3629916⟩,
  ⟨3332255,3629864⟩,
  ⟨3332198,3629812⟩,
  ⟨3332140,3629760⟩,
  ⟨3332083,3629708⟩,
  ⟨3332026,3629656⟩,
  ⟨3331968,3629604⟩,
  ⟨3331911,3629552⟩,
  ⟨3331853,3629500⟩,
  ⟨3331796,3629448⟩,
  ⟨3331739,3629397⟩,
  ⟨3331681,3629345⟩,
  ⟨3331624,3629293⟩,
  ⟨3331567,3629241⟩,
  ⟨3331509,3629189⟩,
  ⟨3331452,3629137⟩
]

theorem screenA125000Block09920_09952 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09920 screenA125000Boundary09952 screenA125000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9920 screenA125000Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09952_09984 : List CellEndpoint := [
  ⟨3331395,3629085⟩,
  ⟨3331337,3629033⟩,
  ⟨3331280,3628981⟩,
  ⟨3331223,3628930⟩,
  ⟨3331165,3628878⟩,
  ⟨3331108,3628826⟩,
  ⟨3331051,3628774⟩,
  ⟨3330994,3628722⟩,
  ⟨3330936,3628670⟩,
  ⟨3330879,3628618⟩,
  ⟨3330822,3628567⟩,
  ⟨3330764,3628515⟩,
  ⟨3330707,3628463⟩,
  ⟨3330650,3628411⟩,
  ⟨3330593,3628359⟩,
  ⟨3330535,3628307⟩,
  ⟨3330478,3628256⟩,
  ⟨3330421,3628204⟩,
  ⟨3330364,3628152⟩,
  ⟨3330306,3628100⟩,
  ⟨3330249,3628048⟩,
  ⟨3330192,3627997⟩,
  ⟨3330135,3627945⟩,
  ⟨3330077,3627893⟩,
  ⟨3330020,3627841⟩,
  ⟨3329963,3627790⟩,
  ⟨3329906,3627738⟩,
  ⟨3329849,3627686⟩,
  ⟨3329791,3627634⟩,
  ⟨3329734,3627582⟩,
  ⟨3329677,3627531⟩,
  ⟨3329620,3627479⟩
]

theorem screenA125000Block09952_09984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09952 screenA125000Boundary09984 screenA125000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9952 screenA125000Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09984_10016 : List CellEndpoint := [
  ⟨3329563,3627427⟩,
  ⟨3329505,3627375⟩,
  ⟨3329448,3627324⟩,
  ⟨3329391,3627272⟩,
  ⟨3329334,3627220⟩,
  ⟨3329277,3627169⟩,
  ⟨3329220,3627117⟩,
  ⟨3329162,3627065⟩,
  ⟨3329105,3627013⟩,
  ⟨3329048,3626962⟩,
  ⟨3328991,3626910⟩,
  ⟨3328934,3626858⟩,
  ⟨3328877,3626807⟩,
  ⟨3328820,3626755⟩,
  ⟨3328763,3626703⟩,
  ⟨3328705,3626652⟩,
  ⟨3328648,3626600⟩,
  ⟨3328591,3626548⟩,
  ⟨3328534,3626497⟩,
  ⟨3328477,3626445⟩,
  ⟨3328420,3626393⟩,
  ⟨3328363,3626342⟩,
  ⟨3328306,3626290⟩,
  ⟨3328249,3626238⟩,
  ⟨3328192,3626187⟩,
  ⟨3328134,3626135⟩,
  ⟨3328077,3626084⟩,
  ⟨3328020,3626032⟩,
  ⟨3327963,3625980⟩,
  ⟨3327906,3625929⟩,
  ⟨3327849,3625877⟩,
  ⟨3327792,3625825⟩
]

theorem screenA125000Block09984_10016 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09984 screenA125000Boundary10016 screenA125000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9984 screenA125000Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10016_10048 : List CellEndpoint := [
  ⟨3327735,3625774⟩,
  ⟨3327678,3625722⟩,
  ⟨3327621,3625671⟩,
  ⟨3327564,3625619⟩,
  ⟨3327507,3625568⟩,
  ⟨3327450,3625516⟩,
  ⟨3327393,3625464⟩,
  ⟨3327336,3625413⟩,
  ⟨3327279,3625361⟩,
  ⟨3327222,3625310⟩,
  ⟨3327165,3625258⟩,
  ⟨3327108,3625207⟩,
  ⟨3327051,3625155⟩,
  ⟨3326994,3625104⟩,
  ⟨3326937,3625052⟩,
  ⟨3326880,3625000⟩,
  ⟨3326823,3624949⟩,
  ⟨3326766,3624897⟩,
  ⟨3326709,3624846⟩,
  ⟨3326652,3624794⟩,
  ⟨3326595,3624743⟩,
  ⟨3326538,3624691⟩,
  ⟨3326481,3624640⟩,
  ⟨3326424,3624588⟩,
  ⟨3326368,3624537⟩,
  ⟨3326311,3624485⟩,
  ⟨3326254,3624434⟩,
  ⟨3326197,3624382⟩,
  ⟨3326140,3624331⟩,
  ⟨3326083,3624280⟩,
  ⟨3326026,3624228⟩,
  ⟨3325969,3624177⟩
]

theorem screenA125000Block10016_10048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10016 screenA125000Boundary10048 screenA125000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10016 screenA125000Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10048_10080 : List CellEndpoint := [
  ⟨3325912,3624125⟩,
  ⟨3325855,3624074⟩,
  ⟨3325798,3624022⟩,
  ⟨3325742,3623971⟩,
  ⟨3325685,3623919⟩,
  ⟨3325628,3623868⟩,
  ⟨3325571,3623817⟩,
  ⟨3325514,3623765⟩,
  ⟨3325457,3623714⟩,
  ⟨3325400,3623662⟩,
  ⟨3325343,3623611⟩,
  ⟨3325287,3623559⟩,
  ⟨3325230,3623508⟩,
  ⟨3325173,3623457⟩,
  ⟨3325116,3623405⟩,
  ⟨3325059,3623354⟩,
  ⟨3325002,3623303⟩,
  ⟨3324946,3623251⟩,
  ⟨3324889,3623200⟩,
  ⟨3324832,3623148⟩,
  ⟨3324775,3623097⟩,
  ⟨3324718,3623046⟩,
  ⟨3324661,3622994⟩,
  ⟨3324605,3622943⟩,
  ⟨3324548,3622892⟩,
  ⟨3324491,3622840⟩,
  ⟨3324434,3622789⟩,
  ⟨3324378,3622738⟩,
  ⟨3324321,3622686⟩,
  ⟨3324264,3622635⟩,
  ⟨3324207,3622584⟩,
  ⟨3324150,3622532⟩
]

theorem screenA125000Block10048_10080 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10048 screenA125000Boundary10080 screenA125000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10048 screenA125000Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10080_10112 : List CellEndpoint := [
  ⟨3324094,3622481⟩,
  ⟨3324037,3622430⟩,
  ⟨3323980,3622378⟩,
  ⟨3323923,3622327⟩,
  ⟨3323867,3622276⟩,
  ⟨3323810,3622225⟩,
  ⟨3323753,3622173⟩,
  ⟨3323696,3622122⟩,
  ⟨3323640,3622071⟩,
  ⟨3323583,3622019⟩,
  ⟨3323526,3621968⟩,
  ⟨3323470,3621917⟩,
  ⟨3323413,3621866⟩,
  ⟨3323356,3621814⟩,
  ⟨3323299,3621763⟩,
  ⟨3323243,3621712⟩,
  ⟨3323186,3621661⟩,
  ⟨3323129,3621609⟩,
  ⟨3323073,3621558⟩,
  ⟨3323016,3621507⟩,
  ⟨3322959,3621456⟩,
  ⟨3322903,3621405⟩,
  ⟨3322846,3621353⟩,
  ⟨3322789,3621302⟩,
  ⟨3322733,3621251⟩,
  ⟨3322676,3621200⟩,
  ⟨3322619,3621148⟩,
  ⟨3322563,3621097⟩,
  ⟨3322506,3621046⟩,
  ⟨3322450,3620995⟩,
  ⟨3322393,3620944⟩,
  ⟨3322336,3620893⟩
]

theorem screenA125000Block10080_10112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10080 screenA125000Boundary10112 screenA125000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10080 screenA125000Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10112_10144 : List CellEndpoint := [
  ⟨3322280,3620841⟩,
  ⟨3322223,3620790⟩,
  ⟨3322167,3620739⟩,
  ⟨3322110,3620688⟩,
  ⟨3322053,3620637⟩,
  ⟨3321997,3620586⟩,
  ⟨3321940,3620534⟩,
  ⟨3321884,3620483⟩,
  ⟨3321827,3620432⟩,
  ⟨3321770,3620381⟩,
  ⟨3321714,3620330⟩,
  ⟨3321657,3620279⟩,
  ⟨3321601,3620228⟩,
  ⟨3321544,3620177⟩,
  ⟨3321488,3620126⟩,
  ⟨3321431,3620074⟩,
  ⟨3321374,3620023⟩,
  ⟨3321318,3619972⟩,
  ⟨3321261,3619921⟩,
  ⟨3321205,3619870⟩,
  ⟨3321148,3619819⟩,
  ⟨3321092,3619768⟩,
  ⟨3321035,3619717⟩,
  ⟨3320979,3619666⟩,
  ⟨3320922,3619615⟩,
  ⟨3320866,3619564⟩,
  ⟨3320809,3619513⟩,
  ⟨3320753,3619462⟩,
  ⟨3320696,3619410⟩,
  ⟨3320640,3619359⟩,
  ⟨3320583,3619308⟩,
  ⟨3320527,3619257⟩
]

theorem screenA125000Block10112_10144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10112 screenA125000Boundary10144 screenA125000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10112 screenA125000Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10144_10176 : List CellEndpoint := [
  ⟨3320470,3619206⟩,
  ⟨3320414,3619155⟩,
  ⟨3320357,3619104⟩,
  ⟨3320301,3619053⟩,
  ⟨3320244,3619002⟩,
  ⟨3320188,3618951⟩,
  ⟨3320131,3618900⟩,
  ⟨3320075,3618849⟩,
  ⟨3320018,3618798⟩,
  ⟨3319962,3618747⟩,
  ⟨3319906,3618696⟩,
  ⟨3319849,3618645⟩,
  ⟨3319793,3618594⟩,
  ⟨3319736,3618543⟩,
  ⟨3319680,3618492⟩,
  ⟨3319623,3618441⟩,
  ⟨3319567,3618391⟩,
  ⟨3319511,3618340⟩,
  ⟨3319454,3618289⟩,
  ⟨3319398,3618238⟩,
  ⟨3319341,3618187⟩,
  ⟨3319285,3618136⟩,
  ⟨3319229,3618085⟩,
  ⟨3319172,3618034⟩,
  ⟨3319116,3617983⟩,
  ⟨3319059,3617932⟩,
  ⟨3319003,3617881⟩,
  ⟨3318947,3617830⟩,
  ⟨3318890,3617779⟩,
  ⟨3318834,3617728⟩,
  ⟨3318778,3617678⟩,
  ⟨3318721,3617627⟩
]

theorem screenA125000Block10144_10176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10144 screenA125000Boundary10176 screenA125000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10144 screenA125000Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10176_10208 : List CellEndpoint := [
  ⟨3318665,3617576⟩,
  ⟨3318609,3617525⟩,
  ⟨3318552,3617474⟩,
  ⟨3318496,3617423⟩,
  ⟨3318440,3617372⟩,
  ⟨3318383,3617321⟩,
  ⟨3318327,3617271⟩,
  ⟨3318271,3617220⟩,
  ⟨3318214,3617169⟩,
  ⟨3318158,3617118⟩,
  ⟨3318102,3617067⟩,
  ⟨3318045,3617016⟩,
  ⟨3317989,3616965⟩,
  ⟨3317933,3616915⟩,
  ⟨3317877,3616864⟩,
  ⟨3317820,3616813⟩,
  ⟨3317764,3616762⟩,
  ⟨3317708,3616711⟩,
  ⟨3317651,3616661⟩,
  ⟨3317595,3616610⟩,
  ⟨3317539,3616559⟩,
  ⟨3317483,3616508⟩,
  ⟨3317426,3616457⟩,
  ⟨3317370,3616407⟩,
  ⟨3317314,3616356⟩,
  ⟨3317258,3616305⟩,
  ⟨3317202,3616254⟩,
  ⟨3317145,3616203⟩,
  ⟨3317089,3616153⟩,
  ⟨3317033,3616102⟩,
  ⟨3316977,3616051⟩,
  ⟨3316920,3616000⟩
]

theorem screenA125000Block10176_10208 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10176 screenA125000Boundary10208 screenA125000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10176 screenA125000Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10208_10240 : List CellEndpoint := [
  ⟨3316864,3615950⟩,
  ⟨3316808,3615899⟩,
  ⟨3316752,3615848⟩,
  ⟨3316696,3615797⟩,
  ⟨3316639,3615747⟩,
  ⟨3316583,3615696⟩,
  ⟨3316527,3615645⟩,
  ⟨3316471,3615595⟩,
  ⟨3316415,3615544⟩,
  ⟨3316359,3615493⟩,
  ⟨3316302,3615442⟩,
  ⟨3316246,3615392⟩,
  ⟨3316190,3615341⟩,
  ⟨3316134,3615290⟩,
  ⟨3316078,3615240⟩,
  ⟨3316022,3615189⟩,
  ⟨3315966,3615138⟩,
  ⟨3315909,3615088⟩,
  ⟨3315853,3615037⟩,
  ⟨3315797,3614986⟩,
  ⟨3315741,3614936⟩,
  ⟨3315685,3614885⟩,
  ⟨3315629,3614834⟩,
  ⟨3315573,3614784⟩,
  ⟨3315517,3614733⟩,
  ⟨3315460,3614682⟩,
  ⟨3315404,3614632⟩,
  ⟨3315348,3614581⟩,
  ⟨3315292,3614530⟩,
  ⟨3315236,3614480⟩,
  ⟨3315180,3614429⟩,
  ⟨3315124,3614379⟩
]

theorem screenA125000Block10208_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10208 screenA125000Boundary10240 screenA125000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10208 screenA125000Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09728_09792 : List CellEndpoint := screenA125000Rows09728_09760++screenA125000Rows09760_09792
theorem screenA125000Block09728_09792 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09728 screenA125000Boundary09792 screenA125000Rows09728_09792 :=
  screenA125000Block09728_09760.append screenA125000Block09760_09792

def screenA125000Rows09792_09856 : List CellEndpoint := screenA125000Rows09792_09824++screenA125000Rows09824_09856
theorem screenA125000Block09792_09856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09792 screenA125000Boundary09856 screenA125000Rows09792_09856 :=
  screenA125000Block09792_09824.append screenA125000Block09824_09856

def screenA125000Rows09728_09856 : List CellEndpoint := screenA125000Rows09728_09792++screenA125000Rows09792_09856
theorem screenA125000Block09728_09856 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09728 screenA125000Boundary09856 screenA125000Rows09728_09856 :=
  screenA125000Block09728_09792.append screenA125000Block09792_09856

def screenA125000Rows09856_09920 : List CellEndpoint := screenA125000Rows09856_09888++screenA125000Rows09888_09920
theorem screenA125000Block09856_09920 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09856 screenA125000Boundary09920 screenA125000Rows09856_09920 :=
  screenA125000Block09856_09888.append screenA125000Block09888_09920

def screenA125000Rows09920_09984 : List CellEndpoint := screenA125000Rows09920_09952++screenA125000Rows09952_09984
theorem screenA125000Block09920_09984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09920 screenA125000Boundary09984 screenA125000Rows09920_09984 :=
  screenA125000Block09920_09952.append screenA125000Block09952_09984

def screenA125000Rows09856_09984 : List CellEndpoint := screenA125000Rows09856_09920++screenA125000Rows09920_09984
theorem screenA125000Block09856_09984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09856 screenA125000Boundary09984 screenA125000Rows09856_09984 :=
  screenA125000Block09856_09920.append screenA125000Block09920_09984

def screenA125000Rows09728_09984 : List CellEndpoint := screenA125000Rows09728_09856++screenA125000Rows09856_09984
theorem screenA125000Block09728_09984 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09728 screenA125000Boundary09984 screenA125000Rows09728_09984 :=
  screenA125000Block09728_09856.append screenA125000Block09856_09984

def screenA125000Rows09984_10048 : List CellEndpoint := screenA125000Rows09984_10016++screenA125000Rows10016_10048
theorem screenA125000Block09984_10048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09984 screenA125000Boundary10048 screenA125000Rows09984_10048 :=
  screenA125000Block09984_10016.append screenA125000Block10016_10048

def screenA125000Rows10048_10112 : List CellEndpoint := screenA125000Rows10048_10080++screenA125000Rows10080_10112
theorem screenA125000Block10048_10112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10048 screenA125000Boundary10112 screenA125000Rows10048_10112 :=
  screenA125000Block10048_10080.append screenA125000Block10080_10112

def screenA125000Rows09984_10112 : List CellEndpoint := screenA125000Rows09984_10048++screenA125000Rows10048_10112
theorem screenA125000Block09984_10112 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09984 screenA125000Boundary10112 screenA125000Rows09984_10112 :=
  screenA125000Block09984_10048.append screenA125000Block10048_10112

def screenA125000Rows10112_10176 : List CellEndpoint := screenA125000Rows10112_10144++screenA125000Rows10144_10176
theorem screenA125000Block10112_10176 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10112 screenA125000Boundary10176 screenA125000Rows10112_10176 :=
  screenA125000Block10112_10144.append screenA125000Block10144_10176

def screenA125000Rows10176_10240 : List CellEndpoint := screenA125000Rows10176_10208++screenA125000Rows10208_10240
theorem screenA125000Block10176_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10176 screenA125000Boundary10240 screenA125000Rows10176_10240 :=
  screenA125000Block10176_10208.append screenA125000Block10208_10240

def screenA125000Rows10112_10240 : List CellEndpoint := screenA125000Rows10112_10176++screenA125000Rows10176_10240
theorem screenA125000Block10112_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10112 screenA125000Boundary10240 screenA125000Rows10112_10240 :=
  screenA125000Block10112_10176.append screenA125000Block10176_10240

def screenA125000Rows09984_10240 : List CellEndpoint := screenA125000Rows09984_10112++screenA125000Rows10112_10240
theorem screenA125000Block09984_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09984 screenA125000Boundary10240 screenA125000Rows09984_10240 :=
  screenA125000Block09984_10112.append screenA125000Block10112_10240

def screenA125000Rows09728_10240 : List CellEndpoint := screenA125000Rows09728_09984++screenA125000Rows09984_10240
theorem screenA125000Block09728_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09728 screenA125000Boundary10240 screenA125000Rows09728_10240 :=
  screenA125000Block09728_09984.append screenA125000Block09984_10240

end V8.RealModel.ScreenGrid
