import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows12288_12320 : List CellEndpoint := [
  ⟨3368848,3665315⟩,
  ⟨3368802,3665274⟩,
  ⟨3368755,3665232⟩,
  ⟨3368709,3665190⟩,
  ⟨3368663,3665149⟩,
  ⟨3368616,3665107⟩,
  ⟨3368570,3665065⟩,
  ⟨3368524,3665024⟩,
  ⟨3368477,3664982⟩,
  ⟨3368431,3664940⟩,
  ⟨3368385,3664899⟩,
  ⟨3368338,3664857⟩,
  ⟨3368292,3664816⟩,
  ⟨3368246,3664774⟩,
  ⟨3368199,3664732⟩,
  ⟨3368153,3664691⟩,
  ⟨3368107,3664649⟩,
  ⟨3368060,3664608⟩,
  ⟨3368014,3664566⟩,
  ⟨3367968,3664524⟩,
  ⟨3367921,3664483⟩,
  ⟨3367875,3664441⟩,
  ⟨3367829,3664400⟩,
  ⟨3367782,3664358⟩,
  ⟨3367736,3664316⟩,
  ⟨3367690,3664275⟩,
  ⟨3367643,3664233⟩,
  ⟨3367597,3664192⟩,
  ⟨3367551,3664150⟩,
  ⟨3367505,3664109⟩,
  ⟨3367458,3664067⟩,
  ⟨3367412,3664025⟩
]

theorem screenA213700Block12288_12320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary12320 screenA213700Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12288 screenA213700Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12320_12352 : List CellEndpoint := [
  ⟨3367366,3663984⟩,
  ⟨3367319,3663942⟩,
  ⟨3367273,3663901⟩,
  ⟨3367227,3663859⟩,
  ⟨3367181,3663818⟩,
  ⟨3367134,3663776⟩,
  ⟨3367088,3663735⟩,
  ⟨3367042,3663693⟩,
  ⟨3366995,3663651⟩,
  ⟨3366949,3663610⟩,
  ⟨3366903,3663568⟩,
  ⟨3366857,3663527⟩,
  ⟨3366810,3663485⟩,
  ⟨3366764,3663444⟩,
  ⟨3366718,3663402⟩,
  ⟨3366672,3663361⟩,
  ⟨3366625,3663319⟩,
  ⟨3366579,3663278⟩,
  ⟨3366533,3663236⟩,
  ⟨3366487,3663195⟩,
  ⟨3366441,3663153⟩,
  ⟨3366394,3663112⟩,
  ⟨3366348,3663070⟩,
  ⟨3366302,3663029⟩,
  ⟨3366256,3662987⟩,
  ⟨3366209,3662946⟩,
  ⟨3366163,3662904⟩,
  ⟨3366117,3662863⟩,
  ⟨3366071,3662821⟩,
  ⟨3366025,3662780⟩,
  ⟨3365978,3662738⟩,
  ⟨3365932,3662697⟩
]

theorem screenA213700Block12320_12352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12320 screenA213700Boundary12352 screenA213700Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12320 screenA213700Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12352_12384 : List CellEndpoint := [
  ⟨3365886,3662656⟩,
  ⟨3365840,3662614⟩,
  ⟨3365794,3662573⟩,
  ⟨3365747,3662531⟩,
  ⟨3365701,3662490⟩,
  ⟨3365655,3662448⟩,
  ⟨3365609,3662407⟩,
  ⟨3365563,3662365⟩,
  ⟨3365517,3662324⟩,
  ⟨3365470,3662282⟩,
  ⟨3365424,3662241⟩,
  ⟨3365378,3662200⟩,
  ⟨3365332,3662158⟩,
  ⟨3365286,3662117⟩,
  ⟨3365240,3662075⟩,
  ⟨3365193,3662034⟩,
  ⟨3365147,3661993⟩,
  ⟨3365101,3661951⟩,
  ⟨3365055,3661910⟩,
  ⟨3365009,3661868⟩,
  ⟨3364963,3661827⟩,
  ⟨3364917,3661785⟩,
  ⟨3364871,3661744⟩,
  ⟨3364824,3661703⟩,
  ⟨3364778,3661661⟩,
  ⟨3364732,3661620⟩,
  ⟨3364686,3661578⟩,
  ⟨3364640,3661537⟩,
  ⟨3364594,3661496⟩,
  ⟨3364548,3661454⟩,
  ⟨3364502,3661413⟩,
  ⟨3364456,3661372⟩
]

theorem screenA213700Block12352_12384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12352 screenA213700Boundary12384 screenA213700Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12352 screenA213700Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12384_12416 : List CellEndpoint := [
  ⟨3364409,3661330⟩,
  ⟨3364363,3661289⟩,
  ⟨3364317,3661247⟩,
  ⟨3364271,3661206⟩,
  ⟨3364225,3661165⟩,
  ⟨3364179,3661123⟩,
  ⟨3364133,3661082⟩,
  ⟨3364087,3661041⟩,
  ⟨3364041,3660999⟩,
  ⟨3363995,3660958⟩,
  ⟨3363949,3660917⟩,
  ⟨3363903,3660875⟩,
  ⟨3363856,3660834⟩,
  ⟨3363810,3660793⟩,
  ⟨3363764,3660751⟩,
  ⟨3363718,3660710⟩,
  ⟨3363672,3660669⟩,
  ⟨3363626,3660627⟩,
  ⟨3363580,3660586⟩,
  ⟨3363534,3660545⟩,
  ⟨3363488,3660503⟩,
  ⟨3363442,3660462⟩,
  ⟨3363396,3660421⟩,
  ⟨3363350,3660379⟩,
  ⟨3363304,3660338⟩,
  ⟨3363258,3660297⟩,
  ⟨3363212,3660256⟩,
  ⟨3363166,3660214⟩,
  ⟨3363120,3660173⟩,
  ⟨3363074,3660132⟩,
  ⟨3363028,3660090⟩,
  ⟨3362982,3660049⟩
]

theorem screenA213700Block12384_12416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12384 screenA213700Boundary12416 screenA213700Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12384 screenA213700Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12416_12448 : List CellEndpoint := [
  ⟨3362936,3660008⟩,
  ⟨3362890,3659967⟩,
  ⟨3362844,3659925⟩,
  ⟨3362798,3659884⟩,
  ⟨3362752,3659843⟩,
  ⟨3362706,3659802⟩,
  ⟨3362660,3659760⟩,
  ⟨3362614,3659719⟩,
  ⟨3362568,3659678⟩,
  ⟨3362522,3659637⟩,
  ⟨3362476,3659595⟩,
  ⟨3362430,3659554⟩,
  ⟨3362384,3659513⟩,
  ⟨3362338,3659472⟩,
  ⟨3362292,3659430⟩,
  ⟨3362246,3659389⟩,
  ⟨3362200,3659348⟩,
  ⟨3362154,3659307⟩,
  ⟨3362108,3659265⟩,
  ⟨3362062,3659224⟩,
  ⟨3362016,3659183⟩,
  ⟨3361970,3659142⟩,
  ⟨3361925,3659101⟩,
  ⟨3361879,3659059⟩,
  ⟨3361833,3659018⟩,
  ⟨3361787,3658977⟩,
  ⟨3361741,3658936⟩,
  ⟨3361695,3658895⟩,
  ⟨3361649,3658853⟩,
  ⟨3361603,3658812⟩,
  ⟨3361557,3658771⟩,
  ⟨3361511,3658730⟩
]

theorem screenA213700Block12416_12448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12416 screenA213700Boundary12448 screenA213700Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12416 screenA213700Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12448_12480 : List CellEndpoint := [
  ⟨3361465,3658689⟩,
  ⟨3361419,3658647⟩,
  ⟨3361373,3658606⟩,
  ⟨3361328,3658565⟩,
  ⟨3361282,3658524⟩,
  ⟨3361236,3658483⟩,
  ⟨3361190,3658442⟩,
  ⟨3361144,3658400⟩,
  ⟨3361098,3658359⟩,
  ⟨3361052,3658318⟩,
  ⟨3361006,3658277⟩,
  ⟨3360960,3658236⟩,
  ⟨3360914,3658195⟩,
  ⟨3360869,3658153⟩,
  ⟨3360823,3658112⟩,
  ⟨3360777,3658071⟩,
  ⟨3360731,3658030⟩,
  ⟨3360685,3657989⟩,
  ⟨3360639,3657948⟩,
  ⟨3360593,3657907⟩,
  ⟨3360547,3657865⟩,
  ⟨3360502,3657824⟩,
  ⟨3360456,3657783⟩,
  ⟨3360410,3657742⟩,
  ⟨3360364,3657701⟩,
  ⟨3360318,3657660⟩,
  ⟨3360272,3657619⟩,
  ⟨3360226,3657578⟩,
  ⟨3360181,3657537⟩,
  ⟨3360135,3657495⟩,
  ⟨3360089,3657454⟩,
  ⟨3360043,3657413⟩
]

theorem screenA213700Block12448_12480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12448 screenA213700Boundary12480 screenA213700Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12448 screenA213700Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12480_12512 : List CellEndpoint := [
  ⟨3359997,3657372⟩,
  ⟨3359951,3657331⟩,
  ⟨3359906,3657290⟩,
  ⟨3359860,3657249⟩,
  ⟨3359814,3657208⟩,
  ⟨3359768,3657167⟩,
  ⟨3359722,3657126⟩,
  ⟨3359676,3657085⟩,
  ⟨3359631,3657044⟩,
  ⟨3359585,3657002⟩,
  ⟨3359539,3656961⟩,
  ⟨3359493,3656920⟩,
  ⟨3359447,3656879⟩,
  ⟨3359402,3656838⟩,
  ⟨3359356,3656797⟩,
  ⟨3359310,3656756⟩,
  ⟨3359264,3656715⟩,
  ⟨3359219,3656674⟩,
  ⟨3359173,3656633⟩,
  ⟨3359127,3656592⟩,
  ⟨3359081,3656551⟩,
  ⟨3359035,3656510⟩,
  ⟨3358990,3656469⟩,
  ⟨3358944,3656428⟩,
  ⟨3358898,3656387⟩,
  ⟨3358852,3656346⟩,
  ⟨3358807,3656305⟩,
  ⟨3358761,3656264⟩,
  ⟨3358715,3656223⟩,
  ⟨3358669,3656182⟩,
  ⟨3358624,3656141⟩,
  ⟨3358578,3656100⟩
]

theorem screenA213700Block12480_12512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12480 screenA213700Boundary12512 screenA213700Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12480 screenA213700Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12512_12544 : List CellEndpoint := [
  ⟨3358532,3656059⟩,
  ⟨3358486,3656018⟩,
  ⟨3358441,3655977⟩,
  ⟨3358395,3655936⟩,
  ⟨3358349,3655895⟩,
  ⟨3358303,3655854⟩,
  ⟨3358258,3655813⟩,
  ⟨3358212,3655772⟩,
  ⟨3358166,3655731⟩,
  ⟨3358121,3655690⟩,
  ⟨3358075,3655649⟩,
  ⟨3358029,3655608⟩,
  ⟨3357984,3655567⟩,
  ⟨3357938,3655526⟩,
  ⟨3357892,3655485⟩,
  ⟨3357846,3655444⟩,
  ⟨3357801,3655403⟩,
  ⟨3357755,3655362⟩,
  ⟨3357709,3655321⟩,
  ⟨3357664,3655280⟩,
  ⟨3357618,3655239⟩,
  ⟨3357572,3655198⟩,
  ⟨3357527,3655157⟩,
  ⟨3357481,3655117⟩,
  ⟨3357435,3655076⟩,
  ⟨3357390,3655035⟩,
  ⟨3357344,3654994⟩,
  ⟨3357298,3654953⟩,
  ⟨3357253,3654912⟩,
  ⟨3357207,3654871⟩,
  ⟨3357161,3654830⟩,
  ⟨3357116,3654789⟩
]

theorem screenA213700Block12512_12544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12512 screenA213700Boundary12544 screenA213700Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12512 screenA213700Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12544_12576 : List CellEndpoint := [
  ⟨3357070,3654748⟩,
  ⟨3357024,3654707⟩,
  ⟨3356979,3654666⟩,
  ⟨3356933,3654626⟩,
  ⟨3356888,3654585⟩,
  ⟨3356842,3654544⟩,
  ⟨3356796,3654503⟩,
  ⟨3356751,3654462⟩,
  ⟨3356705,3654421⟩,
  ⟨3356659,3654380⟩,
  ⟨3356614,3654339⟩,
  ⟨3356568,3654298⟩,
  ⟨3356523,3654258⟩,
  ⟨3356477,3654217⟩,
  ⟨3356431,3654176⟩,
  ⟨3356386,3654135⟩,
  ⟨3356340,3654094⟩,
  ⟨3356295,3654053⟩,
  ⟨3356249,3654012⟩,
  ⟨3356203,3653972⟩,
  ⟨3356158,3653931⟩,
  ⟨3356112,3653890⟩,
  ⟨3356067,3653849⟩,
  ⟨3356021,3653808⟩,
  ⟨3355975,3653767⟩,
  ⟨3355930,3653726⟩,
  ⟨3355884,3653686⟩,
  ⟨3355839,3653645⟩,
  ⟨3355793,3653604⟩,
  ⟨3355748,3653563⟩,
  ⟨3355702,3653522⟩,
  ⟨3355656,3653482⟩
]

theorem screenA213700Block12544_12576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12544 screenA213700Boundary12576 screenA213700Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12544 screenA213700Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12576_12608 : List CellEndpoint := [
  ⟨3355611,3653441⟩,
  ⟨3355565,3653400⟩,
  ⟨3355520,3653359⟩,
  ⟨3355474,3653318⟩,
  ⟨3355429,3653277⟩,
  ⟨3355383,3653237⟩,
  ⟨3355338,3653196⟩,
  ⟨3355292,3653155⟩,
  ⟨3355247,3653114⟩,
  ⟨3355201,3653073⟩,
  ⟨3355155,3653033⟩,
  ⟨3355110,3652992⟩,
  ⟨3355064,3652951⟩,
  ⟨3355019,3652910⟩,
  ⟨3354973,3652870⟩,
  ⟨3354928,3652829⟩,
  ⟨3354882,3652788⟩,
  ⟨3354837,3652747⟩,
  ⟨3354791,3652706⟩,
  ⟨3354746,3652666⟩,
  ⟨3354700,3652625⟩,
  ⟨3354655,3652584⟩,
  ⟨3354609,3652543⟩,
  ⟨3354564,3652503⟩,
  ⟨3354518,3652462⟩,
  ⟨3354473,3652421⟩,
  ⟨3354427,3652380⟩,
  ⟨3354382,3652340⟩,
  ⟨3354336,3652299⟩,
  ⟨3354291,3652258⟩,
  ⟨3354245,3652218⟩,
  ⟨3354200,3652177⟩
]

theorem screenA213700Block12576_12608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12576 screenA213700Boundary12608 screenA213700Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12576 screenA213700Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12608_12640 : List CellEndpoint := [
  ⟨3354154,3652136⟩,
  ⟨3354109,3652095⟩,
  ⟨3354063,3652055⟩,
  ⟨3354018,3652014⟩,
  ⟨3353973,3651973⟩,
  ⟨3353927,3651932⟩,
  ⟨3353882,3651892⟩,
  ⟨3353836,3651851⟩,
  ⟨3353791,3651810⟩,
  ⟨3353745,3651770⟩,
  ⟨3353700,3651729⟩,
  ⟨3353654,3651688⟩,
  ⟨3353609,3651648⟩,
  ⟨3353564,3651607⟩,
  ⟨3353518,3651566⟩,
  ⟨3353473,3651526⟩,
  ⟨3353427,3651485⟩,
  ⟨3353382,3651444⟩,
  ⟨3353336,3651403⟩,
  ⟨3353291,3651363⟩,
  ⟨3353246,3651322⟩,
  ⟨3353200,3651281⟩,
  ⟨3353155,3651241⟩,
  ⟨3353109,3651200⟩,
  ⟨3353064,3651159⟩,
  ⟨3353018,3651119⟩,
  ⟨3352973,3651078⟩,
  ⟨3352928,3651038⟩,
  ⟨3352882,3650997⟩,
  ⟨3352837,3650956⟩,
  ⟨3352792,3650916⟩,
  ⟨3352746,3650875⟩
]

theorem screenA213700Block12608_12640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12608 screenA213700Boundary12640 screenA213700Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12608 screenA213700Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12640_12672 : List CellEndpoint := [
  ⟨3352701,3650834⟩,
  ⟨3352655,3650794⟩,
  ⟨3352610,3650753⟩,
  ⟨3352565,3650712⟩,
  ⟨3352519,3650672⟩,
  ⟨3352474,3650631⟩,
  ⟨3352429,3650591⟩,
  ⟨3352383,3650550⟩,
  ⟨3352338,3650509⟩,
  ⟨3352292,3650469⟩,
  ⟨3352247,3650428⟩,
  ⟨3352202,3650387⟩,
  ⟨3352156,3650347⟩,
  ⟨3352111,3650306⟩,
  ⟨3352066,3650266⟩,
  ⟨3352020,3650225⟩,
  ⟨3351975,3650185⟩,
  ⟨3351930,3650144⟩,
  ⟨3351884,3650103⟩,
  ⟨3351839,3650063⟩,
  ⟨3351794,3650022⟩,
  ⟨3351748,3649982⟩,
  ⟨3351703,3649941⟩,
  ⟨3351658,3649900⟩,
  ⟨3351612,3649860⟩,
  ⟨3351567,3649819⟩,
  ⟨3351522,3649779⟩,
  ⟨3351476,3649738⟩,
  ⟨3351431,3649698⟩,
  ⟨3351386,3649657⟩,
  ⟨3351341,3649617⟩,
  ⟨3351295,3649576⟩
]

theorem screenA213700Block12640_12672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12640 screenA213700Boundary12672 screenA213700Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12640 screenA213700Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12672_12704 : List CellEndpoint := [
  ⟨3351250,3649535⟩,
  ⟨3351205,3649495⟩,
  ⟨3351159,3649454⟩,
  ⟨3351114,3649414⟩,
  ⟨3351069,3649373⟩,
  ⟨3351024,3649333⟩,
  ⟨3350978,3649292⟩,
  ⟨3350933,3649252⟩,
  ⟨3350888,3649211⟩,
  ⟨3350842,3649171⟩,
  ⟨3350797,3649130⟩,
  ⟨3350752,3649090⟩,
  ⟨3350707,3649049⟩,
  ⟨3350661,3649009⟩,
  ⟨3350616,3648968⟩,
  ⟨3350571,3648928⟩,
  ⟨3350526,3648887⟩,
  ⟨3350480,3648847⟩,
  ⟨3350435,3648806⟩,
  ⟨3350390,3648766⟩,
  ⟨3350345,3648725⟩,
  ⟨3350299,3648685⟩,
  ⟨3350254,3648644⟩,
  ⟨3350209,3648604⟩,
  ⟨3350164,3648563⟩,
  ⟨3350118,3648523⟩,
  ⟨3350073,3648482⟩,
  ⟨3350028,3648442⟩,
  ⟨3349983,3648401⟩,
  ⟨3349938,3648361⟩,
  ⟨3349892,3648320⟩,
  ⟨3349847,3648280⟩
]

theorem screenA213700Block12672_12704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12672 screenA213700Boundary12704 screenA213700Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12672 screenA213700Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12704_12736 : List CellEndpoint := [
  ⟨3349802,3648239⟩,
  ⟨3349757,3648199⟩,
  ⟨3349711,3648159⟩,
  ⟨3349666,3648118⟩,
  ⟨3349621,3648078⟩,
  ⟨3349576,3648037⟩,
  ⟨3349531,3647997⟩,
  ⟨3349486,3647956⟩,
  ⟨3349440,3647916⟩,
  ⟨3349395,3647875⟩,
  ⟨3349350,3647835⟩,
  ⟨3349305,3647795⟩,
  ⟨3349260,3647754⟩,
  ⟨3349214,3647714⟩,
  ⟨3349169,3647673⟩,
  ⟨3349124,3647633⟩,
  ⟨3349079,3647592⟩,
  ⟨3349034,3647552⟩,
  ⟨3348989,3647512⟩,
  ⟨3348943,3647471⟩,
  ⟨3348898,3647431⟩,
  ⟨3348853,3647390⟩,
  ⟨3348808,3647350⟩,
  ⟨3348763,3647310⟩,
  ⟨3348718,3647269⟩,
  ⟨3348673,3647229⟩,
  ⟨3348627,3647189⟩,
  ⟨3348582,3647148⟩,
  ⟨3348537,3647108⟩,
  ⟨3348492,3647067⟩,
  ⟨3348447,3647027⟩,
  ⟨3348402,3646987⟩
]

theorem screenA213700Block12704_12736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12704 screenA213700Boundary12736 screenA213700Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12704 screenA213700Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12736_12768 : List CellEndpoint := [
  ⟨3348357,3646946⟩,
  ⟨3348312,3646906⟩,
  ⟨3348266,3646866⟩,
  ⟨3348221,3646825⟩,
  ⟨3348176,3646785⟩,
  ⟨3348131,3646744⟩,
  ⟨3348086,3646704⟩,
  ⟨3348041,3646664⟩,
  ⟨3347996,3646623⟩,
  ⟨3347951,3646583⟩,
  ⟨3347906,3646543⟩,
  ⟨3347861,3646502⟩,
  ⟨3347815,3646462⟩,
  ⟨3347770,3646422⟩,
  ⟨3347725,3646381⟩,
  ⟨3347680,3646341⟩,
  ⟨3347635,3646301⟩,
  ⟨3347590,3646260⟩,
  ⟨3347545,3646220⟩,
  ⟨3347500,3646180⟩,
  ⟨3347455,3646139⟩,
  ⟨3347410,3646099⟩,
  ⟨3347365,3646059⟩,
  ⟨3347320,3646019⟩,
  ⟨3347275,3645978⟩,
  ⟨3347229,3645938⟩,
  ⟨3347184,3645898⟩,
  ⟨3347139,3645857⟩,
  ⟨3347094,3645817⟩,
  ⟨3347049,3645777⟩,
  ⟨3347004,3645737⟩,
  ⟨3346959,3645696⟩
]

theorem screenA213700Block12736_12768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12736 screenA213700Boundary12768 screenA213700Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12736 screenA213700Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12768_12800 : List CellEndpoint := [
  ⟨3346914,3645656⟩,
  ⟨3346869,3645616⟩,
  ⟨3346824,3645575⟩,
  ⟨3346779,3645535⟩,
  ⟨3346734,3645495⟩,
  ⟨3346689,3645455⟩,
  ⟨3346644,3645414⟩,
  ⟨3346599,3645374⟩,
  ⟨3346554,3645334⟩,
  ⟨3346509,3645294⟩,
  ⟨3346464,3645253⟩,
  ⟨3346419,3645213⟩,
  ⟨3346374,3645173⟩,
  ⟨3346329,3645133⟩,
  ⟨3346284,3645092⟩,
  ⟨3346239,3645052⟩,
  ⟨3346194,3645012⟩,
  ⟨3346149,3644972⟩,
  ⟨3346104,3644931⟩,
  ⟨3346059,3644891⟩,
  ⟨3346014,3644851⟩,
  ⟨3345969,3644811⟩,
  ⟨3345924,3644770⟩,
  ⟨3345879,3644730⟩,
  ⟨3345834,3644690⟩,
  ⟨3345789,3644650⟩,
  ⟨3345744,3644610⟩,
  ⟨3345699,3644569⟩,
  ⟨3345654,3644529⟩,
  ⟨3345609,3644489⟩,
  ⟨3345564,3644449⟩,
  ⟨3345519,3644409⟩
]

theorem screenA213700Block12768_12800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12768 screenA213700Boundary12800 screenA213700Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12768 screenA213700Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12288_12352 : List CellEndpoint := screenA213700Rows12288_12320++screenA213700Rows12320_12352
theorem screenA213700Block12288_12352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary12352 screenA213700Rows12288_12352 :=
  screenA213700Block12288_12320.append screenA213700Block12320_12352

def screenA213700Rows12352_12416 : List CellEndpoint := screenA213700Rows12352_12384++screenA213700Rows12384_12416
theorem screenA213700Block12352_12416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12352 screenA213700Boundary12416 screenA213700Rows12352_12416 :=
  screenA213700Block12352_12384.append screenA213700Block12384_12416

def screenA213700Rows12288_12416 : List CellEndpoint := screenA213700Rows12288_12352++screenA213700Rows12352_12416
theorem screenA213700Block12288_12416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary12416 screenA213700Rows12288_12416 :=
  screenA213700Block12288_12352.append screenA213700Block12352_12416

def screenA213700Rows12416_12480 : List CellEndpoint := screenA213700Rows12416_12448++screenA213700Rows12448_12480
theorem screenA213700Block12416_12480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12416 screenA213700Boundary12480 screenA213700Rows12416_12480 :=
  screenA213700Block12416_12448.append screenA213700Block12448_12480

def screenA213700Rows12480_12544 : List CellEndpoint := screenA213700Rows12480_12512++screenA213700Rows12512_12544
theorem screenA213700Block12480_12544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12480 screenA213700Boundary12544 screenA213700Rows12480_12544 :=
  screenA213700Block12480_12512.append screenA213700Block12512_12544

def screenA213700Rows12416_12544 : List CellEndpoint := screenA213700Rows12416_12480++screenA213700Rows12480_12544
theorem screenA213700Block12416_12544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12416 screenA213700Boundary12544 screenA213700Rows12416_12544 :=
  screenA213700Block12416_12480.append screenA213700Block12480_12544

def screenA213700Rows12288_12544 : List CellEndpoint := screenA213700Rows12288_12416++screenA213700Rows12416_12544
theorem screenA213700Block12288_12544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary12544 screenA213700Rows12288_12544 :=
  screenA213700Block12288_12416.append screenA213700Block12416_12544

def screenA213700Rows12544_12608 : List CellEndpoint := screenA213700Rows12544_12576++screenA213700Rows12576_12608
theorem screenA213700Block12544_12608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12544 screenA213700Boundary12608 screenA213700Rows12544_12608 :=
  screenA213700Block12544_12576.append screenA213700Block12576_12608

def screenA213700Rows12608_12672 : List CellEndpoint := screenA213700Rows12608_12640++screenA213700Rows12640_12672
theorem screenA213700Block12608_12672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12608 screenA213700Boundary12672 screenA213700Rows12608_12672 :=
  screenA213700Block12608_12640.append screenA213700Block12640_12672

def screenA213700Rows12544_12672 : List CellEndpoint := screenA213700Rows12544_12608++screenA213700Rows12608_12672
theorem screenA213700Block12544_12672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12544 screenA213700Boundary12672 screenA213700Rows12544_12672 :=
  screenA213700Block12544_12608.append screenA213700Block12608_12672

def screenA213700Rows12672_12736 : List CellEndpoint := screenA213700Rows12672_12704++screenA213700Rows12704_12736
theorem screenA213700Block12672_12736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12672 screenA213700Boundary12736 screenA213700Rows12672_12736 :=
  screenA213700Block12672_12704.append screenA213700Block12704_12736

def screenA213700Rows12736_12800 : List CellEndpoint := screenA213700Rows12736_12768++screenA213700Rows12768_12800
theorem screenA213700Block12736_12800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12736 screenA213700Boundary12800 screenA213700Rows12736_12800 :=
  screenA213700Block12736_12768.append screenA213700Block12768_12800

def screenA213700Rows12672_12800 : List CellEndpoint := screenA213700Rows12672_12736++screenA213700Rows12736_12800
theorem screenA213700Block12672_12800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12672 screenA213700Boundary12800 screenA213700Rows12672_12800 :=
  screenA213700Block12672_12736.append screenA213700Block12736_12800

def screenA213700Rows12544_12800 : List CellEndpoint := screenA213700Rows12544_12672++screenA213700Rows12672_12800
theorem screenA213700Block12544_12800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12544 screenA213700Boundary12800 screenA213700Rows12544_12800 :=
  screenA213700Block12544_12672.append screenA213700Block12672_12800

def screenA213700Rows12288_12800 : List CellEndpoint := screenA213700Rows12288_12544++screenA213700Rows12544_12800
theorem screenA213700Block12288_12800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary12800 screenA213700Rows12288_12800 :=
  screenA213700Block12288_12544.append screenA213700Block12544_12800

end V8.RealModel.ScreenGrid
