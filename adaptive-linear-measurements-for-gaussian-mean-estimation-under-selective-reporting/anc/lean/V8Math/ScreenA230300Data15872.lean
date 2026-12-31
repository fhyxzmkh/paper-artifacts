import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows15872_15904 : List CellEndpoint := [
  ⟨3241267,3552181⟩,
  ⟨3241229,3552148⟩,
  ⟨3241192,3552115⟩,
  ⟨3241154,3552082⟩,
  ⟨3241116,3552049⟩,
  ⟨3241078,3552016⟩,
  ⟨3241040,3551982⟩,
  ⟨3241002,3551949⟩,
  ⟨3240964,3551916⟩,
  ⟨3240926,3551883⟩,
  ⟨3240888,3551850⟩,
  ⟨3240851,3551817⟩,
  ⟨3240813,3551784⟩,
  ⟨3240775,3551750⟩,
  ⟨3240737,3551717⟩,
  ⟨3240699,3551684⟩,
  ⟨3240661,3551651⟩,
  ⟨3240623,3551618⟩,
  ⟨3240585,3551585⟩,
  ⟨3240548,3551552⟩,
  ⟨3240510,3551519⟩,
  ⟨3240472,3551485⟩,
  ⟨3240434,3551452⟩,
  ⟨3240396,3551419⟩,
  ⟨3240358,3551386⟩,
  ⟨3240320,3551353⟩,
  ⟨3240283,3551320⟩,
  ⟨3240245,3551287⟩,
  ⟨3240207,3551254⟩,
  ⟨3240169,3551221⟩,
  ⟨3240131,3551188⟩,
  ⟨3240093,3551154⟩
]

theorem screenA230300Block15872_15904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15872 screenA230300Boundary15904 screenA230300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15872 screenA230300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15904_15936 : List CellEndpoint := [
  ⟨3240056,3551121⟩,
  ⟨3240018,3551088⟩,
  ⟨3239980,3551055⟩,
  ⟨3239942,3551022⟩,
  ⟨3239904,3550989⟩,
  ⟨3239866,3550956⟩,
  ⟨3239829,3550923⟩,
  ⟨3239791,3550890⟩,
  ⟨3239753,3550857⟩,
  ⟨3239715,3550824⟩,
  ⟨3239677,3550790⟩,
  ⟨3239639,3550757⟩,
  ⟨3239602,3550724⟩,
  ⟨3239564,3550691⟩,
  ⟨3239526,3550658⟩,
  ⟨3239488,3550625⟩,
  ⟨3239450,3550592⟩,
  ⟨3239413,3550559⟩,
  ⟨3239375,3550526⟩,
  ⟨3239337,3550493⟩,
  ⟨3239299,3550460⟩,
  ⟨3239261,3550427⟩,
  ⟨3239224,3550394⟩,
  ⟨3239186,3550361⟩,
  ⟨3239148,3550328⟩,
  ⟨3239110,3550294⟩,
  ⟨3239072,3550261⟩,
  ⟨3239035,3550228⟩,
  ⟨3238997,3550195⟩,
  ⟨3238959,3550162⟩,
  ⟨3238921,3550129⟩,
  ⟨3238883,3550096⟩
]

theorem screenA230300Block15904_15936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15904 screenA230300Boundary15936 screenA230300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15904 screenA230300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15936_15968 : List CellEndpoint := [
  ⟨3238846,3550063⟩,
  ⟨3238808,3550030⟩,
  ⟨3238770,3549997⟩,
  ⟨3238732,3549964⟩,
  ⟨3238695,3549931⟩,
  ⟨3238657,3549898⟩,
  ⟨3238619,3549865⟩,
  ⟨3238581,3549832⟩,
  ⟨3238543,3549799⟩,
  ⟨3238506,3549766⟩,
  ⟨3238468,3549733⟩,
  ⟨3238430,3549700⟩,
  ⟨3238392,3549667⟩,
  ⟨3238355,3549634⟩,
  ⟨3238317,3549601⟩,
  ⟨3238279,3549568⟩,
  ⟨3238241,3549535⟩,
  ⟨3238204,3549502⟩,
  ⟨3238166,3549469⟩,
  ⟨3238128,3549436⟩,
  ⟨3238090,3549403⟩,
  ⟨3238053,3549370⟩,
  ⟨3238015,3549337⟩,
  ⟨3237977,3549304⟩,
  ⟨3237939,3549271⟩,
  ⟨3237902,3549238⟩,
  ⟨3237864,3549205⟩,
  ⟨3237826,3549172⟩,
  ⟨3237788,3549139⟩,
  ⟨3237751,3549106⟩,
  ⟨3237713,3549073⟩,
  ⟨3237675,3549040⟩
]

theorem screenA230300Block15936_15968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15936 screenA230300Boundary15968 screenA230300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15936 screenA230300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15968_16000 : List CellEndpoint := [
  ⟨3237637,3549007⟩,
  ⟨3237600,3548974⟩,
  ⟨3237562,3548941⟩,
  ⟨3237524,3548908⟩,
  ⟨3237487,3548875⟩,
  ⟨3237449,3548842⟩,
  ⟨3237411,3548809⟩,
  ⟨3237373,3548776⟩,
  ⟨3237336,3548743⟩,
  ⟨3237298,3548710⟩,
  ⟨3237260,3548677⟩,
  ⟨3237223,3548644⟩,
  ⟨3237185,3548611⟩,
  ⟨3237147,3548578⟩,
  ⟨3237109,3548545⟩,
  ⟨3237072,3548512⟩,
  ⟨3237034,3548479⟩,
  ⟨3236996,3548446⟩,
  ⟨3236959,3548413⟩,
  ⟨3236921,3548381⟩,
  ⟨3236883,3548348⟩,
  ⟨3236846,3548315⟩,
  ⟨3236808,3548282⟩,
  ⟨3236770,3548249⟩,
  ⟨3236732,3548216⟩,
  ⟨3236695,3548183⟩,
  ⟨3236657,3548150⟩,
  ⟨3236619,3548117⟩,
  ⟨3236582,3548084⟩,
  ⟨3236544,3548051⟩,
  ⟨3236506,3548018⟩,
  ⟨3236469,3547985⟩
]

theorem screenA230300Block15968_16000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15968 screenA230300Boundary16000 screenA230300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15968 screenA230300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16000_16032 : List CellEndpoint := [
  ⟨3236431,3547952⟩,
  ⟨3236393,3547919⟩,
  ⟨3236356,3547887⟩,
  ⟨3236318,3547854⟩,
  ⟨3236280,3547821⟩,
  ⟨3236243,3547788⟩,
  ⟨3236205,3547755⟩,
  ⟨3236167,3547722⟩,
  ⟨3236130,3547689⟩,
  ⟨3236092,3547656⟩,
  ⟨3236054,3547623⟩,
  ⟨3236017,3547590⟩,
  ⟨3235979,3547557⟩,
  ⟨3235941,3547525⟩,
  ⟨3235904,3547492⟩,
  ⟨3235866,3547459⟩,
  ⟨3235828,3547426⟩,
  ⟨3235791,3547393⟩,
  ⟨3235753,3547360⟩,
  ⟨3235716,3547327⟩,
  ⟨3235678,3547294⟩,
  ⟨3235640,3547261⟩,
  ⟨3235603,3547228⟩,
  ⟨3235565,3547196⟩,
  ⟨3235527,3547163⟩,
  ⟨3235490,3547130⟩,
  ⟨3235452,3547097⟩,
  ⟨3235414,3547064⟩,
  ⟨3235377,3547031⟩,
  ⟨3235339,3546998⟩,
  ⟨3235302,3546965⟩,
  ⟨3235264,3546933⟩
]

theorem screenA230300Block16000_16032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16000 screenA230300Boundary16032 screenA230300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16000 screenA230300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16032_16064 : List CellEndpoint := [
  ⟨3235226,3546900⟩,
  ⟨3235189,3546867⟩,
  ⟨3235151,3546834⟩,
  ⟨3235114,3546801⟩,
  ⟨3235076,3546768⟩,
  ⟨3235038,3546735⟩,
  ⟨3235001,3546703⟩,
  ⟨3234963,3546670⟩,
  ⟨3234926,3546637⟩,
  ⟨3234888,3546604⟩,
  ⟨3234850,3546571⟩,
  ⟨3234813,3546538⟩,
  ⟨3234775,3546505⟩,
  ⟨3234738,3546473⟩,
  ⟨3234700,3546440⟩,
  ⟨3234662,3546407⟩,
  ⟨3234625,3546374⟩,
  ⟨3234587,3546341⟩,
  ⟨3234550,3546308⟩,
  ⟨3234512,3546276⟩,
  ⟨3234474,3546243⟩,
  ⟨3234437,3546210⟩,
  ⟨3234399,3546177⟩,
  ⟨3234362,3546144⟩,
  ⟨3234324,3546111⟩,
  ⟨3234287,3546079⟩,
  ⟨3234249,3546046⟩,
  ⟨3234211,3546013⟩,
  ⟨3234174,3545980⟩,
  ⟨3234136,3545947⟩,
  ⟨3234099,3545915⟩,
  ⟨3234061,3545882⟩
]

theorem screenA230300Block16032_16064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16032 screenA230300Boundary16064 screenA230300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16032 screenA230300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16064_16096 : List CellEndpoint := [
  ⟨3234024,3545849⟩,
  ⟨3233986,3545816⟩,
  ⟨3233948,3545783⟩,
  ⟨3233911,3545750⟩,
  ⟨3233873,3545718⟩,
  ⟨3233836,3545685⟩,
  ⟨3233798,3545652⟩,
  ⟨3233761,3545619⟩,
  ⟨3233723,3545586⟩,
  ⟨3233686,3545554⟩,
  ⟨3233648,3545521⟩,
  ⟨3233611,3545488⟩,
  ⟨3233573,3545455⟩,
  ⟨3233535,3545423⟩,
  ⟨3233498,3545390⟩,
  ⟨3233460,3545357⟩,
  ⟨3233423,3545324⟩,
  ⟨3233385,3545291⟩,
  ⟨3233348,3545259⟩,
  ⟨3233310,3545226⟩,
  ⟨3233273,3545193⟩,
  ⟨3233235,3545160⟩,
  ⟨3233198,3545128⟩,
  ⟨3233160,3545095⟩,
  ⟨3233123,3545062⟩,
  ⟨3233085,3545029⟩,
  ⟨3233048,3544996⟩,
  ⟨3233010,3544964⟩,
  ⟨3232973,3544931⟩,
  ⟨3232935,3544898⟩,
  ⟨3232897,3544865⟩,
  ⟨3232860,3544833⟩
]

theorem screenA230300Block16064_16096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16064 screenA230300Boundary16096 screenA230300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16064 screenA230300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16096_16128 : List CellEndpoint := [
  ⟨3232822,3544800⟩,
  ⟨3232785,3544767⟩,
  ⟨3232747,3544734⟩,
  ⟨3232710,3544702⟩,
  ⟨3232672,3544669⟩,
  ⟨3232635,3544636⟩,
  ⟨3232597,3544603⟩,
  ⟨3232560,3544571⟩,
  ⟨3232522,3544538⟩,
  ⟨3232485,3544505⟩,
  ⟨3232448,3544472⟩,
  ⟨3232410,3544440⟩,
  ⟨3232373,3544407⟩,
  ⟨3232335,3544374⟩,
  ⟨3232298,3544342⟩,
  ⟨3232260,3544309⟩,
  ⟨3232223,3544276⟩,
  ⟨3232185,3544243⟩,
  ⟨3232148,3544211⟩,
  ⟨3232110,3544178⟩,
  ⟨3232073,3544145⟩,
  ⟨3232035,3544112⟩,
  ⟨3231998,3544080⟩,
  ⟨3231960,3544047⟩,
  ⟨3231923,3544014⟩,
  ⟨3231885,3543982⟩,
  ⟨3231848,3543949⟩,
  ⟨3231810,3543916⟩,
  ⟨3231773,3543883⟩,
  ⟨3231736,3543851⟩,
  ⟨3231698,3543818⟩,
  ⟨3231661,3543785⟩
]

theorem screenA230300Block16096_16128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16096 screenA230300Boundary16128 screenA230300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16096 screenA230300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16128_16160 : List CellEndpoint := [
  ⟨3231623,3543753⟩,
  ⟨3231586,3543720⟩,
  ⟨3231548,3543687⟩,
  ⟨3231511,3543655⟩,
  ⟨3231473,3543622⟩,
  ⟨3231436,3543589⟩,
  ⟨3231398,3543557⟩,
  ⟨3231361,3543524⟩,
  ⟨3231324,3543491⟩,
  ⟨3231286,3543458⟩,
  ⟨3231249,3543426⟩,
  ⟨3231211,3543393⟩,
  ⟨3231174,3543360⟩,
  ⟨3231136,3543328⟩,
  ⟨3231099,3543295⟩,
  ⟨3231062,3543262⟩,
  ⟨3231024,3543230⟩,
  ⟨3230987,3543197⟩,
  ⟨3230949,3543164⟩,
  ⟨3230912,3543132⟩,
  ⟨3230874,3543099⟩,
  ⟨3230837,3543066⟩,
  ⟨3230800,3543034⟩,
  ⟨3230762,3543001⟩,
  ⟨3230725,3542968⟩,
  ⟨3230687,3542936⟩,
  ⟨3230650,3542903⟩,
  ⟨3230613,3542871⟩,
  ⟨3230575,3542838⟩,
  ⟨3230538,3542805⟩,
  ⟨3230500,3542773⟩,
  ⟨3230463,3542740⟩
]

theorem screenA230300Block16128_16160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16128 screenA230300Boundary16160 screenA230300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16128 screenA230300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16160_16192 : List CellEndpoint := [
  ⟨3230426,3542707⟩,
  ⟨3230388,3542675⟩,
  ⟨3230351,3542642⟩,
  ⟨3230313,3542609⟩,
  ⟨3230276,3542577⟩,
  ⟨3230239,3542544⟩,
  ⟨3230201,3542511⟩,
  ⟨3230164,3542479⟩,
  ⟨3230126,3542446⟩,
  ⟨3230089,3542414⟩,
  ⟨3230052,3542381⟩,
  ⟨3230014,3542348⟩,
  ⟨3229977,3542316⟩,
  ⟨3229940,3542283⟩,
  ⟨3229902,3542250⟩,
  ⟨3229865,3542218⟩,
  ⟨3229827,3542185⟩,
  ⟨3229790,3542153⟩,
  ⟨3229753,3542120⟩,
  ⟨3229715,3542087⟩,
  ⟨3229678,3542055⟩,
  ⟨3229641,3542022⟩,
  ⟨3229603,3541990⟩,
  ⟨3229566,3541957⟩,
  ⟨3229529,3541924⟩,
  ⟨3229491,3541892⟩,
  ⟨3229454,3541859⟩,
  ⟨3229416,3541827⟩,
  ⟨3229379,3541794⟩,
  ⟨3229342,3541761⟩,
  ⟨3229304,3541729⟩,
  ⟨3229267,3541696⟩
]

theorem screenA230300Block16160_16192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16160 screenA230300Boundary16192 screenA230300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16160 screenA230300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16192_16224 : List CellEndpoint := [
  ⟨3229230,3541664⟩,
  ⟨3229192,3541631⟩,
  ⟨3229155,3541599⟩,
  ⟨3229118,3541566⟩,
  ⟨3229080,3541533⟩,
  ⟨3229043,3541501⟩,
  ⟨3229006,3541468⟩,
  ⟨3228968,3541436⟩,
  ⟨3228931,3541403⟩,
  ⟨3228894,3541371⟩,
  ⟨3228856,3541338⟩,
  ⟨3228819,3541305⟩,
  ⟨3228782,3541273⟩,
  ⟨3228744,3541240⟩,
  ⟨3228707,3541208⟩,
  ⟨3228670,3541175⟩,
  ⟨3228632,3541143⟩,
  ⟨3228595,3541110⟩,
  ⟨3228558,3541077⟩,
  ⟨3228521,3541045⟩,
  ⟨3228483,3541012⟩,
  ⟨3228446,3540980⟩,
  ⟨3228409,3540947⟩,
  ⟨3228371,3540915⟩,
  ⟨3228334,3540882⟩,
  ⟨3228297,3540850⟩,
  ⟨3228259,3540817⟩,
  ⟨3228222,3540785⟩,
  ⟨3228185,3540752⟩,
  ⟨3228148,3540719⟩,
  ⟨3228110,3540687⟩,
  ⟨3228073,3540654⟩
]

theorem screenA230300Block16192_16224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16192 screenA230300Boundary16224 screenA230300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16192 screenA230300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16224_16256 : List CellEndpoint := [
  ⟨3228036,3540622⟩,
  ⟨3227998,3540589⟩,
  ⟨3227961,3540557⟩,
  ⟨3227924,3540524⟩,
  ⟨3227886,3540492⟩,
  ⟨3227849,3540459⟩,
  ⟨3227812,3540427⟩,
  ⟨3227775,3540394⟩,
  ⟨3227737,3540362⟩,
  ⟨3227700,3540329⟩,
  ⟨3227663,3540297⟩,
  ⟨3227626,3540264⟩,
  ⟨3227588,3540232⟩,
  ⟨3227551,3540199⟩,
  ⟨3227514,3540167⟩,
  ⟨3227476,3540134⟩,
  ⟨3227439,3540102⟩,
  ⟨3227402,3540069⟩,
  ⟨3227365,3540037⟩,
  ⟨3227327,3540004⟩,
  ⟨3227290,3539972⟩,
  ⟨3227253,3539939⟩,
  ⟨3227216,3539907⟩,
  ⟨3227178,3539874⟩,
  ⟨3227141,3539842⟩,
  ⟨3227104,3539809⟩,
  ⟨3227067,3539777⟩,
  ⟨3227029,3539744⟩,
  ⟨3226992,3539712⟩,
  ⟨3226955,3539679⟩,
  ⟨3226918,3539647⟩,
  ⟨3226880,3539614⟩
]

theorem screenA230300Block16224_16256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16224 screenA230300Boundary16256 screenA230300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16224 screenA230300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16256_16288 : List CellEndpoint := [
  ⟨3226843,3539582⟩,
  ⟨3226806,3539549⟩,
  ⟨3226769,3539517⟩,
  ⟨3226731,3539484⟩,
  ⟨3226694,3539452⟩,
  ⟨3226657,3539420⟩,
  ⟨3226620,3539387⟩,
  ⟨3226583,3539355⟩,
  ⟨3226545,3539322⟩,
  ⟨3226508,3539290⟩,
  ⟨3226471,3539257⟩,
  ⟨3226434,3539225⟩,
  ⟨3226396,3539192⟩,
  ⟨3226359,3539160⟩,
  ⟨3226322,3539127⟩,
  ⟨3226285,3539095⟩,
  ⟨3226248,3539063⟩,
  ⟨3226210,3539030⟩,
  ⟨3226173,3538998⟩,
  ⟨3226136,3538965⟩,
  ⟨3226099,3538933⟩,
  ⟨3226062,3538900⟩,
  ⟨3226024,3538868⟩,
  ⟨3225987,3538835⟩,
  ⟨3225950,3538803⟩,
  ⟨3225913,3538771⟩,
  ⟨3225876,3538738⟩,
  ⟨3225838,3538706⟩,
  ⟨3225801,3538673⟩,
  ⟨3225764,3538641⟩,
  ⟨3225727,3538608⟩,
  ⟨3225690,3538576⟩
]

theorem screenA230300Block16256_16288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16256 screenA230300Boundary16288 screenA230300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16256 screenA230300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16288_16320 : List CellEndpoint := [
  ⟨3225652,3538544⟩,
  ⟨3225615,3538511⟩,
  ⟨3225578,3538479⟩,
  ⟨3225541,3538446⟩,
  ⟨3225504,3538414⟩,
  ⟨3225467,3538382⟩,
  ⟨3225429,3538349⟩,
  ⟨3225392,3538317⟩,
  ⟨3225355,3538284⟩,
  ⟨3225318,3538252⟩,
  ⟨3225281,3538220⟩,
  ⟨3225244,3538187⟩,
  ⟨3225206,3538155⟩,
  ⟨3225169,3538122⟩,
  ⟨3225132,3538090⟩,
  ⟨3225095,3538058⟩,
  ⟨3225058,3538025⟩,
  ⟨3225021,3537993⟩,
  ⟨3224984,3537960⟩,
  ⟨3224946,3537928⟩,
  ⟨3224909,3537896⟩,
  ⟨3224872,3537863⟩,
  ⟨3224835,3537831⟩,
  ⟨3224798,3537798⟩,
  ⟨3224761,3537766⟩,
  ⟨3224724,3537734⟩,
  ⟨3224686,3537701⟩,
  ⟨3224649,3537669⟩,
  ⟨3224612,3537637⟩,
  ⟨3224575,3537604⟩,
  ⟨3224538,3537572⟩,
  ⟨3224501,3537539⟩
]

theorem screenA230300Block16288_16320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16288 screenA230300Boundary16320 screenA230300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16288 screenA230300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16320_16352 : List CellEndpoint := [
  ⟨3224464,3537507⟩,
  ⟨3224426,3537475⟩,
  ⟨3224389,3537442⟩,
  ⟨3224352,3537410⟩,
  ⟨3224315,3537378⟩,
  ⟨3224278,3537345⟩,
  ⟨3224241,3537313⟩,
  ⟨3224204,3537281⟩,
  ⟨3224167,3537248⟩,
  ⟨3224130,3537216⟩,
  ⟨3224092,3537184⟩,
  ⟨3224055,3537151⟩,
  ⟨3224018,3537119⟩,
  ⟨3223981,3537087⟩,
  ⟨3223944,3537054⟩,
  ⟨3223907,3537022⟩,
  ⟨3223870,3536990⟩,
  ⟨3223833,3536957⟩,
  ⟨3223796,3536925⟩,
  ⟨3223759,3536893⟩,
  ⟨3223721,3536860⟩,
  ⟨3223684,3536828⟩,
  ⟨3223647,3536796⟩,
  ⟨3223610,3536763⟩,
  ⟨3223573,3536731⟩,
  ⟨3223536,3536699⟩,
  ⟨3223499,3536666⟩,
  ⟨3223462,3536634⟩,
  ⟨3223425,3536602⟩,
  ⟨3223388,3536569⟩,
  ⟨3223351,3536537⟩,
  ⟨3223314,3536505⟩
]

theorem screenA230300Block16320_16352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16320 screenA230300Boundary16352 screenA230300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16320 screenA230300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows16352_16384 : List CellEndpoint := [
  ⟨3223276,3536472⟩,
  ⟨3223239,3536440⟩,
  ⟨3223202,3536408⟩,
  ⟨3223165,3536376⟩,
  ⟨3223128,3536343⟩,
  ⟨3223091,3536311⟩,
  ⟨3223054,3536279⟩,
  ⟨3223017,3536246⟩,
  ⟨3222980,3536214⟩,
  ⟨3222943,3536182⟩,
  ⟨3222906,3536149⟩,
  ⟨3222869,3536117⟩,
  ⟨3222832,3536085⟩,
  ⟨3222795,3536053⟩,
  ⟨3222758,3536020⟩,
  ⟨3222721,3535988⟩,
  ⟨3222684,3535956⟩,
  ⟨3222646,3535923⟩,
  ⟨3222609,3535891⟩,
  ⟨3222572,3535859⟩,
  ⟨3222535,3535827⟩,
  ⟨3222498,3535794⟩,
  ⟨3222461,3535762⟩,
  ⟨3222424,3535730⟩,
  ⟨3222387,3535698⟩,
  ⟨3222350,3535665⟩,
  ⟨3222313,3535633⟩,
  ⟨3222276,3535601⟩,
  ⟨3222239,3535568⟩,
  ⟨3222202,3535536⟩,
  ⟨3222165,3535504⟩,
  ⟨3222128,3535472⟩
]

theorem screenA230300Block16352_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16352 screenA230300Boundary16384 screenA230300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 16352 screenA230300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15872_15936 : List CellEndpoint := screenA230300Rows15872_15904++screenA230300Rows15904_15936
theorem screenA230300Block15872_15936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15872 screenA230300Boundary15936 screenA230300Rows15872_15936 :=
  screenA230300Block15872_15904.append screenA230300Block15904_15936

def screenA230300Rows15936_16000 : List CellEndpoint := screenA230300Rows15936_15968++screenA230300Rows15968_16000
theorem screenA230300Block15936_16000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15936 screenA230300Boundary16000 screenA230300Rows15936_16000 :=
  screenA230300Block15936_15968.append screenA230300Block15968_16000

def screenA230300Rows15872_16000 : List CellEndpoint := screenA230300Rows15872_15936++screenA230300Rows15936_16000
theorem screenA230300Block15872_16000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15872 screenA230300Boundary16000 screenA230300Rows15872_16000 :=
  screenA230300Block15872_15936.append screenA230300Block15936_16000

def screenA230300Rows16000_16064 : List CellEndpoint := screenA230300Rows16000_16032++screenA230300Rows16032_16064
theorem screenA230300Block16000_16064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16000 screenA230300Boundary16064 screenA230300Rows16000_16064 :=
  screenA230300Block16000_16032.append screenA230300Block16032_16064

def screenA230300Rows16064_16128 : List CellEndpoint := screenA230300Rows16064_16096++screenA230300Rows16096_16128
theorem screenA230300Block16064_16128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16064 screenA230300Boundary16128 screenA230300Rows16064_16128 :=
  screenA230300Block16064_16096.append screenA230300Block16096_16128

def screenA230300Rows16000_16128 : List CellEndpoint := screenA230300Rows16000_16064++screenA230300Rows16064_16128
theorem screenA230300Block16000_16128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16000 screenA230300Boundary16128 screenA230300Rows16000_16128 :=
  screenA230300Block16000_16064.append screenA230300Block16064_16128

def screenA230300Rows15872_16128 : List CellEndpoint := screenA230300Rows15872_16000++screenA230300Rows16000_16128
theorem screenA230300Block15872_16128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15872 screenA230300Boundary16128 screenA230300Rows15872_16128 :=
  screenA230300Block15872_16000.append screenA230300Block16000_16128

def screenA230300Rows16128_16192 : List CellEndpoint := screenA230300Rows16128_16160++screenA230300Rows16160_16192
theorem screenA230300Block16128_16192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16128 screenA230300Boundary16192 screenA230300Rows16128_16192 :=
  screenA230300Block16128_16160.append screenA230300Block16160_16192

def screenA230300Rows16192_16256 : List CellEndpoint := screenA230300Rows16192_16224++screenA230300Rows16224_16256
theorem screenA230300Block16192_16256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16192 screenA230300Boundary16256 screenA230300Rows16192_16256 :=
  screenA230300Block16192_16224.append screenA230300Block16224_16256

def screenA230300Rows16128_16256 : List CellEndpoint := screenA230300Rows16128_16192++screenA230300Rows16192_16256
theorem screenA230300Block16128_16256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16128 screenA230300Boundary16256 screenA230300Rows16128_16256 :=
  screenA230300Block16128_16192.append screenA230300Block16192_16256

def screenA230300Rows16256_16320 : List CellEndpoint := screenA230300Rows16256_16288++screenA230300Rows16288_16320
theorem screenA230300Block16256_16320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16256 screenA230300Boundary16320 screenA230300Rows16256_16320 :=
  screenA230300Block16256_16288.append screenA230300Block16288_16320

def screenA230300Rows16320_16384 : List CellEndpoint := screenA230300Rows16320_16352++screenA230300Rows16352_16384
theorem screenA230300Block16320_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16320 screenA230300Boundary16384 screenA230300Rows16320_16384 :=
  screenA230300Block16320_16352.append screenA230300Block16352_16384

def screenA230300Rows16256_16384 : List CellEndpoint := screenA230300Rows16256_16320++screenA230300Rows16320_16384
theorem screenA230300Block16256_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16256 screenA230300Boundary16384 screenA230300Rows16256_16384 :=
  screenA230300Block16256_16320.append screenA230300Block16320_16384

def screenA230300Rows16128_16384 : List CellEndpoint := screenA230300Rows16128_16256++screenA230300Rows16256_16384
theorem screenA230300Block16128_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary16128 screenA230300Boundary16384 screenA230300Rows16128_16384 :=
  screenA230300Block16128_16256.append screenA230300Block16256_16384

def screenA230300Rows15872_16384 : List CellEndpoint := screenA230300Rows15872_16128++screenA230300Rows16128_16384
theorem screenA230300Block15872_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15872 screenA230300Boundary16384 screenA230300Rows15872_16384 :=
  screenA230300Block15872_16128.append screenA230300Block16128_16384

end V8.RealModel.ScreenGrid
