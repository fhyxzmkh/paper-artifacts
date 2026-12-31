import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows07680_07712 : List CellEndpoint := [
  ⟨3457871,3744250⟩,
  ⟨3457800,3744185⟩,
  ⟨3457729,3744120⟩,
  ⟨3457659,3744054⟩,
  ⟨3457588,3743989⟩,
  ⟨3457517,3743923⟩,
  ⟨3457447,3743858⟩,
  ⟨3457376,3743793⟩,
  ⟨3457306,3743727⟩,
  ⟨3457235,3743662⟩,
  ⟨3457164,3743597⟩,
  ⟨3457094,3743531⟩,
  ⟨3457023,3743466⟩,
  ⟨3456953,3743401⟩,
  ⟨3456882,3743336⟩,
  ⟨3456811,3743270⟩,
  ⟨3456741,3743205⟩,
  ⟨3456670,3743140⟩,
  ⟨3456600,3743075⟩,
  ⟨3456529,3743009⟩,
  ⟨3456459,3742944⟩,
  ⟨3456388,3742879⟩,
  ⟨3456318,3742814⟩,
  ⟨3456247,3742748⟩,
  ⟨3456177,3742683⟩,
  ⟨3456106,3742618⟩,
  ⟨3456036,3742553⟩,
  ⟨3455965,3742487⟩,
  ⟨3455895,3742422⟩,
  ⟨3455824,3742357⟩,
  ⟨3455754,3742292⟩,
  ⟨3455683,3742227⟩
]

theorem screenA118500Block07680_07712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07680 screenA118500Boundary07712 screenA118500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7680 screenA118500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07712_07744 : List CellEndpoint := [
  ⟨3455613,3742162⟩,
  ⟨3455542,3742096⟩,
  ⟨3455472,3742031⟩,
  ⟨3455402,3741966⟩,
  ⟨3455331,3741901⟩,
  ⟨3455261,3741836⟩,
  ⟨3455190,3741771⟩,
  ⟨3455120,3741706⟩,
  ⟨3455050,3741641⟩,
  ⟨3454979,3741576⟩,
  ⟨3454909,3741510⟩,
  ⟨3454839,3741445⟩,
  ⟨3454768,3741380⟩,
  ⟨3454698,3741315⟩,
  ⟨3454628,3741250⟩,
  ⟨3454557,3741185⟩,
  ⟨3454487,3741120⟩,
  ⟨3454417,3741055⟩,
  ⟨3454346,3740990⟩,
  ⟨3454276,3740925⟩,
  ⟨3454206,3740860⟩,
  ⟨3454135,3740795⟩,
  ⟨3454065,3740730⟩,
  ⟨3453995,3740665⟩,
  ⟨3453925,3740600⟩,
  ⟨3453854,3740535⟩,
  ⟨3453784,3740470⟩,
  ⟨3453714,3740405⟩,
  ⟨3453644,3740340⟩,
  ⟨3453574,3740275⟩,
  ⟨3453503,3740210⟩,
  ⟨3453433,3740145⟩
]

theorem screenA118500Block07712_07744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07712 screenA118500Boundary07744 screenA118500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7712 screenA118500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07744_07776 : List CellEndpoint := [
  ⟨3453363,3740081⟩,
  ⟨3453293,3740016⟩,
  ⟨3453223,3739951⟩,
  ⟨3453152,3739886⟩,
  ⟨3453082,3739821⟩,
  ⟨3453012,3739756⟩,
  ⟨3452942,3739691⟩,
  ⟨3452872,3739626⟩,
  ⟨3452802,3739561⟩,
  ⟨3452732,3739497⟩,
  ⟨3452661,3739432⟩,
  ⟨3452591,3739367⟩,
  ⟨3452521,3739302⟩,
  ⟨3452451,3739237⟩,
  ⟨3452381,3739172⟩,
  ⟨3452311,3739108⟩,
  ⟨3452241,3739043⟩,
  ⟨3452171,3738978⟩,
  ⟨3452101,3738913⟩,
  ⟨3452031,3738848⟩,
  ⟨3451961,3738784⟩,
  ⟨3451891,3738719⟩,
  ⟨3451821,3738654⟩,
  ⟨3451751,3738589⟩,
  ⟨3451681,3738525⟩,
  ⟨3451611,3738460⟩,
  ⟨3451540,3738395⟩,
  ⟨3451471,3738331⟩,
  ⟨3451401,3738266⟩,
  ⟨3451331,3738201⟩,
  ⟨3451261,3738136⟩,
  ⟨3451191,3738072⟩
]

theorem screenA118500Block07744_07776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07744 screenA118500Boundary07776 screenA118500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7744 screenA118500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07776_07808 : List CellEndpoint := [
  ⟨3451121,3738007⟩,
  ⟨3451051,3737942⟩,
  ⟨3450981,3737878⟩,
  ⟨3450911,3737813⟩,
  ⟨3450841,3737748⟩,
  ⟨3450771,3737684⟩,
  ⟨3450701,3737619⟩,
  ⟨3450631,3737554⟩,
  ⟨3450561,3737490⟩,
  ⟨3450491,3737425⟩,
  ⟨3450421,3737361⟩,
  ⟨3450351,3737296⟩,
  ⟨3450282,3737231⟩,
  ⟨3450212,3737167⟩,
  ⟨3450142,3737102⟩,
  ⟨3450072,3737038⟩,
  ⟨3450002,3736973⟩,
  ⟨3449932,3736908⟩,
  ⟨3449863,3736844⟩,
  ⟨3449793,3736779⟩,
  ⟨3449723,3736715⟩,
  ⟨3449653,3736650⟩,
  ⟨3449583,3736586⟩,
  ⟨3449513,3736521⟩,
  ⟨3449444,3736457⟩,
  ⟨3449374,3736392⟩,
  ⟨3449304,3736328⟩,
  ⟨3449234,3736263⟩,
  ⟨3449165,3736199⟩,
  ⟨3449095,3736134⟩,
  ⟨3449025,3736070⟩,
  ⟨3448955,3736005⟩
]

theorem screenA118500Block07776_07808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07776 screenA118500Boundary07808 screenA118500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7776 screenA118500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07808_07840 : List CellEndpoint := [
  ⟨3448886,3735941⟩,
  ⟨3448816,3735877⟩,
  ⟨3448746,3735812⟩,
  ⟨3448677,3735748⟩,
  ⟨3448607,3735683⟩,
  ⟨3448537,3735619⟩,
  ⟨3448468,3735554⟩,
  ⟨3448398,3735490⟩,
  ⟨3448328,3735426⟩,
  ⟨3448259,3735361⟩,
  ⟨3448189,3735297⟩,
  ⟨3448119,3735232⟩,
  ⟨3448050,3735168⟩,
  ⟨3447980,3735104⟩,
  ⟨3447910,3735039⟩,
  ⟨3447841,3734975⟩,
  ⟨3447771,3734911⟩,
  ⟨3447702,3734846⟩,
  ⟨3447632,3734782⟩,
  ⟨3447562,3734718⟩,
  ⟨3447493,3734653⟩,
  ⟨3447423,3734589⟩,
  ⟨3447354,3734525⟩,
  ⟨3447284,3734461⟩,
  ⟨3447215,3734396⟩,
  ⟨3447145,3734332⟩,
  ⟨3447076,3734268⟩,
  ⟨3447006,3734204⟩,
  ⟨3446937,3734139⟩,
  ⟨3446867,3734075⟩,
  ⟨3446798,3734011⟩,
  ⟨3446728,3733947⟩
]

theorem screenA118500Block07808_07840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07808 screenA118500Boundary07840 screenA118500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7808 screenA118500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07840_07872 : List CellEndpoint := [
  ⟨3446659,3733882⟩,
  ⟨3446589,3733818⟩,
  ⟨3446520,3733754⟩,
  ⟨3446450,3733690⟩,
  ⟨3446381,3733626⟩,
  ⟨3446311,3733561⟩,
  ⟨3446242,3733497⟩,
  ⟨3446172,3733433⟩,
  ⟨3446103,3733369⟩,
  ⟨3446034,3733305⟩,
  ⟨3445964,3733241⟩,
  ⟨3445895,3733176⟩,
  ⟨3445825,3733112⟩,
  ⟨3445756,3733048⟩,
  ⟨3445687,3732984⟩,
  ⟨3445617,3732920⟩,
  ⟨3445548,3732856⟩,
  ⟨3445479,3732792⟩,
  ⟨3445409,3732728⟩,
  ⟨3445340,3732664⟩,
  ⟨3445270,3732599⟩,
  ⟨3445201,3732535⟩,
  ⟨3445132,3732471⟩,
  ⟨3445063,3732407⟩,
  ⟨3444993,3732343⟩,
  ⟨3444924,3732279⟩,
  ⟨3444855,3732215⟩,
  ⟨3444785,3732151⟩,
  ⟨3444716,3732087⟩,
  ⟨3444647,3732023⟩,
  ⟨3444577,3731959⟩,
  ⟨3444508,3731895⟩
]

theorem screenA118500Block07840_07872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07840 screenA118500Boundary07872 screenA118500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7840 screenA118500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07872_07904 : List CellEndpoint := [
  ⟨3444439,3731831⟩,
  ⟨3444370,3731767⟩,
  ⟨3444300,3731703⟩,
  ⟨3444231,3731639⟩,
  ⟨3444162,3731575⟩,
  ⟨3444093,3731511⟩,
  ⟨3444023,3731447⟩,
  ⟨3443954,3731383⟩,
  ⟨3443885,3731319⟩,
  ⟨3443816,3731256⟩,
  ⟨3443747,3731192⟩,
  ⟨3443678,3731128⟩,
  ⟨3443608,3731064⟩,
  ⟨3443539,3731000⟩,
  ⟨3443470,3730936⟩,
  ⟨3443401,3730872⟩,
  ⟨3443332,3730808⟩,
  ⟨3443263,3730744⟩,
  ⟨3443193,3730681⟩,
  ⟨3443124,3730617⟩,
  ⟨3443055,3730553⟩,
  ⟨3442986,3730489⟩,
  ⟨3442917,3730425⟩,
  ⟨3442848,3730361⟩,
  ⟨3442779,3730298⟩,
  ⟨3442710,3730234⟩,
  ⟨3442641,3730170⟩,
  ⟨3442572,3730106⟩,
  ⟨3442503,3730042⟩,
  ⟨3442434,3729979⟩,
  ⟨3442365,3729915⟩,
  ⟨3442295,3729851⟩
]

theorem screenA118500Block07872_07904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07872 screenA118500Boundary07904 screenA118500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7872 screenA118500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07904_07936 : List CellEndpoint := [
  ⟨3442226,3729787⟩,
  ⟨3442157,3729723⟩,
  ⟨3442088,3729660⟩,
  ⟨3442019,3729596⟩,
  ⟨3441950,3729532⟩,
  ⟨3441881,3729469⟩,
  ⟨3441812,3729405⟩,
  ⟨3441744,3729341⟩,
  ⟨3441675,3729277⟩,
  ⟨3441606,3729214⟩,
  ⟨3441537,3729150⟩,
  ⟨3441468,3729086⟩,
  ⟨3441399,3729023⟩,
  ⟨3441330,3728959⟩,
  ⟨3441261,3728895⟩,
  ⟨3441192,3728832⟩,
  ⟨3441123,3728768⟩,
  ⟨3441054,3728704⟩,
  ⟨3440985,3728641⟩,
  ⟨3440916,3728577⟩,
  ⟨3440848,3728513⟩,
  ⟨3440779,3728450⟩,
  ⟨3440710,3728386⟩,
  ⟨3440641,3728323⟩,
  ⟨3440572,3728259⟩,
  ⟨3440503,3728195⟩,
  ⟨3440434,3728132⟩,
  ⟨3440366,3728068⟩,
  ⟨3440297,3728005⟩,
  ⟨3440228,3727941⟩,
  ⟨3440159,3727878⟩,
  ⟨3440090,3727814⟩
]

theorem screenA118500Block07904_07936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07904 screenA118500Boundary07936 screenA118500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7904 screenA118500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07936_07968 : List CellEndpoint := [
  ⟨3440022,3727751⟩,
  ⟨3439953,3727687⟩,
  ⟨3439884,3727624⟩,
  ⟨3439815,3727560⟩,
  ⟨3439747,3727497⟩,
  ⟨3439678,3727433⟩,
  ⟨3439609,3727370⟩,
  ⟨3439540,3727306⟩,
  ⟨3439472,3727243⟩,
  ⟨3439403,3727179⟩,
  ⟨3439334,3727116⟩,
  ⟨3439265,3727052⟩,
  ⟨3439197,3726989⟩,
  ⟨3439128,3726925⟩,
  ⟨3439059,3726862⟩,
  ⟨3438991,3726798⟩,
  ⟨3438922,3726735⟩,
  ⟨3438853,3726672⟩,
  ⟨3438785,3726608⟩,
  ⟨3438716,3726545⟩,
  ⟨3438647,3726481⟩,
  ⟨3438579,3726418⟩,
  ⟨3438510,3726355⟩,
  ⟨3438441,3726291⟩,
  ⟨3438373,3726228⟩,
  ⟨3438304,3726164⟩,
  ⟨3438236,3726101⟩,
  ⟨3438167,3726038⟩,
  ⟨3438098,3725974⟩,
  ⟨3438030,3725911⟩,
  ⟨3437961,3725848⟩,
  ⟨3437893,3725784⟩
]

theorem screenA118500Block07936_07968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07936 screenA118500Boundary07968 screenA118500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7936 screenA118500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07968_08000 : List CellEndpoint := [
  ⟨3437824,3725721⟩,
  ⟨3437756,3725658⟩,
  ⟨3437687,3725595⟩,
  ⟨3437618,3725531⟩,
  ⟨3437550,3725468⟩,
  ⟨3437481,3725405⟩,
  ⟨3437413,3725341⟩,
  ⟨3437344,3725278⟩,
  ⟨3437276,3725215⟩,
  ⟨3437207,3725152⟩,
  ⟨3437139,3725088⟩,
  ⟨3437070,3725025⟩,
  ⟨3437002,3724962⟩,
  ⟨3436933,3724899⟩,
  ⟨3436865,3724836⟩,
  ⟨3436796,3724772⟩,
  ⟨3436728,3724709⟩,
  ⟨3436659,3724646⟩,
  ⟨3436591,3724583⟩,
  ⟨3436523,3724520⟩,
  ⟨3436454,3724456⟩,
  ⟨3436386,3724393⟩,
  ⟨3436317,3724330⟩,
  ⟨3436249,3724267⟩,
  ⟨3436180,3724204⟩,
  ⟨3436112,3724141⟩,
  ⟨3436044,3724078⟩,
  ⟨3435975,3724014⟩,
  ⟨3435907,3723951⟩,
  ⟨3435839,3723888⟩,
  ⟨3435770,3723825⟩,
  ⟨3435702,3723762⟩
]

theorem screenA118500Block07968_08000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07968 screenA118500Boundary08000 screenA118500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 7968 screenA118500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08000_08032 : List CellEndpoint := [
  ⟨3435633,3723699⟩,
  ⟨3435565,3723636⟩,
  ⟨3435497,3723573⟩,
  ⟨3435428,3723510⟩,
  ⟨3435360,3723447⟩,
  ⟨3435292,3723384⟩,
  ⟨3435224,3723321⟩,
  ⟨3435155,3723257⟩,
  ⟨3435087,3723194⟩,
  ⟨3435019,3723131⟩,
  ⟨3434950,3723068⟩,
  ⟨3434882,3723005⟩,
  ⟨3434814,3722942⟩,
  ⟨3434746,3722879⟩,
  ⟨3434677,3722816⟩,
  ⟨3434609,3722753⟩,
  ⟨3434541,3722690⟩,
  ⟨3434473,3722627⟩,
  ⟨3434405,3722564⟩,
  ⟨3434336,3722502⟩,
  ⟨3434268,3722439⟩,
  ⟨3434200,3722376⟩,
  ⟨3434132,3722313⟩,
  ⟨3434064,3722250⟩,
  ⟨3433995,3722187⟩,
  ⟨3433927,3722124⟩,
  ⟨3433859,3722061⟩,
  ⟨3433791,3721998⟩,
  ⟨3433723,3721935⟩,
  ⟨3433655,3721872⟩,
  ⟨3433587,3721809⟩,
  ⟨3433518,3721747⟩
]

theorem screenA118500Block08000_08032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08000 screenA118500Boundary08032 screenA118500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8000 screenA118500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08032_08064 : List CellEndpoint := [
  ⟨3433450,3721684⟩,
  ⟨3433382,3721621⟩,
  ⟨3433314,3721558⟩,
  ⟨3433246,3721495⟩,
  ⟨3433178,3721432⟩,
  ⟨3433110,3721369⟩,
  ⟨3433042,3721307⟩,
  ⟨3432974,3721244⟩,
  ⟨3432906,3721181⟩,
  ⟨3432838,3721118⟩,
  ⟨3432770,3721055⟩,
  ⟨3432702,3720993⟩,
  ⟨3432634,3720930⟩,
  ⟨3432566,3720867⟩,
  ⟨3432498,3720804⟩,
  ⟨3432429,3720742⟩,
  ⟨3432362,3720679⟩,
  ⟨3432294,3720616⟩,
  ⟨3432226,3720553⟩,
  ⟨3432158,3720491⟩,
  ⟨3432090,3720428⟩,
  ⟨3432022,3720365⟩,
  ⟨3431954,3720302⟩,
  ⟨3431886,3720240⟩,
  ⟨3431818,3720177⟩,
  ⟨3431750,3720114⟩,
  ⟨3431682,3720052⟩,
  ⟨3431614,3719989⟩,
  ⟨3431546,3719926⟩,
  ⟨3431478,3719864⟩,
  ⟨3431410,3719801⟩,
  ⟨3431342,3719738⟩
]

theorem screenA118500Block08032_08064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08032 screenA118500Boundary08064 screenA118500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8032 screenA118500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08064_08096 : List CellEndpoint := [
  ⟨3431274,3719676⟩,
  ⟨3431207,3719613⟩,
  ⟨3431139,3719550⟩,
  ⟨3431071,3719488⟩,
  ⟨3431003,3719425⟩,
  ⟨3430935,3719362⟩,
  ⟨3430867,3719300⟩,
  ⟨3430799,3719237⟩,
  ⟨3430732,3719175⟩,
  ⟨3430664,3719112⟩,
  ⟨3430596,3719049⟩,
  ⟨3430528,3718987⟩,
  ⟨3430460,3718924⟩,
  ⟨3430392,3718862⟩,
  ⟨3430325,3718799⟩,
  ⟨3430257,3718737⟩,
  ⟨3430189,3718674⟩,
  ⟨3430121,3718612⟩,
  ⟨3430053,3718549⟩,
  ⟨3429986,3718487⟩,
  ⟨3429918,3718424⟩,
  ⟨3429850,3718362⟩,
  ⟨3429782,3718299⟩,
  ⟨3429715,3718237⟩,
  ⟨3429647,3718174⟩,
  ⟨3429579,3718112⟩,
  ⟨3429511,3718049⟩,
  ⟨3429444,3717987⟩,
  ⟨3429376,3717924⟩,
  ⟨3429308,3717862⟩,
  ⟨3429241,3717799⟩,
  ⟨3429173,3717737⟩
]

theorem screenA118500Block08064_08096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08064 screenA118500Boundary08096 screenA118500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8064 screenA118500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08096_08128 : List CellEndpoint := [
  ⟨3429105,3717674⟩,
  ⟨3429038,3717612⟩,
  ⟨3428970,3717550⟩,
  ⟨3428902,3717487⟩,
  ⟨3428835,3717425⟩,
  ⟨3428767,3717362⟩,
  ⟨3428699,3717300⟩,
  ⟨3428632,3717238⟩,
  ⟨3428564,3717175⟩,
  ⟨3428496,3717113⟩,
  ⟨3428429,3717051⟩,
  ⟨3428361,3716988⟩,
  ⟨3428294,3716926⟩,
  ⟨3428226,3716863⟩,
  ⟨3428158,3716801⟩,
  ⟨3428091,3716739⟩,
  ⟨3428023,3716676⟩,
  ⟨3427956,3716614⟩,
  ⟨3427888,3716552⟩,
  ⟨3427821,3716490⟩,
  ⟨3427753,3716427⟩,
  ⟨3427686,3716365⟩,
  ⟨3427618,3716303⟩,
  ⟨3427551,3716240⟩,
  ⟨3427483,3716178⟩,
  ⟨3427416,3716116⟩,
  ⟨3427348,3716054⟩,
  ⟨3427281,3715991⟩,
  ⟨3427213,3715929⟩,
  ⟨3427146,3715867⟩,
  ⟨3427078,3715805⟩,
  ⟨3427011,3715742⟩
]

theorem screenA118500Block08096_08128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08096 screenA118500Boundary08128 screenA118500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8096 screenA118500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08128_08160 : List CellEndpoint := [
  ⟨3426943,3715680⟩,
  ⟨3426876,3715618⟩,
  ⟨3426808,3715556⟩,
  ⟨3426741,3715494⟩,
  ⟨3426673,3715431⟩,
  ⟨3426606,3715369⟩,
  ⟨3426539,3715307⟩,
  ⟨3426471,3715245⟩,
  ⟨3426404,3715183⟩,
  ⟨3426336,3715121⟩,
  ⟨3426269,3715058⟩,
  ⟨3426202,3714996⟩,
  ⟨3426134,3714934⟩,
  ⟨3426067,3714872⟩,
  ⟨3426000,3714810⟩,
  ⟨3425932,3714748⟩,
  ⟨3425865,3714686⟩,
  ⟨3425798,3714624⟩,
  ⟨3425730,3714562⟩,
  ⟨3425663,3714499⟩,
  ⟨3425596,3714437⟩,
  ⟨3425528,3714375⟩,
  ⟨3425461,3714313⟩,
  ⟨3425394,3714251⟩,
  ⟨3425326,3714189⟩,
  ⟨3425259,3714127⟩,
  ⟨3425192,3714065⟩,
  ⟨3425125,3714003⟩,
  ⟨3425057,3713941⟩,
  ⟨3424990,3713879⟩,
  ⟨3424923,3713817⟩,
  ⟨3424856,3713755⟩
]

theorem screenA118500Block08128_08160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08128 screenA118500Boundary08160 screenA118500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8128 screenA118500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows08160_08192 : List CellEndpoint := [
  ⟨3424788,3713693⟩,
  ⟨3424721,3713631⟩,
  ⟨3424654,3713569⟩,
  ⟨3424587,3713507⟩,
  ⟨3424519,3713445⟩,
  ⟨3424452,3713383⟩,
  ⟨3424385,3713321⟩,
  ⟨3424318,3713259⟩,
  ⟨3424251,3713197⟩,
  ⟨3424183,3713135⟩,
  ⟨3424116,3713073⟩,
  ⟨3424049,3713011⟩,
  ⟨3423982,3712949⟩,
  ⟨3423915,3712888⟩,
  ⟨3423848,3712826⟩,
  ⟨3423781,3712764⟩,
  ⟨3423713,3712702⟩,
  ⟨3423646,3712640⟩,
  ⟨3423579,3712578⟩,
  ⟨3423512,3712516⟩,
  ⟨3423445,3712454⟩,
  ⟨3423378,3712392⟩,
  ⟨3423311,3712331⟩,
  ⟨3423244,3712269⟩,
  ⟨3423177,3712207⟩,
  ⟨3423109,3712145⟩,
  ⟨3423042,3712083⟩,
  ⟨3422975,3712021⟩,
  ⟨3422908,3711960⟩,
  ⟨3422841,3711898⟩,
  ⟨3422774,3711836⟩,
  ⟨3422707,3711774⟩
]

theorem screenA118500Block08160_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08160 screenA118500Boundary08192 screenA118500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 8160 screenA118500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows07680_07744 : List CellEndpoint := screenA118500Rows07680_07712++screenA118500Rows07712_07744
theorem screenA118500Block07680_07744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07680 screenA118500Boundary07744 screenA118500Rows07680_07744 :=
  screenA118500Block07680_07712.append screenA118500Block07712_07744

def screenA118500Rows07744_07808 : List CellEndpoint := screenA118500Rows07744_07776++screenA118500Rows07776_07808
theorem screenA118500Block07744_07808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07744 screenA118500Boundary07808 screenA118500Rows07744_07808 :=
  screenA118500Block07744_07776.append screenA118500Block07776_07808

def screenA118500Rows07680_07808 : List CellEndpoint := screenA118500Rows07680_07744++screenA118500Rows07744_07808
theorem screenA118500Block07680_07808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07680 screenA118500Boundary07808 screenA118500Rows07680_07808 :=
  screenA118500Block07680_07744.append screenA118500Block07744_07808

def screenA118500Rows07808_07872 : List CellEndpoint := screenA118500Rows07808_07840++screenA118500Rows07840_07872
theorem screenA118500Block07808_07872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07808 screenA118500Boundary07872 screenA118500Rows07808_07872 :=
  screenA118500Block07808_07840.append screenA118500Block07840_07872

def screenA118500Rows07872_07936 : List CellEndpoint := screenA118500Rows07872_07904++screenA118500Rows07904_07936
theorem screenA118500Block07872_07936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07872 screenA118500Boundary07936 screenA118500Rows07872_07936 :=
  screenA118500Block07872_07904.append screenA118500Block07904_07936

def screenA118500Rows07808_07936 : List CellEndpoint := screenA118500Rows07808_07872++screenA118500Rows07872_07936
theorem screenA118500Block07808_07936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07808 screenA118500Boundary07936 screenA118500Rows07808_07936 :=
  screenA118500Block07808_07872.append screenA118500Block07872_07936

def screenA118500Rows07680_07936 : List CellEndpoint := screenA118500Rows07680_07808++screenA118500Rows07808_07936
theorem screenA118500Block07680_07936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07680 screenA118500Boundary07936 screenA118500Rows07680_07936 :=
  screenA118500Block07680_07808.append screenA118500Block07808_07936

def screenA118500Rows07936_08000 : List CellEndpoint := screenA118500Rows07936_07968++screenA118500Rows07968_08000
theorem screenA118500Block07936_08000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07936 screenA118500Boundary08000 screenA118500Rows07936_08000 :=
  screenA118500Block07936_07968.append screenA118500Block07968_08000

def screenA118500Rows08000_08064 : List CellEndpoint := screenA118500Rows08000_08032++screenA118500Rows08032_08064
theorem screenA118500Block08000_08064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08000 screenA118500Boundary08064 screenA118500Rows08000_08064 :=
  screenA118500Block08000_08032.append screenA118500Block08032_08064

def screenA118500Rows07936_08064 : List CellEndpoint := screenA118500Rows07936_08000++screenA118500Rows08000_08064
theorem screenA118500Block07936_08064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07936 screenA118500Boundary08064 screenA118500Rows07936_08064 :=
  screenA118500Block07936_08000.append screenA118500Block08000_08064

def screenA118500Rows08064_08128 : List CellEndpoint := screenA118500Rows08064_08096++screenA118500Rows08096_08128
theorem screenA118500Block08064_08128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08064 screenA118500Boundary08128 screenA118500Rows08064_08128 :=
  screenA118500Block08064_08096.append screenA118500Block08096_08128

def screenA118500Rows08128_08192 : List CellEndpoint := screenA118500Rows08128_08160++screenA118500Rows08160_08192
theorem screenA118500Block08128_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08128 screenA118500Boundary08192 screenA118500Rows08128_08192 :=
  screenA118500Block08128_08160.append screenA118500Block08160_08192

def screenA118500Rows08064_08192 : List CellEndpoint := screenA118500Rows08064_08128++screenA118500Rows08128_08192
theorem screenA118500Block08064_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08064 screenA118500Boundary08192 screenA118500Rows08064_08192 :=
  screenA118500Block08064_08128.append screenA118500Block08128_08192

def screenA118500Rows07936_08192 : List CellEndpoint := screenA118500Rows07936_08064++screenA118500Rows08064_08192
theorem screenA118500Block07936_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07936 screenA118500Boundary08192 screenA118500Rows07936_08192 :=
  screenA118500Block07936_08064.append screenA118500Block08064_08192

def screenA118500Rows07680_08192 : List CellEndpoint := screenA118500Rows07680_07936++screenA118500Rows07936_08192
theorem screenA118500Block07680_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07680 screenA118500Boundary08192 screenA118500Rows07680_08192 :=
  screenA118500Block07680_07936.append screenA118500Block07936_08192

end V8.RealModel.ScreenGrid
