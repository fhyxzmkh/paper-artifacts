import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows06656_06688 : List CellEndpoint := [
  ⟨3512582,3794997⟩,
  ⟨3512502,3794922⟩,
  ⟨3512422,3794848⟩,
  ⟨3512341,3794773⟩,
  ⟨3512261,3794699⟩,
  ⟨3512181,3794624⟩,
  ⟨3512101,3794550⟩,
  ⟨3512021,3794475⟩,
  ⟨3511941,3794401⟩,
  ⟨3511861,3794326⟩,
  ⟨3511780,3794252⟩,
  ⟨3511700,3794177⟩,
  ⟨3511620,3794103⟩,
  ⟨3511540,3794028⟩,
  ⟨3511460,3793954⟩,
  ⟨3511380,3793880⟩,
  ⟨3511300,3793805⟩,
  ⟨3511220,3793731⟩,
  ⟨3511140,3793656⟩,
  ⟨3511060,3793582⟩,
  ⟨3510980,3793508⟩,
  ⟨3510900,3793433⟩,
  ⟨3510820,3793359⟩,
  ⟨3510740,3793285⟩,
  ⟨3510660,3793210⟩,
  ⟨3510580,3793136⟩,
  ⟨3510500,3793062⟩,
  ⟨3510420,3792987⟩,
  ⟨3510340,3792913⟩,
  ⟨3510260,3792839⟩,
  ⟨3510181,3792765⟩,
  ⟨3510101,3792690⟩
]

theorem screenA109300Block06656_06688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06656 screenA109300Boundary06688 screenA109300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6656 screenA109300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06688_06720 : List CellEndpoint := [
  ⟨3510021,3792616⟩,
  ⟨3509941,3792542⟩,
  ⟨3509861,3792468⟩,
  ⟨3509781,3792393⟩,
  ⟨3509701,3792319⟩,
  ⟨3509621,3792245⟩,
  ⟨3509542,3792171⟩,
  ⟨3509462,3792097⟩,
  ⟨3509382,3792023⟩,
  ⟨3509302,3791948⟩,
  ⟨3509222,3791874⟩,
  ⟨3509143,3791800⟩,
  ⟨3509063,3791726⟩,
  ⟨3508983,3791652⟩,
  ⟨3508903,3791578⟩,
  ⟨3508824,3791504⟩,
  ⟨3508744,3791430⟩,
  ⟨3508664,3791356⟩,
  ⟨3508585,3791281⟩,
  ⟨3508505,3791207⟩,
  ⟨3508425,3791133⟩,
  ⟨3508346,3791059⟩,
  ⟨3508266,3790985⟩,
  ⟨3508186,3790911⟩,
  ⟨3508107,3790837⟩,
  ⟨3508027,3790763⟩,
  ⟨3507947,3790689⟩,
  ⟨3507868,3790615⟩,
  ⟨3507788,3790541⟩,
  ⟨3507709,3790467⟩,
  ⟨3507629,3790393⟩,
  ⟨3507549,3790320⟩
]

theorem screenA109300Block06688_06720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06688 screenA109300Boundary06720 screenA109300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6688 screenA109300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06720_06752 : List CellEndpoint := [
  ⟨3507470,3790246⟩,
  ⟨3507390,3790172⟩,
  ⟨3507311,3790098⟩,
  ⟨3507231,3790024⟩,
  ⟨3507152,3789950⟩,
  ⟨3507072,3789876⟩,
  ⟨3506993,3789802⟩,
  ⟨3506913,3789728⟩,
  ⟨3506834,3789654⟩,
  ⟨3506754,3789581⟩,
  ⟨3506675,3789507⟩,
  ⟨3506595,3789433⟩,
  ⟨3506516,3789359⟩,
  ⟨3506436,3789285⟩,
  ⟨3506357,3789212⟩,
  ⟨3506278,3789138⟩,
  ⟨3506198,3789064⟩,
  ⟨3506119,3788990⟩,
  ⟨3506039,3788917⟩,
  ⟨3505960,3788843⟩,
  ⟨3505881,3788769⟩,
  ⟨3505801,3788695⟩,
  ⟨3505722,3788622⟩,
  ⟨3505643,3788548⟩,
  ⟨3505563,3788474⟩,
  ⟨3505484,3788401⟩,
  ⟨3505405,3788327⟩,
  ⟨3505325,3788253⟩,
  ⟨3505246,3788180⟩,
  ⟨3505167,3788106⟩,
  ⟨3505088,3788032⟩,
  ⟨3505008,3787959⟩
]

theorem screenA109300Block06720_06752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06720 screenA109300Boundary06752 screenA109300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6720 screenA109300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06752_06784 : List CellEndpoint := [
  ⟨3504929,3787885⟩,
  ⟨3504850,3787811⟩,
  ⟨3504771,3787738⟩,
  ⟨3504691,3787664⟩,
  ⟨3504612,3787591⟩,
  ⟨3504533,3787517⟩,
  ⟨3504454,3787443⟩,
  ⟨3504375,3787370⟩,
  ⟨3504296,3787296⟩,
  ⟨3504216,3787223⟩,
  ⟨3504137,3787149⟩,
  ⟨3504058,3787076⟩,
  ⟨3503979,3787002⟩,
  ⟨3503900,3786929⟩,
  ⟨3503821,3786855⟩,
  ⟨3503742,3786782⟩,
  ⟨3503663,3786708⟩,
  ⟨3503583,3786635⟩,
  ⟨3503504,3786561⟩,
  ⟨3503425,3786488⟩,
  ⟨3503346,3786415⟩,
  ⟨3503267,3786341⟩,
  ⟨3503188,3786268⟩,
  ⟨3503109,3786194⟩,
  ⟨3503030,3786121⟩,
  ⟨3502951,3786048⟩,
  ⟨3502872,3785974⟩,
  ⟨3502793,3785901⟩,
  ⟨3502714,3785828⟩,
  ⟨3502635,3785754⟩,
  ⟨3502556,3785681⟩,
  ⟨3502477,3785608⟩
]

theorem screenA109300Block06752_06784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06752 screenA109300Boundary06784 screenA109300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6752 screenA109300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06784_06816 : List CellEndpoint := [
  ⟨3502399,3785534⟩,
  ⟨3502320,3785461⟩,
  ⟨3502241,3785388⟩,
  ⟨3502162,3785314⟩,
  ⟨3502083,3785241⟩,
  ⟨3502004,3785168⟩,
  ⟨3501925,3785095⟩,
  ⟨3501846,3785021⟩,
  ⟨3501767,3784948⟩,
  ⟨3501689,3784875⟩,
  ⟨3501610,3784802⟩,
  ⟨3501531,3784728⟩,
  ⟨3501452,3784655⟩,
  ⟨3501373,3784582⟩,
  ⟨3501295,3784509⟩,
  ⟨3501216,3784436⟩,
  ⟨3501137,3784363⟩,
  ⟨3501058,3784289⟩,
  ⟨3500980,3784216⟩,
  ⟨3500901,3784143⟩,
  ⟨3500822,3784070⟩,
  ⟨3500743,3783997⟩,
  ⟨3500665,3783924⟩,
  ⟨3500586,3783851⟩,
  ⟨3500507,3783778⟩,
  ⟨3500429,3783705⟩,
  ⟨3500350,3783631⟩,
  ⟨3500271,3783558⟩,
  ⟨3500192,3783485⟩,
  ⟨3500114,3783412⟩,
  ⟨3500035,3783339⟩,
  ⟨3499957,3783266⟩
]

theorem screenA109300Block06784_06816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06784 screenA109300Boundary06816 screenA109300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6784 screenA109300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06816_06848 : List CellEndpoint := [
  ⟨3499878,3783193⟩,
  ⟨3499799,3783120⟩,
  ⟨3499721,3783047⟩,
  ⟨3499642,3782974⟩,
  ⟨3499564,3782901⟩,
  ⟨3499485,3782828⟩,
  ⟨3499406,3782755⟩,
  ⟨3499328,3782682⟩,
  ⟨3499249,3782610⟩,
  ⟨3499171,3782537⟩,
  ⟨3499092,3782464⟩,
  ⟨3499014,3782391⟩,
  ⟨3498935,3782318⟩,
  ⟨3498857,3782245⟩,
  ⟨3498778,3782172⟩,
  ⟨3498700,3782099⟩,
  ⟨3498621,3782026⟩,
  ⟨3498543,3781954⟩,
  ⟨3498464,3781881⟩,
  ⟨3498386,3781808⟩,
  ⟨3498308,3781735⟩,
  ⟨3498229,3781662⟩,
  ⟨3498151,3781589⟩,
  ⟨3498072,3781517⟩,
  ⟨3497994,3781444⟩,
  ⟨3497916,3781371⟩,
  ⟨3497837,3781298⟩,
  ⟨3497759,3781226⟩,
  ⟨3497681,3781153⟩,
  ⟨3497602,3781080⟩,
  ⟨3497524,3781007⟩,
  ⟨3497446,3780935⟩
]

theorem screenA109300Block06816_06848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06816 screenA109300Boundary06848 screenA109300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6816 screenA109300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06848_06880 : List CellEndpoint := [
  ⟨3497367,3780862⟩,
  ⟨3497289,3780789⟩,
  ⟨3497211,3780717⟩,
  ⟨3497132,3780644⟩,
  ⟨3497054,3780571⟩,
  ⟨3496976,3780499⟩,
  ⟨3496898,3780426⟩,
  ⟨3496819,3780353⟩,
  ⟨3496741,3780281⟩,
  ⟨3496663,3780208⟩,
  ⟨3496585,3780135⟩,
  ⟨3496506,3780063⟩,
  ⟨3496428,3779990⟩,
  ⟨3496350,3779918⟩,
  ⟨3496272,3779845⟩,
  ⟨3496194,3779773⟩,
  ⟨3496116,3779700⟩,
  ⟨3496037,3779627⟩,
  ⟨3495959,3779555⟩,
  ⟨3495881,3779482⟩,
  ⟨3495803,3779410⟩,
  ⟨3495725,3779337⟩,
  ⟨3495647,3779265⟩,
  ⟨3495569,3779192⟩,
  ⟨3495491,3779120⟩,
  ⟨3495413,3779047⟩,
  ⟨3495335,3778975⟩,
  ⟨3495257,3778902⟩,
  ⟨3495179,3778830⟩,
  ⟨3495100,3778758⟩,
  ⟨3495022,3778685⟩,
  ⟨3494944,3778613⟩
]

theorem screenA109300Block06848_06880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06848 screenA109300Boundary06880 screenA109300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6848 screenA109300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06880_06912 : List CellEndpoint := [
  ⟨3494866,3778540⟩,
  ⟨3494788,3778468⟩,
  ⟨3494710,3778396⟩,
  ⟨3494632,3778323⟩,
  ⟨3494555,3778251⟩,
  ⟨3494477,3778178⟩,
  ⟨3494399,3778106⟩,
  ⟨3494321,3778034⟩,
  ⟨3494243,3777961⟩,
  ⟨3494165,3777889⟩,
  ⟨3494087,3777817⟩,
  ⟨3494009,3777744⟩,
  ⟨3493931,3777672⟩,
  ⟨3493853,3777600⟩,
  ⟨3493775,3777528⟩,
  ⟨3493698,3777455⟩,
  ⟨3493620,3777383⟩,
  ⟨3493542,3777311⟩,
  ⟨3493464,3777239⟩,
  ⟨3493386,3777166⟩,
  ⟨3493308,3777094⟩,
  ⟨3493231,3777022⟩,
  ⟨3493153,3776950⟩,
  ⟨3493075,3776877⟩,
  ⟨3492997,3776805⟩,
  ⟨3492920,3776733⟩,
  ⟨3492842,3776661⟩,
  ⟨3492764,3776589⟩,
  ⟨3492686,3776517⟩,
  ⟨3492609,3776444⟩,
  ⟨3492531,3776372⟩,
  ⟨3492453,3776300⟩
]

theorem screenA109300Block06880_06912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06880 screenA109300Boundary06912 screenA109300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6880 screenA109300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06912_06944 : List CellEndpoint := [
  ⟨3492375,3776228⟩,
  ⟨3492298,3776156⟩,
  ⟨3492220,3776084⟩,
  ⟨3492142,3776012⟩,
  ⟨3492065,3775940⟩,
  ⟨3491987,3775868⟩,
  ⟨3491909,3775796⟩,
  ⟨3491832,3775724⟩,
  ⟨3491754,3775652⟩,
  ⟨3491677,3775580⟩,
  ⟨3491599,3775507⟩,
  ⟨3491521,3775435⟩,
  ⟨3491444,3775363⟩,
  ⟨3491366,3775291⟩,
  ⟨3491289,3775219⟩,
  ⟨3491211,3775148⟩,
  ⟨3491133,3775076⟩,
  ⟨3491056,3775004⟩,
  ⟨3490978,3774932⟩,
  ⟨3490901,3774860⟩,
  ⟨3490823,3774788⟩,
  ⟨3490746,3774716⟩,
  ⟨3490668,3774644⟩,
  ⟨3490591,3774572⟩,
  ⟨3490513,3774500⟩,
  ⟨3490436,3774428⟩,
  ⟨3490358,3774356⟩,
  ⟨3490281,3774285⟩,
  ⟨3490203,3774213⟩,
  ⟨3490126,3774141⟩,
  ⟨3490049,3774069⟩,
  ⟨3489971,3773997⟩
]

theorem screenA109300Block06912_06944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06912 screenA109300Boundary06944 screenA109300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6912 screenA109300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06944_06976 : List CellEndpoint := [
  ⟨3489894,3773925⟩,
  ⟨3489816,3773854⟩,
  ⟨3489739,3773782⟩,
  ⟨3489662,3773710⟩,
  ⟨3489584,3773638⟩,
  ⟨3489507,3773566⟩,
  ⟨3489430,3773495⟩,
  ⟨3489352,3773423⟩,
  ⟨3489275,3773351⟩,
  ⟨3489198,3773279⟩,
  ⟨3489120,3773208⟩,
  ⟨3489043,3773136⟩,
  ⟨3488966,3773064⟩,
  ⟨3488888,3772993⟩,
  ⟨3488811,3772921⟩,
  ⟨3488734,3772849⟩,
  ⟨3488657,3772777⟩,
  ⟨3488579,3772706⟩,
  ⟨3488502,3772634⟩,
  ⟨3488425,3772562⟩,
  ⟨3488348,3772491⟩,
  ⟨3488271,3772419⟩,
  ⟨3488193,3772348⟩,
  ⟨3488116,3772276⟩,
  ⟨3488039,3772204⟩,
  ⟨3487962,3772133⟩,
  ⟨3487885,3772061⟩,
  ⟨3487808,3771990⟩,
  ⟨3487730,3771918⟩,
  ⟨3487653,3771847⟩,
  ⟨3487576,3771775⟩,
  ⟨3487499,3771703⟩
]

theorem screenA109300Block06944_06976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06944 screenA109300Boundary06976 screenA109300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6944 screenA109300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06976_07008 : List CellEndpoint := [
  ⟨3487422,3771632⟩,
  ⟨3487345,3771560⟩,
  ⟨3487268,3771489⟩,
  ⟨3487191,3771417⟩,
  ⟨3487114,3771346⟩,
  ⟨3487037,3771274⟩,
  ⟨3486959,3771203⟩,
  ⟨3486882,3771131⟩,
  ⟨3486805,3771060⟩,
  ⟨3486728,3770989⟩,
  ⟨3486651,3770917⟩,
  ⟨3486574,3770846⟩,
  ⟨3486497,3770774⟩,
  ⟨3486420,3770703⟩,
  ⟨3486343,3770631⟩,
  ⟨3486266,3770560⟩,
  ⟨3486190,3770489⟩,
  ⟨3486113,3770417⟩,
  ⟨3486036,3770346⟩,
  ⟨3485959,3770275⟩,
  ⟨3485882,3770203⟩,
  ⟨3485805,3770132⟩,
  ⟨3485728,3770061⟩,
  ⟨3485651,3769989⟩,
  ⟨3485574,3769918⟩,
  ⟨3485497,3769847⟩,
  ⟨3485421,3769775⟩,
  ⟨3485344,3769704⟩,
  ⟨3485267,3769633⟩,
  ⟨3485190,3769561⟩,
  ⟨3485113,3769490⟩,
  ⟨3485036,3769419⟩
]

theorem screenA109300Block06976_07008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06976 screenA109300Boundary07008 screenA109300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6976 screenA109300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07008_07040 : List CellEndpoint := [
  ⟨3484960,3769348⟩,
  ⟨3484883,3769277⟩,
  ⟨3484806,3769205⟩,
  ⟨3484729,3769134⟩,
  ⟨3484652,3769063⟩,
  ⟨3484576,3768992⟩,
  ⟨3484499,3768920⟩,
  ⟨3484422,3768849⟩,
  ⟨3484345,3768778⟩,
  ⟨3484269,3768707⟩,
  ⟨3484192,3768636⟩,
  ⟨3484115,3768565⟩,
  ⟨3484039,3768494⟩,
  ⟨3483962,3768422⟩,
  ⟨3483885,3768351⟩,
  ⟨3483809,3768280⟩,
  ⟨3483732,3768209⟩,
  ⟨3483655,3768138⟩,
  ⟨3483579,3768067⟩,
  ⟨3483502,3767996⟩,
  ⟨3483425,3767925⟩,
  ⟨3483349,3767854⟩,
  ⟨3483272,3767783⟩,
  ⟨3483195,3767712⟩,
  ⟨3483119,3767641⟩,
  ⟨3483042,3767570⟩,
  ⟨3482966,3767499⟩,
  ⟨3482889,3767428⟩,
  ⟨3482813,3767357⟩,
  ⟨3482736,3767286⟩,
  ⟨3482660,3767215⟩,
  ⟨3482583,3767144⟩
]

theorem screenA109300Block07008_07040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07008 screenA109300Boundary07040 screenA109300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7008 screenA109300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07040_07072 : List CellEndpoint := [
  ⟨3482506,3767073⟩,
  ⟨3482430,3767002⟩,
  ⟨3482353,3766931⟩,
  ⟨3482277,3766860⟩,
  ⟨3482200,3766789⟩,
  ⟨3482124,3766718⟩,
  ⟨3482048,3766647⟩,
  ⟨3481971,3766576⟩,
  ⟨3481895,3766505⟩,
  ⟨3481818,3766435⟩,
  ⟨3481742,3766364⟩,
  ⟨3481665,3766293⟩,
  ⟨3481589,3766222⟩,
  ⟨3481513,3766151⟩,
  ⟨3481436,3766080⟩,
  ⟨3481360,3766009⟩,
  ⟨3481283,3765939⟩,
  ⟨3481207,3765868⟩,
  ⟨3481131,3765797⟩,
  ⟨3481054,3765726⟩,
  ⟨3480978,3765656⟩,
  ⟨3480902,3765585⟩,
  ⟨3480825,3765514⟩,
  ⟨3480749,3765443⟩,
  ⟨3480673,3765372⟩,
  ⟨3480596,3765302⟩,
  ⟨3480520,3765231⟩,
  ⟨3480444,3765160⟩,
  ⟨3480368,3765090⟩,
  ⟨3480291,3765019⟩,
  ⟨3480215,3764948⟩,
  ⟨3480139,3764878⟩
]

theorem screenA109300Block07040_07072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07040 screenA109300Boundary07072 screenA109300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7040 screenA109300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07072_07104 : List CellEndpoint := [
  ⟨3480063,3764807⟩,
  ⟨3479986,3764736⟩,
  ⟨3479910,3764666⟩,
  ⟨3479834,3764595⟩,
  ⟨3479758,3764524⟩,
  ⟨3479682,3764454⟩,
  ⟨3479605,3764383⟩,
  ⟨3479529,3764312⟩,
  ⟨3479453,3764242⟩,
  ⟨3479377,3764171⟩,
  ⟨3479301,3764101⟩,
  ⟨3479225,3764030⟩,
  ⟨3479149,3763959⟩,
  ⟨3479072,3763889⟩,
  ⟨3478996,3763818⟩,
  ⟨3478920,3763748⟩,
  ⟨3478844,3763677⟩,
  ⟨3478768,3763607⟩,
  ⟨3478692,3763536⟩,
  ⟨3478616,3763466⟩,
  ⟨3478540,3763395⟩,
  ⟨3478464,3763325⟩,
  ⟨3478388,3763254⟩,
  ⟨3478312,3763184⟩,
  ⟨3478236,3763113⟩,
  ⟨3478160,3763043⟩,
  ⟨3478084,3762972⟩,
  ⟨3478008,3762902⟩,
  ⟨3477932,3762832⟩,
  ⟨3477856,3762761⟩,
  ⟨3477780,3762691⟩,
  ⟨3477704,3762620⟩
]

theorem screenA109300Block07072_07104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07072 screenA109300Boundary07104 screenA109300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7072 screenA109300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07104_07136 : List CellEndpoint := [
  ⟨3477628,3762550⟩,
  ⟨3477552,3762480⟩,
  ⟨3477476,3762409⟩,
  ⟨3477400,3762339⟩,
  ⟨3477324,3762269⟩,
  ⟨3477249,3762198⟩,
  ⟨3477173,3762128⟩,
  ⟨3477097,3762058⟩,
  ⟨3477021,3761987⟩,
  ⟨3476945,3761917⟩,
  ⟨3476869,3761847⟩,
  ⟨3476793,3761776⟩,
  ⟨3476717,3761706⟩,
  ⟨3476642,3761636⟩,
  ⟨3476566,3761565⟩,
  ⟨3476490,3761495⟩,
  ⟨3476414,3761425⟩,
  ⟨3476338,3761355⟩,
  ⟨3476263,3761284⟩,
  ⟨3476187,3761214⟩,
  ⟨3476111,3761144⟩,
  ⟨3476035,3761074⟩,
  ⟨3475960,3761004⟩,
  ⟨3475884,3760933⟩,
  ⟨3475808,3760863⟩,
  ⟨3475732,3760793⟩,
  ⟨3475657,3760723⟩,
  ⟨3475581,3760653⟩,
  ⟨3475505,3760583⟩,
  ⟨3475430,3760512⟩,
  ⟨3475354,3760442⟩,
  ⟨3475278,3760372⟩
]

theorem screenA109300Block07104_07136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07104 screenA109300Boundary07136 screenA109300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7104 screenA109300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07136_07168 : List CellEndpoint := [
  ⟨3475203,3760302⟩,
  ⟨3475127,3760232⟩,
  ⟨3475051,3760162⟩,
  ⟨3474976,3760092⟩,
  ⟨3474900,3760022⟩,
  ⟨3474825,3759952⟩,
  ⟨3474749,3759882⟩,
  ⟨3474673,3759812⟩,
  ⟨3474598,3759741⟩,
  ⟨3474522,3759671⟩,
  ⟨3474447,3759601⟩,
  ⟨3474371,3759531⟩,
  ⟨3474295,3759461⟩,
  ⟨3474220,3759391⟩,
  ⟨3474144,3759321⟩,
  ⟨3474069,3759251⟩,
  ⟨3473993,3759181⟩,
  ⟨3473918,3759111⟩,
  ⟨3473842,3759042⟩,
  ⟨3473767,3758972⟩,
  ⟨3473691,3758902⟩,
  ⟨3473616,3758832⟩,
  ⟨3473540,3758762⟩,
  ⟨3473465,3758692⟩,
  ⟨3473390,3758622⟩,
  ⟨3473314,3758552⟩,
  ⟨3473239,3758482⟩,
  ⟨3473163,3758412⟩,
  ⟨3473088,3758342⟩,
  ⟨3473012,3758273⟩,
  ⟨3472937,3758203⟩,
  ⟨3472862,3758133⟩
]

theorem screenA109300Block07136_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07136 screenA109300Boundary07168 screenA109300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7136 screenA109300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06656_06720 : List CellEndpoint := screenA109300Rows06656_06688++screenA109300Rows06688_06720
theorem screenA109300Block06656_06720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06656 screenA109300Boundary06720 screenA109300Rows06656_06720 :=
  screenA109300Block06656_06688.append screenA109300Block06688_06720

def screenA109300Rows06720_06784 : List CellEndpoint := screenA109300Rows06720_06752++screenA109300Rows06752_06784
theorem screenA109300Block06720_06784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06720 screenA109300Boundary06784 screenA109300Rows06720_06784 :=
  screenA109300Block06720_06752.append screenA109300Block06752_06784

def screenA109300Rows06656_06784 : List CellEndpoint := screenA109300Rows06656_06720++screenA109300Rows06720_06784
theorem screenA109300Block06656_06784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06656 screenA109300Boundary06784 screenA109300Rows06656_06784 :=
  screenA109300Block06656_06720.append screenA109300Block06720_06784

def screenA109300Rows06784_06848 : List CellEndpoint := screenA109300Rows06784_06816++screenA109300Rows06816_06848
theorem screenA109300Block06784_06848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06784 screenA109300Boundary06848 screenA109300Rows06784_06848 :=
  screenA109300Block06784_06816.append screenA109300Block06816_06848

def screenA109300Rows06848_06912 : List CellEndpoint := screenA109300Rows06848_06880++screenA109300Rows06880_06912
theorem screenA109300Block06848_06912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06848 screenA109300Boundary06912 screenA109300Rows06848_06912 :=
  screenA109300Block06848_06880.append screenA109300Block06880_06912

def screenA109300Rows06784_06912 : List CellEndpoint := screenA109300Rows06784_06848++screenA109300Rows06848_06912
theorem screenA109300Block06784_06912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06784 screenA109300Boundary06912 screenA109300Rows06784_06912 :=
  screenA109300Block06784_06848.append screenA109300Block06848_06912

def screenA109300Rows06656_06912 : List CellEndpoint := screenA109300Rows06656_06784++screenA109300Rows06784_06912
theorem screenA109300Block06656_06912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06656 screenA109300Boundary06912 screenA109300Rows06656_06912 :=
  screenA109300Block06656_06784.append screenA109300Block06784_06912

def screenA109300Rows06912_06976 : List CellEndpoint := screenA109300Rows06912_06944++screenA109300Rows06944_06976
theorem screenA109300Block06912_06976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06912 screenA109300Boundary06976 screenA109300Rows06912_06976 :=
  screenA109300Block06912_06944.append screenA109300Block06944_06976

def screenA109300Rows06976_07040 : List CellEndpoint := screenA109300Rows06976_07008++screenA109300Rows07008_07040
theorem screenA109300Block06976_07040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06976 screenA109300Boundary07040 screenA109300Rows06976_07040 :=
  screenA109300Block06976_07008.append screenA109300Block07008_07040

def screenA109300Rows06912_07040 : List CellEndpoint := screenA109300Rows06912_06976++screenA109300Rows06976_07040
theorem screenA109300Block06912_07040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06912 screenA109300Boundary07040 screenA109300Rows06912_07040 :=
  screenA109300Block06912_06976.append screenA109300Block06976_07040

def screenA109300Rows07040_07104 : List CellEndpoint := screenA109300Rows07040_07072++screenA109300Rows07072_07104
theorem screenA109300Block07040_07104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07040 screenA109300Boundary07104 screenA109300Rows07040_07104 :=
  screenA109300Block07040_07072.append screenA109300Block07072_07104

def screenA109300Rows07104_07168 : List CellEndpoint := screenA109300Rows07104_07136++screenA109300Rows07136_07168
theorem screenA109300Block07104_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07104 screenA109300Boundary07168 screenA109300Rows07104_07168 :=
  screenA109300Block07104_07136.append screenA109300Block07136_07168

def screenA109300Rows07040_07168 : List CellEndpoint := screenA109300Rows07040_07104++screenA109300Rows07104_07168
theorem screenA109300Block07040_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07040 screenA109300Boundary07168 screenA109300Rows07040_07168 :=
  screenA109300Block07040_07104.append screenA109300Block07104_07168

def screenA109300Rows06912_07168 : List CellEndpoint := screenA109300Rows06912_07040++screenA109300Rows07040_07168
theorem screenA109300Block06912_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06912 screenA109300Boundary07168 screenA109300Rows06912_07168 :=
  screenA109300Block06912_07040.append screenA109300Block07040_07168

def screenA109300Rows06656_07168 : List CellEndpoint := screenA109300Rows06656_06912++screenA109300Rows06912_07168
theorem screenA109300Block06656_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06656 screenA109300Boundary07168 screenA109300Rows06656_07168 :=
  screenA109300Block06656_06912.append screenA109300Block06912_07168

end V8.RealModel.ScreenGrid
